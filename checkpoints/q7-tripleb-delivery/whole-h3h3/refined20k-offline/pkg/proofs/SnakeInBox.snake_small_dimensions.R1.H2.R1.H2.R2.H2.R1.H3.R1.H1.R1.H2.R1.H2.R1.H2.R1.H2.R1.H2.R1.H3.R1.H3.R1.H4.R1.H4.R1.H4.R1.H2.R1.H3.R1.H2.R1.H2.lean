import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x173ee02a0)) (leaf 0x1f62f45d83b)) (.fork (leaf 0xfa1742a81d) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1ea1d439835) (leaf 0xcd593242))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1622a452889) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ca334628c3)) (.fork (leaf 0xda1ac2582b) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1be2fc5089f) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1e636c698c3)) (.fork (leaf 0x15623c45883) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xea15429845) (leaf 0x10f1fb)) (.fork (leaf 0x1622b448831) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x18ff1862e)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe61ac31843) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ce394718c3)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1a233c668c9)) (.fork (leaf 0xf61cc3583b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1622bc5382f) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1d234464889)) (.fork (leaf 0xde1ac2782f) (leaf 0x11d80a))) (.fork (.fork (leaf 0x109145) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1c629451883) (leaf 0x126645488)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f23646b899)) (.fork (leaf 0x16224447889) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x11620c05803)) (.fork (leaf 0x17e2dc598a7) (leaf 0x14b866)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 55 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(prev h 63 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1548f8)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1021842c851) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x19e32c4784f)) (.fork (leaf 0x1ee1dc39857) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x17a2c4568ab) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1ce35c648c7)) (.fork (leaf 0xda1ac3284d) (leaf 0xb5563234))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1c22844f89d) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x15e2444788b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x2023c460881)) (.fork (leaf 0x1e62dc59893) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x202304588a1)) (.fork (leaf 0x1ca19422825) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1d239452865)) (.fork (leaf 0x17a2744a81d) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1a233448851)) (.fork (leaf 0x12622c41803) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x19a32c6284d)) (.fork (leaf 0x1e61cc31853) (leaf 0x11f88e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x114a27)) (.fork (leaf 0x1ca2b452825) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f636c698cb)) (.fork (leaf 0x1aa2644a893) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xea1541a815)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 59 [57, 43, 123] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1528f4)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xfe17c2b84f) (leaf 0xba15426845))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fa3746689d)) (.fork (leaf 0x1722644b889) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1be3446784f)) (.fork (leaf 0xf21dc39837) (leaf 0xd159b244))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1e638c698b3)) (.fork (leaf 0x1762bc568ab) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ca35462845)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1de39c63867)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1b235462855)) (.fork (leaf 0x19a2b44688b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x63e)) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1ca19431825) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ea394718c5)) (.fork (leaf 0x17a2744d81d) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c234467891)) (.fork (leaf 0x1021fc3783f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1de2fc578ab) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1b633c658c3)) (.fork (leaf 0x1021c436851) (leaf 0x11e88c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1be3746d8cb)) (.fork (leaf 0x340580a012223846010) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xba1340e80d)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(finish h)⟩,(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x15687c)) (leaf 0x1fa2f45689d)) (.fork (leaf 0xd619431823) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1762744d88b) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1de33c4784f)) (.fork (leaf 0x1021e43a839) (leaf 0x124898))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x19231c62889)) (.fork (leaf 0xe21bc3584f) (leaf 0xb956b236))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1d239c64869)) (.fork (leaf 0x1822844e899) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x7506a)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1a632c61883)) (.fork (leaf 0x1ce19c23827) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1e6354698c3)) (.fork (leaf 0x19224444809) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1e22c4578ad) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1da3746684d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x120890))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1aa2d44e895) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1722dc54839) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x176ee65ca)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x10915d) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1c23746689d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1a233c6388f)) (.fork (leaf 0xfa1d42a835) (leaf 0xcf597242))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1d22c454889) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ca334648c5)) (.fork (leaf 0xf61bc3584b) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1aa34c62895)) (.fork (leaf 0x15a2444688b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x2023f47d8dd)) (.fork (leaf 0x16e2d459893) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x2b9)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x10a163) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1e6394718a3)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1a233c66851)) (.fork (leaf 0x1021f43685d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1de2c45782f) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1b633c668cb)) (.fork (leaf 0xde19c2782f) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1c62ac51883) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1b235464859)) (.fork (leaf 0x1a224446889) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x12222408809)) (.fork (leaf 0x16e2cc4b837) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 56 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(bitC h 45 0 4 (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(start h 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1558fa)) (leaf 0x1822f45689d)) (.fork (leaf 0xce19431843) (leaf 0x20238440861))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1b627c4e89b) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x19e31c4784f)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1da2f4568ab) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ce35c678c7)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x11b806))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1d239c72869)) (.fork (leaf 0x14227c4c821) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1be35c63897)) (.fork (leaf 0x15e27c4788b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x87)) (.fork (leaf 0x16a2cc52895) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1a631461883)) (.fork (leaf 0x1ce1dc33863) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ea39452865)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b6354698c3)) (.fork (leaf 0x18624c41803) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1da3446688d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xc758730c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023c4768d1)) (.fork (leaf 0x16e2bc548a7) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1aa25449815) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xee15c1b817)) (.fork (leaf 0x1822e45b8a9) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1538f6)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xfe17c2781f) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1b22644a889) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x19e32c6388f)) (.fork (leaf 0xfe1dc39837) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1762b45588b) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ae324638c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ea3746a855)) (.fork (leaf 0x19a2b44e88d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x2023fc70881)) (.fork (leaf 0x1762dc59893) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1ca1b432845) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1422744681d) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c234466891)) (.fork (leaf 0x2022043f861) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x15e29c4782f) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1a23346584d)) (.fork (leaf 0x1e61dc3a873) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x109147) (leaf 0x1de39c5786f)) (.fork (leaf 0x16a2b4548a5) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f63746d8cb)) (.fork (leaf 0x1a625c49883) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xde13c1780f)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(pinD h 58 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x15787e)) (leaf 0x1822fc5b8af)) (.fork (leaf 0xd619c31843) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x2023846e8a1)) (.fork (leaf 0x17627c4d893) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1ec3583b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1a232462889)) (.fork (leaf 0xde1ac3384f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1c22844e891) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1c23646b8c9)) (.fork (leaf 0x10d18f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x2402803004003004)) (.fork (leaf 0x1722dc59837) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x19a324628c3)) (.fork (leaf 0xde1b435863) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1be2844f897) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1b635c69893)) (.fork (leaf 0x11e23445883) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1622b454831) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfa1d439835) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f63d479873)) (.fork (leaf 0x15229c52889) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1c23746d89d)) (.fork (leaf 0x16e2644b893) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822e45a899) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 91 [92, 89, 27] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1518f2)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xfa1742681d) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1a233c6584f)) (.fork (leaf 0xf21d42a835) (leaf 0xce595242))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1d22a452889) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ca31461845)) (.fork (leaf 0xde1ac3184b) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1d239c638a7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1e636c69853)) (.fork (leaf 0x1962ac45883) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1141fb)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x2b5)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1c61cc35863) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ce39471863)) (.fork (leaf 0x1b627c4d81b) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e2344678cd)) (.fork (leaf 0x1f61ec3583b) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1de2c45788f) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1de1bc3582f) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1da3946686d)) (.fork (leaf 0x16629c51883) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1c23646a8c9)) (.fork (leaf 0x14224446889) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x14620c11803)) (.fork (leaf 0x16e2cc53897) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 56 1 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(start h 2 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x181efc2a8)) (leaf 0x1822f45a8ad)) (.fork (leaf 0xd619c32863) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x13e2744d88b) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1be33c6384f)) (.fork (leaf 0xfe1dc2b837) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1da2c4568ab) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1da1b43584d) (leaf 0xb6565234))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1d239c728c9)) (.fork (leaf 0x1822844f899) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ee35c69897)) (.fork (leaf 0x19e27c4888f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x85)) (.fork (leaf 0x1e62ec59893) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x18e31461883)) (.fork (leaf 0x1ce1a433863) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea394628a5)) (.fork (leaf 0x1ba2744681d) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x18622c41803) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xc214426811) (leaf 0x2023e47a8b9)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1a23346284d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023c4778d1)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f636c6589b)) (.fork (leaf 0x1aa2744a893) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xbe15c0f817)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 59 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17aeee2a4)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1be17c2b84f) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1422644a889) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1de3446784f)) (.fork (leaf 0xf21dc2b837) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1e634c59873)) (.fork (leaf 0x15e2b45582b) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x10e1c5)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ba35462855)) (.fork (leaf 0x19a2744888d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2023fc778bf)) (.fork (leaf 0x1e62d459893) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1ca1d436865) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1ba2844e895) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e2344668c9)) (.fork (leaf 0x2022043f87d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1de2bc5582f) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1b633c6584b)) (.fork (leaf 0x1021c428831) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1de39c678af)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ba36c698cb)) (.fork (leaf 0x16625449883) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 57 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1887092ac)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xe619431823) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x2023846f8dd)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b232463889)) (.fork (leaf 0xe21bc3384f) (leaf 0xba56d236))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1d239464869)) (.fork (leaf 0x1422744c821) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1b235c6a899)) (.fork (leaf 0x19e27c4780f) (leaf 0xf15db256))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x2102202402803004)) (.fork (leaf 0x1722dc598a7) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c634c61883)) (.fork (leaf 0xd219c32849) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1b635c698c3)) (.fork (leaf 0x19226444809) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1822c4568a9) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xf21d439855) (leaf 0xca58d240))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1c23746d8d5)) (.fork (leaf 0x10e195) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x14227c1081f)) (.fork (leaf 0x1722dc4c839) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 61 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1776e75cc)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xc217c2b81f) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ba3546689d)) (.fork (leaf 0x13225c4a889) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1de37c688cf)) (.fork (leaf 0x1ea1d42a835) (leaf 0x122894))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1f63cc69873)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ca354668c5)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x10813f) (leaf 0x1ce38c638a7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ea35469895)) (.fork (leaf 0x15a2744688b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xb215422815) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1762d4598a3) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x2bd)) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1ca1d432863) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e639c718c3)) (.fork (leaf 0x17a2744d895) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1e2344678c9)) (.fork (leaf 0x1021fc3d85f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x15e2ac5388f) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1b6334658c3)) (.fork (leaf 0x108a0f) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1e23bc738cf)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1b23544c859)) (.fork (leaf 0x1a228448889) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x15222414809)) (.fork (leaf 0x16e29c4b837) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 56 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(start h 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1857032aa)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xe61ac32863) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1be35c6789f)) (.fork (leaf 0x1762744d893) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1de37c6784f)) (.fork (leaf 0x1021e43b839) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1622b45288d) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x10a16d) (leaf 0xb8569236))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1c22844f891) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1ae31c4b857)) (.fork (leaf 0x13e23c4580f) (leaf 0x12b826))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x6604c)) (.fork (leaf 0x1ea2e45a835) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x19631c61883)) (.fork (leaf 0x1ce19c31827) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b635469893)) (.fork (leaf 0x13224444809) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1822c4578ad) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ba3346284d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xc8589310))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023c4688b1)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1aa2744c895) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1822e45b839) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 60 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17e6f52a6)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1021842e859) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1c237c6789f)) (.fork (leaf 0x1b22844c889) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1de33c6588f)) (.fork (leaf 0xee1cc33837) (leaf 0x123896))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1762bc5588b) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe21b43584d) (leaf 0xb4561234))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x14227c4e891) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1aa3144a855)) (.fork (leaf 0x19a2b44680d) (leaf 0x12a824))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2023f470881)) (.fork (leaf 0x1762dc59833) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x2023045c8b1)) (.fork (leaf 0x1ca1d432845) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ea3a472865)) (.fork (leaf 0x17a2844e81d) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e234466891)) (.fork (leaf 0x2022043c841) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da334658c5)) (.fork (leaf 0x1e61dc39863) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1101ef)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x13a2644a893) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xba1540e815)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 58 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x18bf102ae)) (leaf 0x1822fc5789f)) (.fork (leaf 0xe619c31843) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x17627c4d88b) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfe1ec3983b) (leaf 0x12581a))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d232462889)) (.fork (leaf 0xfe1bc3584f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1e23b4668ad)) (.fork (leaf 0x15629451883) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23646b8c9)) (.fork (leaf 0x12223c46889) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ca324628c3)) (.fork (leaf 0xf61b435863) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1de3a4738a7)) (.fork (leaf 0x17e2844f88f) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1e635c698c3)) (.fork (leaf 0x15623445883) (leaf 0x1288a0))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x3f43f87e0fb1e43a85d07a)) (.fork (leaf 0x1822c456831) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xea1cc32835) (leaf 0x121812))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1722a453889) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x16e27c4c897) (leaf 0x1308b0))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17a2ec5983b) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 62 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(low h 125 [126, 127, 121, 117, 93, 61] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x151872)) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ba36c6689d)) (.fork (leaf 0x16e27c4b893) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1de344678cb)) (.fork (leaf 0xf21d432835) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1722a452889) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ca354628c3)) (.fork (leaf 0xf61bc35863) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1be2844f81f) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1e636c69893)) (.fork (leaf 0x19623c45883) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x110a1f)) (.fork (leaf 0x1e22c456831) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x2b3)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xe61ac31823) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1ce394718a3)) (.fork (leaf 0x17627c4d81b) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c2344678cd)) (.fork (leaf 0x1f61ec3983b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1de2fc588af) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1d236464889)) (.fork (leaf 0x1de1bc3584f) (leaf 0x11d88a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1da394668ad)) (.fork (leaf 0x15629c51883) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1b235c4c859)) (.fork (leaf 0x1a224447889) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x12620c09803)) (.fork (leaf 0x17e2dc59837) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 56 0 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(start h 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1816fb2a8)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1be36c6b89f)) (.fork (leaf 0x13e2744d893) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1be33c6388f)) (.fork (leaf 0xfe1dc33857) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1622b45588d) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ae33c638c3)) (.fork (leaf 0xfa1b43584d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1f23a4738e5)) (.fork (leaf 0x14227c4e821) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ee3646b857)) (.fork (leaf 0x15e27c4888f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x5)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1ea3b472865)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x14622c41803) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1da344668c5)) (.fork (leaf 0x1e61cc31833) (leaf 0xc658523e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1161ef)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1b634c6589b)) (.fork (leaf 0x16a2744a893) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1722dc5a899) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 59 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x17a6ed2a4)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xbe15c2781f) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1b22644b889) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1de3446788f)) (.fork (leaf 0xf21dc33857) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1e638c69873)) (.fork (leaf 0x15e2b45588b) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ea3646a895)) (.fork (leaf 0x15a2744888d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1e62d4598a3) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1ca1a432825) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ca38c628a5)) (.fork (leaf 0x17a2844e895) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1a233c48851)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12681c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1de2bc5588f) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1b633c6588b)) (.fork (leaf 0x1021c436831) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fe3bc738af)) (.fork (leaf 0x16a2b4528a3) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1f637c6e8db)) (.fork (leaf 0x12e25449883) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x13a2340e80d)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 57 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1568fc)) (leaf 0x17a2b44e83d)) (.fork (leaf 0xe619431843) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x116a2b)) (.fork (leaf 0x1b62744d88b) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1021e42c839) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1ea3cc72875)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1a232463889)) (.fork (leaf 0xe21bc3582f) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1d239c54869)) (.fork (leaf 0x1c22844e899) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x15e27c4780f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x79072)) (.fork (leaf 0x17e2e45b8b3) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1c632c61883)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1e635469893)) (.fork (leaf 0x15226444809) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1622bc56831) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ba3344684d)) (.fork (leaf 0xf21d439865) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1422741081d)) (.fork (leaf 0x1f22e45b899) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 91 [92, 89, 95] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1776e72a2)) (leaf 0x1762cc5583b)) (.fork (leaf 0xc217c2b84f) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x16e27c4b817) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1a233c6384f)) (.fork (leaf 0xea1942a835) (leaf 0x122814))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1f63cc71873)) (.fork (leaf 0x1d22e454889) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ca354648c5)) (.fork (leaf 0xd618c2582b) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x10413f) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1be27c4781f) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1aa34c62855)) (.fork (leaf 0x19a2444688b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x2bb)) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1ca1a432863) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1e639471863)) (.fork (leaf 0x1422744d895) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1c2344678c9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f23dc738b7)) (.fork (leaf 0x17e2bc558a7) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x19e3346588b)) (.fork (leaf 0xfe1bc2782f) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1da3345686d)) (.fork (leaf 0x1c62cc51883) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x1f23646a899)) (.fork (leaf 0x16228448889) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1322240c809)) (.fork (leaf 0x17e2dc53837) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 56 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(start h 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x184f022aa)) (leaf 0x17a2d45689d)) (.fork (leaf 0xce19431823) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1be36c4f85f)) (.fork (leaf 0x13e2744d81b) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1de37c6788f)) (.fork (leaf 0x106a0b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x17a2c4568a5) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ce33c63847)) (.fork (leaf 0x10616d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1822844f891) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1be35c63857)) (.fork (leaf 0x19e27c4788b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x5702e)) (.fork (leaf 0x1ea2d459835) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c631461883)) (.fork (leaf 0x1ce19c31847) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ca31452865)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x18628c41803) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1622bc568a9) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1da3446684d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023c4748b1)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x16a2744c895) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1822e45b899) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 60 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10aa13) (leaf 0x17def42a6)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x10aa13) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1722844c889) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x19e32c6384f)) (.fork (leaf 0xee1cc33857) (leaf 0x123816))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1762bc558a3) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ce324638c3)) (.fork (leaf 0xe21b435865) (leaf 0x11a804))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x14227c4e899) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ea35462895)) (.fork (leaf 0x15a2744680d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x2023fc60881)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x2023045f8a1)) (.fork (leaf 0x1ca1b432825) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1ba2f45089d) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c234466851)) (.fork (leaf 0x2022043f841) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1de2bc4782f) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ba334658c5)) (.fork (leaf 0x1e61d439863) (leaf 0xc4581300))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1be36c698cb)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x7a0d40e815)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x14d8ea)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 4 (by decide)),(inc h 58 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1578fe)) (leaf 0x1822fc5b89f)) (.fork (leaf 0xd619c31823) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x2023846c8a1)) (.fork (leaf 0x1b627c4d893) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfe1ec3986b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x13ee764ea))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b232462889)) (.fork (leaf 0xde1ac3382f) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e23b4728ad)) (.fork (leaf 0x14227448821) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1c23646b899)) (.fork (leaf 0x11518f) (leaf 0x12c828))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x640a813024043084)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1aa324628c3)) (.fork (leaf 0xf61bc3686b) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1de3a4738c7)) (.fork (leaf 0x14227c4b81f) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1b635c69853)) (.fork (leaf 0x13623445883) (leaf 0x128820))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1822c456891) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xea1cc32855) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1622a453889) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1ae2644b893) (leaf 0x130830))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xde19c17827)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x176ee62a2)) (leaf 0x17e2ec5583b)) (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be344678c7)) (.fork (leaf 0xfa1d432855) (leaf 0xced96242))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1722c454889) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1aa334648c5)) (.fork (leaf 0xde1ac3182b) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1d239c63867)) (.fork (leaf 0x13e25c4781f) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x2023f47d8f5)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x2b7)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1e6394718c3)) (.fork (leaf 0x1b62ec4d893) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1a233c66891)) (.fork (leaf 0x104a07) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1622bc4782f) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x19e334658c3)) (.fork (leaf 0xfe1bc3384f) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1da3945686d)) (.fork (leaf 0x1662ac51883) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1c23646a899)) (.fork (leaf 0x16224446889) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x18620c21803)) (.fork (leaf 0x16e2cc53837) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 56 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(start h 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x15587a)) (leaf 0x1822f45a89d)) (.fork (leaf 0xe619c32863) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x104139) (leaf 0x1be36c6789f)) (.fork (leaf 0x17627c4e89b) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de33c6388f)) (.fork (leaf 0xee19c2b837) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1f23d4798d5)) (.fork (leaf 0x17a2b4558a5) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ce35c638c3)) (.fork (leaf 0xfa1b43284d) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1d239c728a9)) (.fork (leaf 0x1c22844f899) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ae34c4b857)) (.fork (leaf 0x19e2bc4888f) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x7)) (.fork (leaf 0x1722d459835) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x19631461883)) (.fork (leaf 0x1ce1bc33863) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ea39462865)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ae35469893)) (.fork (leaf 0x14624c41803) (leaf 0x12781e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x2023e46c8b9)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1da374688cd)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xc758723e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1aa2d44a893) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x13e25c0f817)) (.fork (leaf 0x1722dc5a839) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x153876)) (leaf 0x1822f45d89d)) (.fork (leaf 0xfe17c2b81f) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1722644a889) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1a233c4784f)) (.fork (leaf 0xfe1dc39857) (leaf 0xd259d338))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1762b4558a3) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x19e324638c3)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ea3746a895)) (.fork (leaf 0x19a2b44888d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1762dc598a3) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xda19422825) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1da3a472865)) (.fork (leaf 0x1ba2844e88d) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1a233464851)) (.fork (leaf 0x2022043f879) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17e2bc5382f) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1da344668cb)) (.fork (leaf 0xee1d439863) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1a625449883) (leaf 0x12e82c))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x188f0a2ac)) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe61ac33863) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x2023846e8d1)) (.fork (leaf 0x1b62744d81b) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfa1ec3986b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d232463889)) (.fork (leaf 0xfe1bc35867) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1d239454869)) (.fork (leaf 0x1822844e891) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1b235c6a859)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x610a212422843084)) (.fork (leaf 0x1722dc59897) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xd219c32829) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x14227c4d897) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1922a444809) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf21d439835) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1ce2dc53827) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1c23746d8cd)) (.fork (leaf 0x13e2644b893) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xea1941a825)) (.fork (leaf 0x1f22e45b839) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 61 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 91 [92, 89, 75] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x152874)) (leaf 0x1f62ec5583b)) (.fork (leaf 0xc217c2781f) (leaf 0x20230440841))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1422644b889) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1be3446788f)) (.fork (leaf 0xf21dc39857) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1f63cc59873)) (.fork (leaf 0x15e2b4558a3) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ca33462845)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ea35469855)) (.fork (leaf 0x19a2744688b) (leaf 0x129822))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762d459893) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x2bf)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xca18c22825) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e639c718a3)) (.fork (leaf 0x1ba2744d895) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1a233c64851)) (.fork (leaf 0x1021fc3b83f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x15e2ac5382f) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1b63346588b)) (.fork (leaf 0x1021c436869) (leaf 0x11e80c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1e23bc738af)) (.fork (leaf 0x15a2a4528a3) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1a22c448889) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x19222424809)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(start h 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x185703604)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xd619431843) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1b62744d893) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1be33c4784f)) (.fork (leaf 0x1021e43a859) (leaf 0x124818))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1da2f4588ad) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x10d1c7)) (.fork (leaf 0xe21bc35867) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f23a4738a9)) (.fork (leaf 0x14227c48821) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ee35c4b857)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x6704e)) (.fork (leaf 0x1ea2d44a835) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1a631c61883)) (.fork (leaf 0x1ce1dc33827) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1b635469853)) (.fork (leaf 0x15224444809) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1622bc56891) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x19a3144684d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x120810))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1aa2d44c895) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(prev h 60 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x154878)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1021842e851) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1b22e44c889) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1de33c6584f)) (.fork (leaf 0xee1cc2b837) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1762bc5582b) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ce33c648c7)) (.fork (leaf 0xfa1b435865) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1822844f89d) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ea3544a855)) (.fork (leaf 0x13e2444788b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x2023f460881)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2023045c8a1)) (.fork (leaf 0x1ca1d432825) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1d2394628a5)) (.fork (leaf 0x1ba2844e81d) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e234466851)) (.fork (leaf 0x20220438861) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xc214426849) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x19a32c6288d)) (.fork (leaf 0x1e61ec39833) (leaf 0x11f80e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1131ef)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x16a2644a893) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x13a2540e815)) (.fork (leaf 0x1822e45b8b5) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340680b) (leaf 0x18c7112ae)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe619c31823) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1e639c728e3)) (.fork (leaf 0x1b627c4d88b) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12589a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1622bc5388f) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b234464889)) (.fork (leaf 0xfe1bc3582f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16629451883) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1b235c64859)) (.fork (leaf 0x14224447889) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722dc53897) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1aa334628c3)) (.fork (leaf 0xda1ac3182b) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1de3a473867)) (.fork (leaf 0x1be2844f88f) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1e635c69893)) (.fork (leaf 0x19623445883) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x10ea1b)) (.fork (leaf 0x1e22c456891) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xea1cc2a835) (leaf 0x121892))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1d22a453889) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xde1ac1782b)) (.fork (leaf 0x17a2ec5583b) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 38, 70] (by decide)),(inc h 62 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb2475342998532371a1bfc2991b890de614c8dc286d30a646e04367853236fa150c2a11b710d861508db686bf0a846da435d854236ca1adc2a11b610a8e1518d9a86b30a8c6cc43578546365a1aac2a31b290d4e1518d9286a3002c6c5434f856e34e219ac2b71a6d0cce15b8d3486630adc699432f853e344a152c2a51a050cb61528d00854f0a9c67a42b9854e33ca14dcce505720a6c66b43178572334a186cba90b6d04c65d18130861327a463f89ec86072cd42f887b085d32d444548a9285cf0bbc24b42e592ee287c4f342e38c822ddc40942e19756130c16fc6eb0ec90b765d784b905a60cda16dc76b0db21ce216cc6ab0d5a2efa16bc889154a29ca16ac889154a2312036c06d04510b4612185e712da176a167cec71d920b2e45582d5175d0b2675180011d490b160c28baa850309e41408bab0dea1f4a161c07f00ed00c6190803106510b0639c8c3b0e6d0aae685808b1a190a8e6c782471b210a866d686f71b5d0a766e48dcb02d305a438a8baa853336ec13b8dbc852f35f46bd8bf31aa50a4e06f8d668017002c6bb8d67052a002c15682b71aee0a4c6948d391a96002c15b829f1aee0a4c6bc8d5f1ac2354c6a38d370582349214acd3d17e234fa149cd671a362f9c68e400b85860a5c15b8d3b055a34b41558d19054a3424151829505320a7415082930016413c8268c988017002c6534293852632d2150c2a1197d0a7614e8ccc85330a6466e4295852a33b2151c2a319f50a5e15b82ad053e0a941538d4f1aa234fc69c8d291a56347468a8d0319ea0b1414d829719aa335c6688cc501fa330a162cce50d0a3382161c2b7055a0a7c6b18d651aa60afc6a58d391a560b066898d0b17be343215fcd531a7a2fb469f42b98572330411f8cc285730a5c66242b79a5e099c69842ad853e0aac68b429f855a0adc14f829b052e339c6748ce119aa335c6688cc501f2330a15bc2a719ed0ab61528d0485570aac15382a319f10aae1528d06854f33bc0018cf0854b33f41218cfe85470a5414f8cea852b0a6414a8cda85330a7414c8cca853b0a8414e8cbc85430a84151904d2096325a151c00b19490a861498cb2853f0a5414d8cd8852b0a6414a8cc885330a7414c8cba853b0a7414f904b2092325214fc00b19450a761498cb085370a5414b8cc6852b0a6414a8cb885330a6414d9049208e324a14dc00b19410a661498cae852f0a5465b8297053241148218c8e8533002c64e4297852632aa14ac295052e411c8228c90852f002c64f4295995a0a4e5d38ca880172e8c64d4009801230e40054291801230dc005428f801230d40054283801230cc005427d801230a400540078012303c0054005800a2f3c0034277800a2f340034267800a2f2c0034003800a2f24003400180022f1c001424780022f14001424380022f0c001423f80022f04001423997522e945dd4237974e2e8c5dc4235974a2ea45db422997462e9c5da422780162e74004422580162e6400442199726002a109cb91001508165c6800a84072e2c00542019712002a0ffcb87001507f65b3800a83f72d8c00541f996c2002a0fbcaed001507d6574800a83e72b9c00541f195ca002a0f7ca3b001507b651c800a83d728dc00541e99182001a0f3c8bf000d079645e800683c722ec00341d79172001a0eac8b7000d073e4588006839b21bc00141cb90da000a0e4c8690005071e4338002838b217c00541bd90ba002a0d2c85b00150646385800683071c2400341818e0e001a0bfc705000d05f6381800682f31c0400341758dfe001a0b9c6fd000d057e37d800682bb1be4003415b8d86000a0acc6bd0005055e30f800682ab187400341538c36001a0a8c619000d053e30b8006829b1854003414b8c22001a0a4c60f000d051e3068006828b176400141438b9e001a0a0c5cd000d04f62e580068273172400341358b8e001a095c5c5000d04962e180068247170400341218b7e001a08fc5bd000d04762c280028237160c00141138b02000a087c57f000504262be800281fb15ec00140f98af2000a07bc0070aee0012077c0070aea0012076c0070ae60012074c0070ae20012073c0070ade0012072c0070ada0012071c0030ad6000206dc0030ad2000206cc0030ace000206bc0030aca000206ac0030ac60002069c0030ac20002068c0090abe002a067c0090aba002a066c0090ab6002a065c0090ab2002a064c0090aae002a063c0090aaa002a060c551001102c62968008815f0b9400240ad85c60012055c2e1000902a616f8004814f0b7400240a585b60012051c2a5000102861508000813f0a7c000409d853a0002047c2910011023614780088107056c002407b82ae001203ac155000901ce0a9800480e30544002406f829e0012036c123000101ae090800080d302c40024067815e0012032c0ad0009018e055800480c302a4002405f814e001202ec0a50009016e03a8000809b01cc000403b80e2000201bc06d000900ce03580048063019c002402f80c20012016c05f000900ae02e8004805300cc000402780620002012c02b0001008e0028027000d00860028025000d007e0028023000d00760028021000d006e002801f000d0066002801d000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xaac68746ad8d5a347a263c75f175512d626384b517791b3e78e834d1e3d1b2e72687e71c9d1b2672687ed1c9d1b1e74488551d0d1b1672d8e4d181a393a33bcf1d12923c7a325c60b01361f42261c4c315ae2eba2c3c32917a20c92246c4bb088d06360c68baa888f125460e848c86a31824223433d8386070411443358c121a32197cbab0dea17a215fc6e10be50ade2d885b3055b0cf45d742a3847e161a150c6ed0fc21f5214fc96d12d208d214cc3df07b62ef2149c9eb1902279a005c6c50d8e0a6415082a51b560a8c19a832f00160a7c15682b71b1635ec6c68d3d057e0a4c69f8d7d0c963432149cd131a560a4c69f8d7d0cee3472149cd391a4a34dc6a68d5f052635ca197c32f1a8e0d4414b8d5a866b0d4414b83351abe35d40058d8c8d8f0a746ea46c59bae379a1acc29d1ba50a961ac86c5066635d415283351ac11b166c483331ade359c6c38d7d17ea35ea199c2a51aba356c15f82a78536350a152c29b065e352214dc3330d8a1b1c15282a70d860a6a363c2ab1a211b163568d208d871b0c66f85b519c11b0e5d786c319c216cc66f46c39756338402c8cde8d833a540038e968d7f3b540028ed68d7b3b8c17e8ee48d773e3c20a8f908d733f945638fe68d6f4044280900e8d6b40c41489032869f40e4004903a866b0cbc6a6834f0d5a0ab4694432f866a1ad4155832e8d6b1ab469246b3841a021c0ee46b1889e08d446889e68d5b346c3058d1c8d5735ec6be86bb0d6a08e2345c08100ed06261b682af073906162c6866a80e32eac0c2807103111a2611c8267046d1a1e16682f905511a1646984648d03164c39d467d8bd61ec20f4c1e903ae29c233dc6250b1a161a33cc5fd0d1e054c3eb466994e631d453a4663975617a40af87608cc30dac1b182368ca701a403281da85cf2ec425c82e68ca31a4430d864f8d3a08e2326c49d09462ef21dac3b5046e010406e462b834e01da311c0bd017e08a230fc443088208a230ecbaf082a0d0217ecbb111aa0bf45d7461b8d220524346461987160c8a30bc4fb085a13c230ac20d046d184e35b86b9177d18465538aa315422a9411c86b10d662efa307cfcd15523f3a306c9c9139a08e22fac9ef18ae27c22f9c1db17b6077a2f4c75d175517665d88495183e123a2ebca17144a2efa2eac36f073213fa255c51f0955174e5bb89830c8e279a2e7ca4b0acd17363bf877b177d172e3be8783177d17265d58baf0a6213042578337030a029c2e3c071046d113e4c1844e8b8b233411a45c38afa1bd45a98407152517062938a9c8b7f1fbc3f48bbe8b7b1d9462087628b73270c4df823883172fe40c545b78fe62efa19dc33b175d14a651485288b43380470b459d9c9a0844727458b8e1e10aa2b9c6f30ae5161662186968b072ec421b84b90acd16064548ad508b115fe5d884370976159a2bec84d0c061e84240457b8ed61c3c36787368af3229c11a45778bba11522bac69f0eea218a2b9cb53080e15c654b8c77153515be38b856d8daa1b32294c8570a5115ae5d8848d185612422b4c9bd177d0b8626082e08acf12345d8456596a2101c54b45639ff20a0c7fd4535940614d22b0cc09049d157e4538a928abb23244f7455b9ec20f8c7b14461903e11822acc36f09d1155e1b784ea8aab3cf47a645519f3609f47ce452fa03614ba2a7c43709c9153661284ec8a9310b427345358c5223244f78533990e1192298cbaf09820cea253c4a7204914be25390228a5b2a8c5508bbe882b28c420a8bae8a5718a433644458e1e1bc4222452996e22e5a293cb4d16862efa291c73f0e9a1cea290c4ef180e1392286c50d0d2514561288c050499144e40f86270cd9143662086948a132dcc5a68849172d141654a8c8d1531140e0c0817d0e61137e32786550d25136631185da89ab1b6c11c44d3975e130419e44d189fe133e0d484ea899313fc275447b96b611ea262c63516ee27b225bc76d0ec912be5d584c1083d12b63b68771177d12ae0d484f0895327045df44a7a03e0a3c810449b8dea2a4a244c7450e8611da241c7a50f4608d2240cb5308f71bd43e8446f92fe11ba23bc68d18a21a3a23ac7a10f3e08d2239c81f0c4e19aa238c1bb049911be4be8234831f063c5d5446b8fb631bc3e944658c52118e51389ea88c320cc0d8824e88bf1d74631875e88bb250c4a28bbe88b71ccc631873088b32ebc49a8c7b1265112e40f844a88af101c174445593061e8431785da88a725dc50f89f0889f260411a444d975e0cfc60b833a867f0cfc5d7444b940618d4335444985e20bb411443cb85ea0f2a223cb550fa1111612387930da61b3221fc6f3046910d612f81b104a510ae5d586f10eb910a60d18256884f0f841ee823688432b5456b841f83122eaa20ecb6b165a2b245c7441b80122dc45688b4d172d105e412882d177d102649b8c771275101e5268a4f0469100e4a3894104710fb62a081c102da09321f4c42709e10f9650a8a21177d0f3e4d983ce87b32d244508aad15290f3e4da823887970bcc11443c58de2293c36643bf97561d9c62f8760876f10b42228b4107610ed60808103046d0ec64458aa514e10ebe27283a386fa0dec114439192722eba1c7c37706ea08a21c6c96313d90e2e1a2834b046d0e26820905085930b24757438785923ab21c2c2c91d550e0e1648ea88703) (ReplayFast.packedGroup 6 0x218e44185e090c3123c5ff8706886310bc218485f855e0aa242ec4ff036e13aa42dc4ff01020e5242cc4fb09e1184e04d807d0c2520b601e816b0e151e3e31c83568f1b291c52482348eff11743f48402883b156c7b542e789422ec421282e685232804148882d08391dee25082ef09251b1e7a18f568d873c8479a46c19dee3c3235fcef71e251af636086bc8d73394c73346b79ca639b235ac36b1c791ab67148e3c8d1338a4721436786ce385a1c0cddb1be90a7614e8dee86bb376c6f7432d859e1b1c79142cf859e1afc78742cf859e0cb41ae83811d710b3e1678ef8865b1a24196878f1cfd1a262dd878d1cd116ee2ba877f1ca915d61b5877b1c7d0dae1b586c31c550dae1b386b91c310d9e1ad83671c050d6e14e835b1be10b0e1218013071e0b0a14ec353053a377201ac00f001a08fc0298449006906e641480070ae901de12180bd00fe06e403b436386d6253c4a983630d1113664bf85e304861e5430284d88ae7036406a85728aef090c2fc85768adf091c52487a30add151e51985ba899b2b8456f437f97062b7209bc4cd026d0a2e2a3828a85370a6c1bf42b9853635ac15c86b51b050d4e14d83530d5a35b22b1c5630d6d1aee35d86b68f4b158c3d248518d761e92425cfcb1fad20967e48fd690233ec47df48059f623ef23ffcf7f07091fb67af8f708fcf3d747b847cb9ebe3dba3e4cf5d1edd1f1e79e8f4e8f8b3c6479647c39e363cb23e0cf191e5d1efe78d8f2e8f7b0de478142c99ce60b223ddce7505911ee67258e5e8f6f392472f47b59c9639823d9ce211c69002e0058e0e86ff35ac1a9429b86fe0a6c6a2437f9a8235621a7d029069d0d86813834e86b340a48164317a04e40b205dc0bb1bed002e05d800b1bf10a9618b8dde81771ecc1ac837f06c202ec1528da88f670c5c6f247a9862e37821a7d02b069d129e80e84a68d6f403435b47a5a0161ada372d0090dc91e7680386e48ac73f8c2b146bb9fc2158a315cfdf0c550e1e7ee8386870b3e341c243839f160e0a2a8cf890aa21aec7ca45518aa23e82363cf0b0d7f0b3c77a43799d860de21b4cebf06d10d7e75d835e8d7b3adc1ae42cf87021af435f8eb5059e3b2a35fc6bf1db11af635e8ee685933a1416443559d060d52198ce8106611b0673e832c87031e3c1c086c11cf61b1c74546c18d823a623c7ce650f1b39443bfce3b0ef7389c361ce150d7337fc1b3cded06b70a746ec43539b020ae214ec6b5053a0d9c1ad8da11afe0d4a14ec29d1b991ad66b486ad9a823552155ccd105550e2666782aa869f0e241a786b5206d0d3e1a7903e87130e2435686b520691ab61a7903c8ac7158c7fb86b91fd9158e2b190008c5718ac7fa86b91fd518ae2b18ffe870f0e1c7f986b91fd10e1e2b18ffc870b0e1435d8f98870b15447d2438387061aec7cb43838aa23e8a1bcc37907060b3c76943838d7e3b821bcc6bd1ddd0da61b48379059e3b421bcc6bf1dbd0da635e8eec86bf0d7c1b482cf1d9d0da635f8edc86bf1af4775435d86ba0d7c1678ecc86bf1afc76d435d8d7a3ba2164c2c906ba1b1c749435d8d823a821aac38706aa1b1c74843558d823a7a198c38506621b1c74743318d823a72196c383065a1b1c746432d8d823a6a18bc31706f202ec6d2835e862f0a746e842b985720da41ae83551b450ae614e8dce85570cc435682ab065a0ae418b86c2892f3fbc2618ff084c7097c1318184875f146c1d744918a3e0eba036cbb116f2124424b816f00d9025e12180970c5500fe01e803f0a25178600088d1114a21da2edc2430bc2176a3bbc7bd0f762a4a3b9c24300fa01da343c0010d0d1a063b786808ecf090c05a809700ed19ee11f867a8adb091c2b647658486026c03b4613848618aa308caa11546184c3084529848601fc1b880768013002429445818b022eba2c5c58b17551d8e12184d888ab090c22a45098012142217bc2ef05ee0b945d7428184e60a02144c855051110a612f842885ab001416a43c5848e0f12223c44717611a2e061824301320dc40d7868a87af0f5c5f283d08ec319b462486728ebf27a462a89f08ebb093c5fe8252888b293c22240b384ce02ca3aac76717551d3e00388628e9b1d8c5d547498eca2eaa3a1c00110ed1d061418aee851f0a3c5b4473d800a2312397c933175d152e148854a8c43099c310441b944a106a154c0010551174600185d08e5709f451e440988122eba394c93d175d1c8e49d8bae8e4324d45d74127848e049a211c27d08451c3613b870c8e2b090c03b470b847e00d2175c00505d5061e0c38baa892b12545d8448f891e2ec2249c49317611c262488bb08d9b091c366433986722eba383c49717611c161488b8e86830d045d746e3866e2eba2a9c009172d0d5e12185da866700242a942a79586140453740bb86ae02ec6c28d7b0d4635f214acd3d0c8a34fa05dc6e30666359c14a83331ace1b8c05d82a71ab2350419886ad05560cb415c86c3062e333c5e98cd0852b354c6ab8295054d02ee69e80bb1a7d1c0e0d1827304b116e67b085b91ec51c064ff863506111bfe17c82fb04511bf62cc85128df7279c63e89ec8df337ec3b98dfc886310c4114453f801214fc2a942df97561dac16f466397560efc331876f04711b0e3618ce286670ccc6b746b78d6e4052372c6b720251b8e1998d708557))) (q (q (ReplayFast.packedGroup 6 0x2ebc7928f270cee3bcc36048658c7623e20c4c36d055e21940c4464f8d36193a56ec69118961a5256bc8c9140627aa03dc1d900f60772083c2b506510416082810717792b2e36f8ac70e6522f642288bc8b6b2b1c38482ee8a9313ec2a4405980b216d45d74ac99596110c564861e959713fc27684ef036a0e3a564c38f10b92af631e87190b562242153c881054d0c7e18f8c1d064d285e50b839294cf0224533850b142f308c1ca4a1589fe0e5249bca270c82279a3ffc27704711f963c6886a87130e2450a8a171e563ce479287e48f530e2449b46bb87121aea35eca150ffd0e1e1c483868aa328542a84497892e1ea22ddc9490d790d7e4a4835e8557125c15585bb1cd90da64a483688f7b25243de42a5892e0a9205dc49701750b3e24b894905560b3a35ac49705561ad22bac497055615d2196c2ab092e25241968f34853b0aac24b829c95730aac24b85bb1ccd0d9e24b82ab06cd0d6e24b82ab06b50d4e24b82ab06a50a5e24b82ab052d0dae24b82ab06d6390a3d9c00b0f6521461c488508ac70e242b147a587121e92315c3890c55204650b8810900b285c4024383942a0e0a1c2ca151f020e1255bca171f592ad650b8fae8c6318b43188234885309cc2144ab38c76260c4f3416182c205941144ab182da05bc1144aad892630043834aab81d2168c3284a7f8d02164c3b78a7e952308e4433889f15312a362cf842317792a1e56b856695071cec53fcc590e69061e0c38bff031d0d8e78e83631e3d29e65d884c102d6159a535cbaf0b622b543974a699c9a08847274a678112142c1c94a6584be1d72267c51f099d298e5a986f50fb129866be86a31af5297e4338a3f0ae1297651f886714e9295e2a289ec94a71e34512823494a3059c1388254949f222c11c4a4b8b1a291e415873293e73f344f98fce947b09cc05c825294770aac24b835b0b420d9c37c8dea94730c8c2cfc34706922ef22c4c59f0b120a8a51bcbaf1e521b3a509c4a70f3a14bc5094a358fa631a43e84a3390821e6414d4a318ae222a42968ad1152528ae165861c944b2cbc508c88314dd002e24b8dd71422002a50bcfa7148a3ea224bcd9d0dc2367a1c4c49717610aae155859b071128567c283ff1f05284e817834e94230a9405d4a0b8c76180c1ab4a0989721262502c63f0b522242024c04900721c2a4f9cab7156a08e21fbc3f708022ef233cc5fd0cf21f442d5843e83ab075454d49e3910229ba4eac63b0c7e08d24e6c3ff13dd03f607e80f90d19272e34981210d19241e34e8595120e2726623866c938f1a7c3508bbe938708e42d28650937f1a6c2fe8692808f00e4023870a8ec7180c3b149b782ce09e428a49b395861b7c22d44778c1211da22fc45f175526ae45282348d4f2eac3b586eb098d01e6048807883ab075454944f38a1e13cc27846a58d4e1a945df47e59e6e3d2c7ac87e493532d4c460494184e225024d3c76b047126866fd819f1bf9266e72687f11c9d266637c8deb06b90ae67aa8f668537180c3e8429785360a5c15c49959e4a264677d8f10931f37ec3bc8dfc86071b644158302931708fc11449878db21de439c49859f6a3f0a4bec7f5047125c6450823892cb182c3b94961862e0d8249dcbab065e1bd449d495f9c4a38b24aece4d0fea393a306cf610c1a3d8a0b9c7d702e61f424adc1ad035e08a21a8cb550c120d440b987d69277048c3a447e58fda10743ff8f7b100a0e0c49d47df8fbe1f92460c7e1118104466be8d7b0222045411b49598d9a08d244ec239079e22744d847e58fca2efa4abcf4912ab3d647b54951828604943aa407980f21c524a4ceb1057a3aca4a1c2791283059c126493d89721c1a238c27308e104d639981350e7124ee4128faf126e3ee449ccfc51fa524de428862b094e1e7418b852f06c124d636f87308d1f04940a0868e92671f8c11c492d8fc61882492c27b1779248e3878713046924467168e40921f1e04398486190c22ec2486cbb1097623d22c0c5b10b01242e51686090b621a32484c5e306ad05fe537817f14ed06460c881750fb1241e2ca869d0ce123fe34d85ff0d2523f60d888fb89fe139a475c8eb176123e6302835691ef17c4415866a91eb2ec40b3856691d7059c474c4c10acd239e37a860916b61f42471c81f117504e60a081390cd9237e34d85eb0cdd21ce433887291bb1b7c5638a7491b72064449881291af130c38448d593f2281c29648c5898613043974885910a1782461ca7510ce04ac09e873091831bb43ec48bf8c16026434648bd903222ee38888129173130c384471f948a1c7a3f7c51f0a411dfe20187ef0efd045e08c8117177922de28f84d0916b17f434d86988b1f163c15148b38e3a1c6c11a471f90c22eac38f848e9163184443385930ec122be5df852d157629ca44bc87d112e1d0a456c61b0d22050443348ab84e2096244ac57f1755224e38c871704691fae2fe87eb0fa522462c882a2910f09dc213487f8c82206c34d85eb140619ba018cac7006121ee0a581530d2521e638b856c90ef17b434d866e90eb19044ff85ed0d36207c337487394ee29d444488718dba08e2437ca7503ca29ba436ca41148608d2435c8810e8521a62fe87e30fb71f6c63087d690c729044314193832606642134867954a2a9c11c45db8bee176a432cbe10735062e5d5818b083d) (ReplayFast.packedGroup 6 0x15045f54b2d92ee2cb2638c04d00b60f3229aca270a6931be260856a98d7189c40d881298d306dc1be80990ee5257e72d86c50d96257a5e7cbab0b4e2f3a633c4a5094219a25f5ca5117d625025ddcdfb0f0237f24a9cf1d12a63c7a536c4a5094229b209ac13517761ce2485c84d12152a5627c854a90432a4c6448a94902b20544108bbe98c7001411c48bd96ee1e4445e4c5d82d2176262ac6050d19314642a8254989f16a46064c4b81aa036438786d50dde311a524ca490ad9134e5d7838b09a515765bb8afa841f287c2ae4209841e08245de47938f261e5411a4c3b8db21f843b5870c97c32f8461d8876929339e44198e768177252405d8c031be502ee05d8e08980737ec6fe8deb180637a2624cf3306e63cc2623c78d12b1311653686af991229ba354c6a90d5e08e2620cad90acd30fe26184b9153530e642a88410a2930de2d58234986b18244e548fb871e23ea49ec43712792d8e5b182c28c7b29c46398a748c7318e431e8234986717941ab4561846e1854043806100ce017405942518ac20942615cb590aa530a61b7829907a930965a9878b118224cc3ec4c238c8a113c4f34c21975616c460648ab834622aa60dc8410c4e1a4a60cc85504e21f5a60bc6271025305612f8623049d303e2c98c0e895326ec2544a1b8ed61b6c39c469f8c121a7c308852d14362b7234fc83b0d3e1a5a609c08903b1303e0918a828b5b16b42d5833a981b2eac426832e97c317b434d8670949f2cbc4338a5d16221b6c5274477945a11da0cec1df17c207820cac195033a109a605c9771446279a604ce4d043a393a5f7c39b17c20e7255ac50103b12a2e1278bef04a91ee627e8ba88f6b1ee43da8e4d1c9e39146068e389513150430f84e495032cc45374a398cda0534335488f84be06c412c41f994de07e4539488797562b542c5477f8efe15145d8477f96ee093a092c141024a1a5222ccbaf10d21024201877f0dda1f645458a8908b1204643988670a02316c5a08a7305ae223c11c8887073920163268a388fd72a042968867150a1faa1c2c38510210d7e1c2880486630cc41af49498176382a408cab510210de655a8fba86d30da44a483791e092c4e1b48f0096130da477f43839efa0e0a56cc4c3176111362268b08866f15c45d78a9b152e2b6416583368b932c4c2e44bd781ce2f5a5dbc89b176d1f9606d87e4980f10545fd4a058e262812555c0e71555237631388370d3e1a42442ca411109225638881691129219625088dc8ef71dec5d8482d85ea20b2161c00d05851ffe4bc8864885f253c33089530ffd0ace217836d05661a1a0c3c18717552ab65568bb08bf31e242ef85f906ad14fe25f827b0a7d218e4b4886285cf0b9c5d84c058a86140457c84ea8703125c1c04bff8bca2ff6303845497f727fc31489ec97f315145d848278a5a1844413866e97ef21541398a3497a30bbc326854b17a110e621c843b04512fd6061871497e7187c2734bf18a82139a5f6c61f05512fa631a8be7907e1e6c4714be58942123a5f1c23f04692f7e7bd838282cb05945eec0550e152f6e130825b17792f5e43386dd14e12f5636b86cc97a72a944508a9697a3167c1944bcf8ede1d3259fcb3f0e091d5609e81210ea92f3612f81dc871b27fc1c646bd8186031411445b38d7a201202cc0590b662eaa5e5c9ff13d9017602e805f03b92f2646888d317812ade7b38551956e3ddc2a84bc79bf6172c6fe41a19bf606846fe406780ca01a40ee406180c2019c0ee4bc58cde30ec33849a78ede269a5e1c84110252f063cc879704692eee0c1823897732cec3824bb790da21f43a14bb59e3a308478f4bb387663d42575caeb0b8b233c2e24bad80ae2eaa5d4c4e7184e13b25a7cbab02ce2d3a5d3ca270d192e963eb8c5d0fa918de31b8d3f052e359c53080b91aa60d4a5d1c62f0bc61e243fb4ba18b3220cc3994b9f9c721b2c7208e56948f1664523445385ca314c22949f193e2314c4f34b9d943e2eba30ac20b0c29103e2cf840e973713fc2784b9992ea25e411a47f792f2181c1ab46c99c9a393c36487f7177d2e5e5988a5c971305bc00682f5007a2e22190c03d06411b1672e86c51c7239025cac36f0a3e185a5c9c25517d609325c8c86715352e3e4bb8a230df52e365d782ad182a0cea5c5c0c50e152e2611486230e152e1e2d78713170716341514b7f848e0f2a4cdc99b12ba08e25b9ca030b3219b25b6c3ff14060c7a5b4c0c316c92bb657689e696cf0c94608832296cb026438a4b63816a02dc1144b6187fe27b25afcab51f712d3e26082c4903b207455f8704968f0ad411b440f893a193408283f9081e108a5a2cc1107312d0e324864704692cce3708a6c965b2d545914b2b85960f5a1e8c3d3182a0f42593c8d1126d2c861ce8bdd072d2c7e13e8bbe963b21043e84b1b80ae14c258cc2cb05a62c5e54e8c5f152d2ba65d58ae916272ebc5d5804f09820cec01b84ae96232cbc51f8afc96130cec19f84c305962a4a581c9ed0612187257eca7118b229da57dc79b16a62c8a30cc2ef0c3104b609681d895ef229c3a14af596622c8a578c4c1175d2bbe1728a1f15db234c3584aeb8c6a280c4f44ae980ae17224f1c2350f1a278a225c59908952b9e51f8b5116452b96094813b024d2b861cc839d01020abc11446538ca6021c1cc4adf9e0e)) (q (ReplayFast.packedGroup 6 0xe1c4b04d5582ea193a51ac8a111161cf24abcb5b0c12213437a8a348707332c4ab8bde85730ae41c14cd19e4e33426a8cefb1a6d353e3658e569a9b09e412c4d4b90d2230411c46a9800a1aa26a4c94d0c9d351e552889f15393516555823890e321c43344d4381ee03a40778a909a830de47e24d3f9696271a69ec1bb0a1534363c38d0c9a773bcc5d78f090d9e1b0a66bcf1d1e3e254c66b4d39914a29aa5dac5a515b904ae095866a95bf33445da8ade9a6f3c446984cbf84de256c12c43eb997e167472b43e79ec23d8c1f383eb177934d673783549a6738146664107868a041a3c4c4f709e1156627f8558845f0df411745e78bce1e22698cf2519a134be16c88669a5b0d742d043d1836a06dc114405f80be01a41e84d2b874626523c4c789141510a605c842885a31e2416842eb868a0baa694c79919cd349e3768aa70dba34963f0870c9a4716847174c438b421ab2372c5fd188514be372852e9a433bf47884d1f9e4a33447a24d1d90ce2a6268dcce5000a266a65fce2f173f38e45cf8e41197d34667aa8ab69a2f39ac1984d158b4238bc7204a139aa6359c53086b4883b3d643f6841d0b662f7c4128b5f1f8a3f4c3158a129a270b3415449958a1e13dc2754939932a33423d4c82516be24e43d44d119f9a2aa47e74d0f8ed61b6c39b4d0d8de62f52685c051016e20b2669c639046a16ac1514a9599a608a2202c03d006909a6134840515291c0e05c825f0e0513b628884f709d91b0e36086c2908f1e1c3c48234811b0934046824e8aa7211c2a94d0983660932683c4750ec5221e5d585b1110d34162c9869d0ec133de6748cf68273169409c87208cc71bbc36642df85be2eac11c85a30cc51a0634082389a0709b412d82549a031e646194cff96922efa67ecaa70db632540af82c08e6b1dbc2c9873499df31846774cfb8292054c3e941798472219c0bc866899f3289c4f74cf799de33b2095c12b0cdd26567848baf1de61b3c4ca4cf593fe19aa619c607186533ce135825899e3068c52849618ac61b944b04cef81d203bc6704ced937e270a675c0e9138533a607380ed19c1339e2f287628863222c2184c4381de03b43278697188626fa672ce4d043a393a671c64f1556168c626cc4d0d2d33864338a9d0ae2227c66fc6ed04713376376857099b7099c11c4cd98de615b2022c03900892c7e58f8bbc8e532ebc1c88c430e512bc65788baa8b1f16ac2c74cd7929e08e266ac963143e27ba4b0c4a70a5e2582669c3a30d0d1e763ce852e996327fc4b18c3c989312f42cf4c3d8c52288c4f74a3b92c6288c5fd4389989230f41c4429599620a5451d47a9987a1ea2361cc490d850aae14a8cb105551f1e62487c68aab31242aa46b5852a32c435a4575852a32c42ba429d852a0a7255cc29519622ae21b3c29519620d9a1adc29506b50a5e14a82968b4332c42d0436b99620a541b547b399621eca005ccb10016388471b44a7987a129a297cc3d0a5d33466248f36999f32c470e4ccd9962386a665cc491e7116162c2869299932ebc51685ab0e5d331e4548a9c808b01143854cc58dd62a9c64a49338fc224ca196c627145a23fc4e142cf9962312414a82cf0d8632d41964a13987a1e945094cc38b3a38e2660c521036a0e8a65fce591c4a1ab236bc6d7150132f665882951bae0d9a65dc6ad0d6f1adc1984cb988220cca65bc603195932d67838bb51e1130f680b8b5d20312c6e72386c4832b2c6c5d741938326065414c42218cde30f4339421d8442087411b4cb383621ee2658ce110366384a62eca4518b932be5af8fc4995b234446982348d7303bc074886686430ff41904431954a29da0d5c6b90b7504be09781ab03ca32b42188bb0995b03bc074886680ef026c1b880769957167c14c840b07ea108a654c2ef0b3e2ef42588340994f12c414c4ca585760ca25c3c63311a62e1a651caa515f93286213836f073d299e1fe8a66993f12943844c9d975e104c02b856a95b308d45cc87428ad72ebc26082ef0dc5155e14a8d6714c20d6a1a9c29506a507960e781e5162d142e28f855689a32c2478a446b908e2b4c2a94451901a398a218c541172a2bf2159c51f06de13fc2748c3109a108be04d83cc825f1bd40ea8ad515b2327458b81cf025e06c45d8822f09fa2bf2117c541175210b457e422d885a1ee210bc38b042e167a097c1cf11360b2c3cf878b08ea06cc11f8bb1175e1bd40978baf045a2ebc5d88c01045e2bf411f8bb10a161dec218808108a20762116cbb105de2bf42b584a10a160acc1168aad1562020422881d8825f0bbc57e84a10a162ab4218868b01020dc438a860b012221344ea85a908d61a3430e838b043a04bc0ed435394c20d4a64ec0e901de219a64dc243046928164678a04993318244d84c97976212842168aac9823059c455480390aa200c28a465386de13fc043865307c230441cb4c95953231e454d48e790ce1b6c3344365909a239a085c10b06ca108a533c2bb14cd115630584548cc33c743308f1e99270cc472b8e6a992319141ff8308991f1fa43864949810608da032c39500ca0e72198c949066116ee4a485ba86ab25241aa47bb92921eea164c94905910b3e4a482ce865b25241964c8d964a271a1cdc237084e0ad41cd4c898dba193a643c4a11761320e2e6873098fb06c412f8a8a98f7) (ReplayFast.packedGroup 6 0x6e2188c627103e0c422bcc5791361176e30483cf11422d6c4d84531886e146c29043119712224c11a858d0cf619fc3b040ad93fe0a7c4c680ac855b32b444982350b1a334a056c58d08e5029605280ad055905ee6f084c11bee0c444b7896912da224c298841513b605ec6188d7905de09a414f823f0c3e06dc4ca827b04da167c2d6867a82f714c46fb8541144e105426082ef02f514c66fb831112de21543208de1098214c461884431af20a7c11f861f036e01f411e827b04da1c5430588bf1be216ac6954531898215040b38446862314c42218c31148a0bbc6fb8de1057a13046bc83110bb6289c4ef81670362203c13d826d0e1234ac17f805900aa28ac30f8743048619ec11a45db8a62110c61882ef1bee215432082bd0982059c0d8823d0e120bfc4b285db13fe17d24b2cb8d00aa37c430f83a312c90c4626082ef17f6289c2988641186237dc42a844302ce06c413c825f047a1c2418882ff06262e3402c80550c3e0e8c03e871501ba182c35186969a5709a41778b8d0f7634ac2cf4da58a2e2ef22edc42d1af229142ed8da5195914c62a082ef11d505ee383844705fe05ec2984dff87720ecc3714df79bee30c404f84431b8937e64488059171937de17784c10a8223d22edc8631af22104320823f1a162f0411a8603174e176c49085f4932f13045a086df02ce16d453745db8bb61e3c4e5899710ce2bf2697caa1154634ba6fac517197137c602c80570d1937be0da81b70dfd37b617f8b8c9bcf0b2c45482ac8d671acc26949fb93f617144f74de5814a02b430e4269894609a24ccc3811a6626646544de390820cd26f0c96b1b4537160b38dc49ba7150405c8dd29bbf2b1c3834ddd82d2159a53cc4c114f237542b34ddb809e0d2c5c64dd98c6a207c43a8d0510cd37560b182289ba7059c13c888e9ba310b438347c19e0e2ebc3e287c11e3a3c7c4a98f15129e2c244cd8dcf9cae0d5210ec7f118c608726e6c7e30cf9350e6a18d9698c32a746308a989ae72d6c6b94d7b961235ea0becaa702fa19a26e5c0e70dba365a2cac5950d3a19b26ddc3531b7532ee65d8efa9b9318243eb4dc7908233b2325c6f30c953716311888e9b87271c34944c389862ec26e0cf290f8d36fe6a98d67142629846dec1ab0d96085a35ac2170d6a36f233bc6771de536f636581aa9b770e046994c4f989e2eaa480c88d120136e651f84809b6f2eac37a893b03231f440c887d889032d4c5d586f50902298c49d819182960642137c26f04b134de27e81b109cd07565d78f090d9e34da0c8ca9b03aa064411c4db592b630526d9c5b1174d0d660d5899b000633921a7c359069d36c64ff8cf88383070c0e04daf945a35a26d6c6030d1916065d78a2d0b0136ae5d788a9145a29aa6d4c6cb0d6d31562d8861a9167211438d88b30c723152606c11b023a3032198c0e70661355e1b788fc950b2eac4228d56898f2a14263476796263c520dfc1bf0ecd369e221861f16cb0e8c5b24a958c3e2a522d7c5af175507060e083ca9b4b090c30f432f975620fc38e85a9065d2566459895898572dd45148c2a9b472cbc6654ab9902e2ae26d0ca39047112ae27f836f0955367e66787c71ab9356e2d98d5a9b3b33346ae445588aa08d267cc62919f1366e0d884c89b33076401d861e8b5f22cc11a85af107e0cba6cbc78512661ec26cac6d10d99364e11f861e99d31bd40ea4cc796a633bc4208ce919d90d865a88cc6862f0c5c1b04d918dea312a677ccef1a85363e45088209b1b0a5c1a98d671aa6362e6348d0b0c3d32de65b8ba6845f147c1174d4d8d7a3532264c36f099136263e283550707155458487c91e2a16cc79483830f51361e48c88209983146c66083ae9b0b33145118c95066223fc4334d83944635a26c0c6d1047130be61784e69aff0a5c1ae4d7d8bfe1a626bdcf151aa33ca46664d0d9aa23d12683c4ff01120772680c78518d5332e51f855c98972d6c4548820883b333c20e43eb9c4a38b434483ea8b773d6c7b542179c4a15d40d58cc30b75085610b82150b3d18b63168d0096c71b7438648cb81b6034c6834625802600545b1458f919618942c74bb781c61e7c6254b8981ae036c5db47bb8022003c5c443698f760da2164c2c906d11ef63dd87bc894f0b243de4359894e0d6218bc4a7062d1f1e66587c6999f332c7a54ccd99963d2205dc0bb199d0d5673883549953381c6664c3399522eba207c4a3081d2f5e4b38c32927b24f45d848bd8c8222f2507c0ed17ad1f9606b87e4905f20bc50745e792da179a202ca431a1902de05b840498d302d46344abd91962af26bcc79714861bcc43c41318dc204c2186c059061935de3cc8607107e11ea6bac5a30d2135ce3798b1c8d5335f46bd86a902212c763048b1c9ae32a9c3738c949adf13f42734ab98c22219c2f68220812f020404b45bb957216ea59fc0870165205e41188170a59283e5078b3e9adb20fc6b5c7851025154e5ab855299c7395c35b4a35879e219c51a8238866303a467142ab85560cc23c3c6f30f0e1f526b4c60916b626fc34989cb10ce325454e86ed1142193a6b2c62f0c6608d26b1c1130469358630089b09abf13ec5d446218bfe1882626c64f189a19426aec7c91eb216cc7b58d5b97be1ea67e08fb30c1e1ea26acc5a10d11355e2d485e892c33f0c7e98fd10c56)))) (q (q (ReplayFast.packedGroup 6 0x2f12056c8bf0a5102762a082d9086e02746ec887513fe3dcc52280ad023618d440f8d0514c23d446a98353092e02ec00586cf098235e43f483cd1c4a38c43da817d1af202b409e8c0682fb3f6c6eb813d13321c045fd8d291c5a3c246ed8aeb1c8e1b1468d8ef30f7a1f140be8167052a16d46b38215182e32740ca8683047231d4165834d178a264c39e43cd92d6368a1d3c5550f910b6626088f4823702b451d41198bca2f12067c5b514a502762a080ad0c8206c44208269013a13040678415144e23ac22084431b1635e408c89db13a2368c0b386231b8a09b413d8d2b00b2015430f83a3048605ec4ca85c50c16167c384811b0d2e2c0c3268117074e0b6208cc0ad079a23ac22084431af2362c26080cf144e105432081b1108209a404e896f12d625b44b48c81053e2654449823f0c3e059c3118dc50b6a05ec136827b0f72182c2cf811b0c3a16b45de83a70d2e0fe408c43cd93fe1d7a08cc1190845033e1e68d8b0a82033a08dc49d0692161a067c841015a19041e68441088635e408d80cf00aa37c41d1861f0c16188c0bd40cf908219046bc80ad052611cc2608b8d1b8a19040568da31af206c442084c1019e180c636826d04f634aa067c0ad0df60a4c6d184c10d1a248455e80c9019e34aa239c921196d046e320829308861104420896f053e08fc08d861f117e188c0bd43cd8982059c2b342698a6e09a21c4c6d5148629ba15fc013002e0afa10dc3450696086a188c3d111f50b661fc8422857f110c53c413f827e08da117c98f177608e210ac6db154e19a2056c2ef16f6130405681670b6905e65ad83cf1ac228d2056cb771bc202b46c684970176002c2608b7b1bae266471987b50d9e27644ef89e1148a10b421b81791af23f6c62b8b7516de3dcc10a884116ee37840568b7b13be35e4221844118ae08bc12185c5195a13040db837d132a2af45c68059117e188c0bd422f9bc2187c02a87ba842b354c6ec8875103e34a453086691a0a171465686df182e08e47798f091bb6389463a8b37000a176c7168ce51ea2391c36287bd0f8a05f414a8d67082632740ca82cb069a1cf44c989c508e62f145e3872d138e16843a0835d159e37aa0bece250c1e3ecc7e0900507d60d545848f151e521f1c1c48f111df61adc35681b1056638e20bcc0e701da03dc36d8aa70dda05f40bc870c826b239c51a40ad815a27746f0842d1af2291462b8a19042a37842168a4516ea2dbc5bd88190dbe2d043c283b70bce265c33488831542224c3ef85ef026908561888b771bc2362c5bd8269098202b45138a19144621044e989dd082a10b46bc84430882291462b8b7516de02742c4824306fa06dc4ca87b1036e0df420a84c111061d0c1658a2b0ad608bc1a38059042a2a8c550852d0fd60b6400386971866182c28b83cc842b19a457e8501180a0afc28b82148f63224c11a87b9157a161c2d6847f093a0a8c2cd831f07f2188c492888e8623376443a881f1a5219a4682831109a917be2f787b0924b09b44924abd84d213041a381670c46223c384826d04f60c1418588048f732af42c8834d1201162630f80550f7502b605689ff0be902b66f0842d1af2291462b8b7b12d225b414f88930b1202b44cb88190dbe2d041db89891b2d02b66f0842d1af20a7c11f861f12da25a44498a4518ae16240568c6916f62ddc6f084c102ce1c24251896d12d2224c62b8d79053e25bc220823f07a2265430f844300fa20043dc860b0c4605ea3dcc841047e0f442608df101fa1ccc66986e1171a097c311888f03c209ec10a413d92da25a4449829f1902207c09e858d0f72262433540ad90ea02b460b421b843608526f0cb7716f637846f784ff175137865bd84c111e92af655e8df89bab146420c83328ed3269c3b44d6f8ede1cda65dc3d11add32e65e08b1c982f219c53a843109a9292e52582348a4b149465c4a6d903e305a0cbc197046d1abe3578a6c98db289c65682929713288c32086fa93f705ac6ea47578dee1d5c162421b843e086c11b49f38c3e1262103c13f040d25966eb899891633f6c31547e9903e2d0436f83b70be2365a3dcc9ff053e163451c866b10ce263457e413d8b261d8409e8a828cff22c430885ed178919ee16b82388a631f4c63687d482f706dc3b9409d8a8237840bd8531013a10b43dc837d1bde29e2298c4fd085a15040d884e682f715040bd82bd05de25bc04e84c11a520df453c8a450c3e08fc0b580551af208d438485e11bd906e636d8aa714e505ee177854102f613046f085311bb23f047b98627103e341443a89f31f6629846a99005057a21046bc88eb148a2bf44cb8501166e2cec0568e25099e34a471c86cf0cf6288c5138a19145237946ed8ce503720d4c24b80bb1c62391472d8f091ea2105400587b513be17147798fdb1bae266471687bd1c821f1472b816706aa1c2458482ff1e2a06547948d670f8e107414a8cbb03a906e618882390db606e4457467b857a27fc6bc8dd915fa02b46948d530c4e265c7128f73103e341443a89f31f66298426089fb13de3bcc656867b0db629cc0b385b48cf73c243678353092e02ec0058e310f6a39142608dd71332257c3de87c51c5a39046ed8fdb047200146728e5706aa2c2478a8f290f8e176c7a883891e22059c77d87090d6e0bfc3568b8d052a015c6b341b98fd2) (q (ReplayFast.packedGroup 6 0x2a020b8cac30c49049625984bf177904264bb8a1f11a6385c4f78a3f1c362ddc5d88b7911a622a450f823f0546044c0b8812503da234c70b8e1b16e22dac5bb8b79054604240898bb102e204940d28a1f05de24543898bb111522eac462827900ae173c16241ed8e5e130c56a8447175626dc061861e83cf3ecc7ad87ed15ea356a0d2cbb11152287c5a88977127e10242618ad5088e2eac13c8057058a107c4db86f708da02e45e98571154e2a8c30888d513f2172c41485d10ce6384411c412583da25dc5a88a1f1152385c15181131122386c5d8817116f22dac5b888d301ae034c4918bab118a1c24177872f0e462b340f581a503f63164392860915ba13544d881251a5e079c471823883f72dc43048add024a07ea471c5bf0e1906960f58b7916d62dc450f8b5112ee238c45488910c122b744d8868d024a079c0d28239177e1bb4557857089ab2d444bb860915ba1bb44d881e70c9d07ee64684d483db386c5d882a30226234c4548a1f1c2e12842528b6b16e207b450f8e171c360a8c0898bb111521284252897716a222440848b7103f6385c50f8609024907ee26a860915ba26c464681e703ee08e436d865b0e6107b649f8acd12ee2d4450f88a91122182456e89b10d1a07b40d28bbf137a07ec34e8d4f9a9e08e226ac86715fa29740eb84d49c3b2154304868c8547385c46985ab0b1a0a8a70dce1701aa034c5774e1988da0b1270bc0d701aa275270ac6f70dea2d3a709c601095226c2708c151028e26c259fc5510ab63d9a2e7c6f702ce23d42e7846d05d1224647385ff02aa1a52362c7191121025604a8b3e88531b146008428985f30bc2754e0f848a08c40ee4e0d8796304a659c42d0a8232ca705cb5d0a361bcc2b84abf96ba146c410482391261cca382ca0d16762afc41187049c1302745d84a2f976210ec2b3442b975616c456a842a8a132b4451785089b4b166c33945f78a1e3692023c047045117964ff85e50235177e2ef85f706ad381e1a98ac49c0b166440f86749bb718a4511850c8c2f150430b4cbf8176375c1524b7d976215145be413f827e2eaa4c3c9870555256606a895886d7096c65f4161802205821b3c36706d5372e07b8dca99e3207c67847eb836e1faa435ca4110d529e65208a78857f0afc5d841958c4e0652680cddb175d30ae4248c2a8aa72b4c2a94adb9082340238dc4c315b515362a684e4837f0ddc0df43c58e360f12505c37d038602f403c49679306282a343c37b0d0d08763fa821c8c5b259c3164e03810e2762700c01d0032065a6fcc023003e065a6fbc2b507ba2fba484c983121111765d7845d0bae1022017c341005e1b8a2fdc8670472228458b45dd8bba17ea6f7ca3f166221ca6f6c4a11559307e40f8c1e9bcb0a645f7483195822ca44184de1903e04aa6ecc69b1789355655d89c69493292436a8a7510de3552646cb291919371636d82c09b532cdc59d8bbe9b47272c11c4949831a00b44a44d9f9562159a6c8c2fd15d5363656182d716e606e4327483190621c126c5c69b028e1a52643c2fd190e2182678c83319e135ae0778d2c9ac7056c6b14d61857a0e526a7c6db14b934b632782390bfe1a52054c0a917dd34ae15783949987013c20f4ca58da6291a0cfc237033e0b020c5c83b0d2504fe0c5818d009e04fa016c18d005a0b12650c641144e0a4a640c08701e70f841cc40f1963a03c407986f705892da603f8b6898eb207c3888a7e983f1c4450d4943867a1af44a14c1b9762058c221844698272ec4250842d10c12fb65f68228837f01fc0df406996ee01a2603c84115a230aa358c627180e16343584c07945632b44c08cd297730ff4020839a96f71b7c5988a74968b12846524b0385fa0bbc67c8bae95ef1f7c3c287da95eb156c7b5433f975e105430e8bd9067d2bae5d884a5091d2b9e0b4848e958b37a45d58dd70df234b255ec25f09fe06c46094a81836213fc03d4a7991022bda537c4c3192d282e3d08a0a94db28142228234920f280c4834a5395aa20821e2c7a307890dae1b58d16947b022c044844a945732b449b420b8f222bd2103c20b040d171e41981dc806f00dc2e3470187fe109c4ec839d010e2d1a312c6df150117862038235089e1782034c96b0e01018e03180688133026431249fd966225dc57349e1958a124a421c843083525663788958822f0ad46504105822e041456e468788821a1a4efc229089205860b08bdc93b32d141cb406980d22d144ec49dd9c5a391c4af49db95aa3642337c5f113fe19ba4ecc06900c60e5a1cfc2bb073d0dae1a984971be634cc717836b1a9e0aaa4e9cfb31b3d27164e38c1a9343219c69785a50d21265e2598708930f15d46d448e7945a17fc4d848e39762109425d84948bf717ec1ab4339975e0ce460f833e90d7229443547eb801a0e3c3f4c0810e29065e6fd8dfd0df22eac4d081968f73109c59041af835e29923d8cbaf115228b4397475796a617f43ee47418a8223f2362c25f034628f2341c8d1168516864fe8bb885570d4c24b8df31a660d742d083eb1c4a15d41558cc30d6d17be55887028b5b165c541458998121aa229bc64105b1027604e82ee832b2114471409d813a10b40ca42db85b6261c20f40a78676029c37143f990aa1d5a16cc8411ad506562a088ea82fb222c651413d90821e6c536411b8c9e) (ReplayFast.packedGroup 6 0xcb45538570814b079c5d884c10c860adc51188ff00b208f41248a45086e2f4c0528643047a092452281e7056e2ec421b80fd021e09141188277154e2a5c16584ff0301029611c833100e202921e2cbaf115216944338a97153a1bdc39f40a980b21bdc3ac8b4e814b043c15b8bb10c8608f41248a4503ce10dc07e800300b2288c122823109fe158401080a5101e200460740a594760f142708c0b12ee0bf45b080a50152134a1e2cbb1056e190c11e8249148a079c21b80fd048a0aca0c0c05905de1aca07eca23108218244148b5b1bc626fc6b489cb0e7e219c37b8b1d0fa628cc5e98a9710161ff43cb864f114e060411a80fd15050cce3ad875919290ade5d880c50186187a0f0c3ef084501ae03582c4810717b4310406789960cca031c067010e018c0594073868a3162037c06f03c201cc041889083e3022427f8d2a83cf07c45d581e7048a20341b282b3176107c65bb81e79756079c1238bb1086e291412582450c86110435e884514460cc447f81f1056e2d746cd42b783e21bc407180d517620acc65c41f18de22d441e28bd31b01079e0f8810f1c4a32fc718863712ca27747b98bb1086e3f6c3d987b5175629144bf824b0c863bcc3de81e717622eac15b80c50186187a15bcbb10c860bdc5a88437021e29141258249048a08c44228a2309b60cc447f8867162e0b2c45488a711422ebc11c82770dd6389c61f8e350e120adc25288b3103e286a0f3d0050882110c3118a3b0d7a354c7a088451c0e0fac1aa8b090ffe2ebc78486cf0f8a3c540f38a2314c2359c6f48bab0c12360c2448dfd0f61079e2aa8f291df633340f341f18c86288c5c4897903e11ffe56a8dae8f63375c155473f80b2130c3ad82c48e7329dc62d8a7285b73bec71b41f393d632144f441f194062f62087c785021d04e626085b4821f29144bf824b0492190c0f88bb1086e110c22086bd0ffe043c09c8975112504e63ff813902b621e209cc80f1446279c08e880711fe2ec440d8235038e04e42618d8282731c2425286df037229cc5528867189a164c0918730821f2ec422184410d7a1ffc511843703e2206c522897f0496092411e8643021e101409c8bb10886110435e87ff144610dc37b81f11036092c124823d0c8607cc22184410d7a288c124823d101221145d587b1098613045d78cad126e22a46648b9883e707cc52284c31b0507ce38484a51596195c36f86910e72016439f82c4821f2f54087880916de2dd447f81f3098632546c289a115e107ce51188ff17621c242528a31046a2b2c2c986df10ce219439c8a73192a2ce40f9887d138e08e4348805905b5043e5ea87ff14462ec440d8c6b106e21144248bab021e2e6451884c30982325462f8bae821f2ec440d89ed1456279c4fc8a0711aa2ebc2608709159621940878c5b167226bc4574c5f91aa1a12518c7090b1a2b2a4d7c1c704691ec642286f71c7504e65d8844308821af43ff8a230dee092411e8643080a04e42618c5f058a01646f141399762110c22086430d7a288c37b813900b2378a09cc4430882188c40d86430d7a237c5118437148a08f409c88a9114e22845d78235169e211466287b0827326bc4338139134a2d3a4d7c437148a31824d2c84506611ec62d48c4c827304e45d74485968210c4644866883e32ec421b8bb1005207c4061861e83e32ec424282fd148a092411e864314460bbc5d78dab03e22ec452282fd0c8608f4124848505de36ac5d78a2310122dbc5ba87b10dee0b1402c8de28f6323fc4d08571192a2d2456689c7135e1a4a0f8c9e713d627e45038e3b0dee07c42d285ab17322f5440388ff10ce38442b88c95169226945668dc283e32ebc45488dd0f6207c45188ad119fd38ee32182c500b2378a0f3c1e71c6f07547a24e35868a0d2c2b04e2b95b60faa4bfc97f085a2ec2672cce50d6d38a60138b8c8147028c01482289c43109c4ec41879756109c016804b097e064c0c3497f9c4225fc1778bb092ff2ebc51386431c420bf44bf8b77126e260440f8ab3112612d2504c8930d6125fe1258245175213f247cc4c309290fa627d83e88b0f1284504432992fe23e209fc193027d01d625084c1093101be03a806f11210c9619483ff064a166c2c3866c9c4f1e6c58e4e23832a2eaa652c71719491ffe2f187fe9c4309241258be488c723242314e1f8b321cca310c69b136a18825f2cbe51761386e1778711175613046ee4e17857a0aec53b4e1191522d5c5688a9c997b37ac6a98a611979374642286411b65356e6568a1f0e5d03ce0b4856681d703ac6144085810a03ca692c61b0d22050411c447f88fe110431182508cc7248c3314d138dbe208a66dc2bd0576219c51f8a7098df13043844c6585de31ba62cc2b5064d1c8e632873083e31cbc0f8872297b317144f54bc3945a378a5bcc2b11a250fa628d83e88a9f146c2a74af58fb2052c3e84ae98c82289c30d4aaf976212846e846af958e1aba4d9c59913651b1606985c50d8924fe5d585a30ede0efa36cc6d91a49238e5748bae914718044da89b082c302fc01e816091232eac0c68bd9031d20a63048a23108219043494725931e336c0cb44b58f362f0a066c53d1be9032e06680cb096a37d2132c2650a95173e11a88a315b1135625284c309290a8e5ae8b550a9907ee5cc8a7883db2edc11a41a58112))) (q (q (ReplayFast.packedGroup 6 0x39c675448392da34a20a6c18d014a0dbc1188643047a0914124824b12fe3d4415b88af1762110c22086231ee611b421b8bab148a149c7b984831de62b5c406880f0b1e0532241cd67052e125c05d800b12ca38cc3da8cbd1c5e2c6c5d8846706aa0da42ad8f41200a2eac7ed8fb3161214145d884c105de1c244208c071b3610ac5ae8a9d10ca2b344988b3d1672120a282cf071e2a1efc2aa87c90b661ea45ef8f6b1eb233347948f1d1e3e254c4a782b30a09149e6cd84ff16ba21042158cf70ae2201c3ff86ed058a1cfc6e3802715ba1a34002861f0d46182c01d80631292383a0a6c81b0dbe112c5618d8d0bc622040a682348a0b21043c28d9b0a072d746a54483938e2b72236cd67052e125c05d89651c6632f47178b1b176210dc802800b0f6a2eac7ed8a451f662ebc78484c103ea3d042ad836f05de1b3c6808709094a07dc1f58ef308ce1ef46c444679c5e0acc5cf43eb8636241c43f881083ef0dbc2ad8f41200a3f6c5d88fb31c4a0fac15983551c720da435687c50aaa1f242d987a917be3dac7ac8ccd1e523c545848b131de6339418d8df683eb2ec45d5809d175d079e56689c6831b22bc37d8b77056e2914124823d0c8606340f389ed13ce2c9c469848308da07d402c891d08ce331a0fac9f9140e2ddc2848a4511ba23541608acd0e4214140fa894d03ee1d6c327865b0cae1b6c37385030e19141646e872115322a7437385271a921aca236c8af0df62ddc0f3864313ce2ec44f682b7049208f423684c3148a190c6168cc688db27e45038509103e154402c85a5123a0b1420f86f708da1414551861111aa219c2e5883710f61d3a233c4671c310b062938bbf164a2c8a0f3c98113062ddc449813c831b1bec5bb8bab115e2ec415b8a4512fe092c124823d0c8613041778709094a079c4c189811126063435841e78c862ddc4f388411af211ca0c6c81f175613043d1856f0daa204c37b80a9058221240c686b30f063234524414d9406112c449881f0dfa1b540a681e70b2a19ea37dc24b014a2ec445782b71ea225fc7d982490c861bec05f80bd0c3d1bee5a98b77148a1bec1058adb1306260444946fb9ace0a8e14b84970176002c4b28e330f6a32f47178b1b07d60d541b483cd16ee13fc7128a611aa6156c7a08bb117562ebc2608f731bd63f6c30782ef1a02375c6bc813d0afe138438c8fc1089e1bec4f68ef30e020a8c6fc8986915f2ec415b80c50186187a43cc96b1795201e52284c308ce2a723ffca450dee11b454b47ed937e1ec64338c608eb7119c23682c500b21aca175c427056a0baa359c8410d2118ae1778bb089cb146c5cd42b7848a092c359862b175e0adc5d58ad506de1392359c2b70d651d663708b33191629ca359cbab0c862ddc5f344e589ca1bd455f462b9762092c12482b7048a111c26184b917561bd44108b5d16a6153215bc24b04920adc5d884c1088d18864338d2f1ae917561258249176213042234561859a217a2a8c841196d10ae552842a88f71b2c155442b954e33b215bcbb1175e092c12482450c8611ec5bb8447098612ec5a98843147e208463086f315460adc40f84c515f62bb450389f914b629542bb842b19c111ee27f8ba88857164c64142b78976130c5a988210de628fc630884316ee1e6c22782b711a620d446a89ea856f2ddc22789831302234c46289eb1ac627e415b414382862a0a172cb7718150b6e5118bab108a2ebc6d58db30b62234c4688605116610ac11a42b7902e204a151cf0916263c543df8a370aaa33347ac87ed0b6620947b58bdf16be3f147e9862b0ac60c5c29783871fa23f0c7da85511ece0b6c7aa40f192ee25ec47e40a581e2091412580a5056e0a8c5d782e501e10ade28d854c841f280c10742a3849602940788249176212e422340f181e2091412580a5147e153461388fc821f1bd45d68e1481e3043c122824b014a0a8c11e8249056e15841b28a2308f62a744548baf10822eac3218d6901e213045d8447b97562c7437b864309861cfc0788de2821f2a942b082b7021e175441f847b0c0231d411c45d5856e091412580a50492190c5d58bb1088e130c2608baf143e312c379836f11fa2ddc4bb83cd165a2bbc5b085010fee13c404583ad0ba9054e304884102a5158612580a509550b96052824b0c862ddc17282fd121a2f9c5d544d5947e351a1e2c239126618043ee432d98ea207c2cc8da082a720a451181531b450bde3708732856f029412582450f3613fc5d4410f814a092c087879b056d043e122810f04960294151815c856f0dbc47e415d908218240b9410f814a092c1248245021e057428082f7065a190c1e282b717610f161e280a50496092426a42f7954e111c2618ba919160d8215bcb7705ed0576052824b0492190c0ae832d078a2ddc5d882f709a9057608780a512fe092c124815d056d13565758c1e878b0294125824917562ec425d8446865b0294125824503f5057655380ed01ce2d4451f8a5f06c205745d884d514b90ade05282450496147c2a6410f821e2ec20fdc51d0a99043e5d780a5049609242ec84a5088e130408741e78dce36520c0ccc51755043e60f8baa814b2d6c32182b7144602946f140fd846a17140fd40a590820adc5d88a23086e079c5228249047a190c47f83c5176210dc15b81e7148a08f40548bd3014a) (ReplayFast.packedGroup 6 0x2d74275406f80524014522809f12fe3ecc0528f5104920914035824b0c861b3c5d88fdb197e13042208443013a04e4177800b1bae188c35e8f410e123dcc6a98d670ab60dbc31b8a61144e259414a8f091a0238cc71784670f6a2c6c1aa81f706d20fac3e28ef30705013e2658df4805b3d042ad8d9c805300a40168b770c862f9a016cbab09822ec2014c06b049208f43218b77144e00a45f38bab00320074016804f083e00dc5d88b8d05dd00a601480a500d61054026805b16ee08c4124823d0146190c122842717ce2d4c5bb803b04862914321806f0416260435840a387a61372050c2ef1a0100a65d885c1014601ac20a8029014208a40138a2706760d2c5148a1916ee0b2c522809f049208f4125864316a638541e68821152e205c1b784b511720c1417f8bef0e22163a2e0cbb1088511a64bf888d14ee10c403586430c4605fc50c8a29102d00a60358415144e00a430f8bb0887b14b42e042d3993e2ec20bfca0d111a21dc2ca817f0471053600b8011087a0eba014c0290299027e5d8809f0492092c31584b90acd027e05282d300d610542348c71013e289c035409f813e2ec23adc02f046d1d3e4538ad88e5f1634541472586ee216a38ac36f04520cf45b447058f7e1f0c65a8f148df72d6c6c783c48dd3015c26086e28dcf2ebc51388a5195a1cba1aecad5184104061a9835c81ff206c2f88b411b95024e080809301fd1b466b98b988d67008c00e87b88d0b22245528738841f2e6410746399a722eba2eacdf31a65161e31c8dad046914ae14c8b20823327fc317811885530bcc15444d7948a10dc58b44b7975620f425b4479898603ca21dc83f11750c8617a832085d701fc38a418380460074175415f82be060c2b844398c9e14aa19aca4114210b86177858685bb226443e8ad8856f27fc66a42a38ede1742149ce451cb5077e41e8857177d073e3748c3a839b213419a414d804e1b8a04fcbaf087610e437f802705b901ae5d8806b0546110c22086bd0526053404f8a8f00d61bd442282b7029a01ac151844308821af404f8b4b151e2d646bc82e1049609241778c6f05de01ac38882a30882110c35e8643108a2aac4bf8867148a05341258249048a08f411884a508f2128c60f80cd039a1a140e78a7315fa1b8436f8b5d175e140457984eb03be0e8c10d8e2885c31c4437a8845065e1d2416f877111362f0411a81950c062dbc4e242b7975e227c2d881f4813f027c125824509920a8c22184410d7a10dc03586f50a3e28cc26b8a450c862114555897f10ce2a6c2618571175e05341258249048a08c41778709094a1c4440f8d79039a226c0e7823514e608fc51886e11b310a8e125809f1aad07d63888768839b08e44d38c1f05c216d204fc06b0c862ddc5f3406b9762027c03580c50186187a035c1f500d62ebc15b814c813f07d45bb8bb1029a01ac5d78c770baa07d45a98a3f1756092c12482450c860abc22384bb198e1af4123809f15da2bfc321806b175e17540fa8bb1055e25fc0a68c77147e2eac124824b088e12ec66386bd048e09145a9809f195a27ac15e85e110861e6c40f8afd0e32235441a8812813f01a43cd89830aee27b45918ce106de14040018ae50e0101ae0fa8bab176213042ea897f029a02941258249047a190c359809f0da2073435e805700d507363598b7716a628fc7a882a304162b6c0e6898311250a8e6b38b771f660a8c5bb81cd130619d2151c9e712360a8a368c0bf017a187a359cbab1762130422344df8c06137a342c89f1b8d17566bc85d48ceb224c09e45d583ea2eac0a6824b0c86175433a81f50baa14041e68b770f36190c57f8c9115da285c04587628ceb2ebc1e68b770a022bfc1b789e713da072c1ff8a1710b6022c34288cb0469175632181f516ee2d4c3cd8a3f1646113c33a8baf0baa0ffc4f5811d0279175611f81f506e60f3442d8bb11756187c2ea467583ea2ddc5a9879b147e2c8c4c1814d039a19d2358c84116ee1e6c46d4685847e0bf45d8861f11d519ee5dd87248ceb2ddc50446578c3e12aa2b7c36f09fe2762282c0e50a0907d61b78bb103ea0314061861f0e8107d65d58bb10cae2ebc260863712ca0dbc2b7897f014a092c12482450c8607d4522844683eb355c22184410c4607d45d58baf09820bbc68086cf197e38cc6b38cbd1c5e2c6c7b98f0900161ed48028f511f663d042ad846706aa0da43e285550f9216cc33a8f730e1212941f581f68ceb3bcc5848f151e5233347ac8f6b17be3f6c3d4465b8be219d232bc56f029a092c122864318ee196c52286568cb70dbc3a08bb08caf210467b8b5d0991163e03884268adf092c1228bb106de153a15bcb770c8604f438b8719184624642a8414d915e190c122824b056e29140a68bb1086e2114555829310ce2c5c5ae8711103e132458382e28a4f207c38889b31c3e112c44486e101162ad4651446d96de1c12149c8450c8626fa0c6c30517dd05364578bb112fe0adc52280a51ea2092c12482450c86063421b84430882188c7b9846d029a27fc14982b7115e06345d884430882188c32182450492092c4bf80a51ea23dcc236814d101e35e42418863195a08d42c68cd285272fec1b782930d0a0bf414f852709d614044208bb1085615bc36886e718ce235c54c456f937e270c4458afc8a4f382c420842a8a0b)) (q (ReplayFast.packedGroup 6 0x8ce30f82431032224c29b409f975e024c5228bb1094e2eac19d8ef3158602741fe8089085a138426d8d610c49024e253833b17562ec40498b770ac23bcc32082c902ce0bbc260873713c2124c18d831d0112206436f85df0c822cc404f823301ba280c65286a313c6178c70242c9975e23242318231126e23cc47889811032344a049cbb1094e2eac19d8ef302ce0b244b282970a6a18dc6b38baf04f20bbc04942c9894e2ec45d58e63197e223471982c91a6a0a4c0d18c7a8ac32ec42538bab06763bcc2b084c10a6a2eba2b0cbb1094e2eac19d8ef302ce1dec29a8bae86bb1ed41ae44a786763bcc41589b287d734d4164435d87d60b2219dccbf067621dc25387bd1cc60d7443b84a71cc62ec419d887f115d0d7671c856106ba2ec2459c297092d0d761ae8dd31ace0a5c4b2435d97561c441ae48af82ce097c2a088ab144e01aa43fcbab0e220d745d548778676223443f88af04be2ec42a088771ace289c14b806b092e304423348af976210a46b3829712c921de6e984671bae0a9219dcbaf115e375c15280bb1176375c15280bb001622dc4578dd7054a02ec5d78877176215046e98bab08ce22f44468e330f7a158419d8e3902da22ca45bce251c621ed43de80bb1c4a38c44ee88b7176122ee6b382971332223471987bd13ba2c6c7128e2f0526097c6b3829700de2ec42a08c1115890a4e71c86cb052522de6e98466916706c428f8c6907462a2221dc8190f0a190421d40838fc6020a457cdd7054a02ec73184a7111a21fc4cc82971ace10a45d84899817622360058e330f6915867198e4512bd0db61b6856081272ebc14b8d671756015c20980930b9121de44682f110ed223614b8d6700a61eec5d8487f9c72002c3db87b50d9638947184877892e02ec005800d1bae266471987b50f7a2c6c0b08ac51c5d1e2628787888aeb15d46de47eb97562b545e746e980261faa20cca83023e0efa143c6e9175d019e143841900cd21d637987d090b7051c0a787d690930e3c47e483786ba2eaa09dc2fd13dd04a6094813b0886049a417c0e901ca20fc37a81f4866b2d0419a4827966228fc6f7823918e6283a411ca45088d205e2cc8a3890231e144208868841b05a438441d583aa2b7c6984095841a0f8404a47c38a822e52369c8c9130221aa331c2350da6198a3dfcbb10a82367a3dcc6f514a51ea627f8541086e13c22f7c5410bdd1b066988cd1196a1b023d1c08900f50a16142804e8ee706ac3b4ce011776346a3b1cbb102de160a39bcbb102ce23a2391c63b0c0636ca371ca2303991ade3d08ce68d632d6c64c46718e461cda337c2ef02ce01d2334c4370a8218aa321c057095d18ae0d884e4898f29ec263460d939219c22efc0d701a62b0c2c88822812f030c04b454d96ba2d442a64545862e15141a745c1894a20ac49a44e586de13922c7cbab00ae2d3a299cf09175e1f14367452787fa07c2274c86710da382a25ac95b0ee512162d185d088db2d546e442f9975e0b3417c409386a6354c14b80931acd11a62998cf885f30be43714117803a045a233cbab1bd21be42ea441d9056207c7128e6307d7277469a433b92be39143818e38865b2b0c523424b936a239a124c97b09fe09162758c3109d108c65138ab283ef260c2ef406f80522ddc037864317cd027e0148b7700de190c5f340298052092c6ab406f8052092c5d588eb17620bba016c4271c0608da014c06f197e002c01482451762110422186231aa60d4c70389651c5e38cc58d87b508ce0d540168ef3046100b61b4802d03ee130c03580291762110422186bd144e3c245308f731ace188c6a98fdb00de37a45d59005148a027c4bf80a51ea209241258b090e0a3c5436782ef04623ca41698dd718ea307c37c88750c1a305c4e98b41055624e2016c06f197e002c0148bb10882110c3118d5306a6259471987b51c0e38bc58d806b144e3c247b98fdb200a027c0528f5112fe092c19d835506d200b4118cbb10882110c50181f70986188c0378bab148a25fc12482450462092c32182ef05a6149c60f832c83ef01bc0148bb117562114522809f048a092c0fb880d101e0acc6cd8b5d1b6d07de0378cbf001600a45d884410886188c6a983530d7a359c4b28e330f6a381c7178b1b00d6289c7848a1914523dcc7ed8bab200a291404f897f014a3d44122824b0c86119c1aa836907d607dc20e802d140611a40378bab0e222b6a234ce250566366c71c8b5d0dea1ab46748a9b0d6e205c2ca899a805b3d0477986cf16121f1478a85551e5200b220ec9ff083a206c41785f10cde209c242441d94c22eac6a98de90df2375c15541f780de32fc00580291762110422186231aa60d4c4b28e330f6a381c7178b1b0c860914052897f013e119c1aa836900d6289c7848a1914523dcc7ed9005148a183c7e08fb31ea208c41258b130e0a3c5451b87c7083a00b449c89ff08d211b42808b4103ee19a437081d90116112a1f5c06b00522ec422084430d7a289c367806f1bd2188c6a98d671c0e02944bf809f17563dcc7ed90050c1e3f047d98f511bae0faa016cfb300590fae65f800b06a629844b28e330f6a38bc58d8f090df21c440ca8ac31c563bcc1aa87bd16121f1478a8f290f8e107449c878505550f4e6d4817c870722dc71c433b9c5e0dbc45b8b9e83ef2ae440b85948147) (ReplayFast.packedGroup 6 0xb4c53e8738883f00945a98d630fb1048e4da85a505662ec44da89b3176226d4159836f10821e1440d863510262ddc09181670986306c2238059103624ac03589af048621043c886df125610141b7884100b21cc446b83cb138a1ae449389130b5608d443e841f0e7a14041f1808113b126ce51388410f0a206c31a881316ee23040b380591aae05260358785103629142218cef047233b449989c50bd609e43ed83cb0c3e223c0a48da50e1523063c288c116ba366a4d7c3cb0c3e235c4d7870a8e631b7c522806b080a206c5638c1d15961cc42cd870b0c3e271435c89b2938b1a2c67647918f0a23045ae8d9a85670acc2a08bb0856726d42d281a9138a1e445d882b3136a257c089881b06de147c4748a3f089e2c140ac815b1a8e297c2f58d96938b2ec40d4895f06de147c4748cca8f230acc5d889b50f22044c38b844f12bd1e4648e892b0c6a279c5bb895e85672ec44e2879103660aca4e2c6351082206c40981bb16ee0aca4dfc79116ee27f24dec6111b49172e5ab85ca936b2ec45d782ef098201640b3854100de23d460d870908822e34182830b05fe1c944ef49b390fa1ce2292c53b0a4926be2cd8aca93331f8c3008530931719f411c47079a621c1a463c3fd00fe231a362c7670d891dee77d877a930f348c6ac41fd83fa2efa398c8931495172e5a485ca8a5f048429741239762304c0e08548823f048c08f87308ef71b5c3bd497f8d9e35ea246cbb1086e12324bdc37313dd185e090811f0c2d13be28d843709dd1b7636e863c8a5f047c33943878a5e3f6c1c349738ae22a5c1658c9c92cb0aec27d839c92bf06a415948c7857613ec1ca418580de398a06bc0d501ae06123dcc96b16451ca621b8d1c8d8b3544367459d8b3a324a2d6cac31436269c2d682388cd7022450a4397873a2c841cb808b07fe206c33546bf852638944ee465b9df61b1230bc81b0cb5178602c88c689c7036406a886d09c501d621680748b9b18a45c7454386de185a296c54313cd107e5208a70863f182c374423183862ac20f5cefd0d7d038e57a8a5e80db1bdc52f406593f21732012cbaf01ae036c071844f004a2ddc5154025975e218c3348b53175e234406b80db01c61784227895f149a22940008025098612cc25f8c611526296437b80650362059c2a08a8b00da098412d8443024e0a6401b406d8d7a26dc2ae8d790d16262c2274065944e1ca467c862913e233dc0f5820116e220ec29640258cd22ebc45287b912be13fc012403783a215ba012c0e301ae113c118816701b6178415e88d10a820004513836f13e233e41ff844718361c945f780651bee187c1e583df07b601b424e84a3124a14540138025058a107c01b831e92bf257c2a081b1086e13924afcbab175e22945268ad509372d4c24d47b996a61ee24acc3ff13dd254e5118641129f210461a425784ae3004129494d99ae1b3c5d7477b9aa21dec65a8f1085cb190417247e982c208a21b8c4c31559026e04d83710fd125265d588450e220b7a49cc855108a093249ac85505bd246e0b78048921b280c61e47c383761f0a205c42509720bbc6f64341975e0d1c20583408db3219c11c87790db123c63eb83f90a6123b611b8040829f051c0a7853086a70d4c6998ca9180604022c2c0dd0c4e1a8c2c248e98a022cc427548899112328a09fc13f1755236e6ac8c930d6e23362ce87c687c32eac02b827900e10a766b38a6105390f766eb8296827f0f841ee813e9197375c32145598a3606c42ac48c780ae17a22c7cbab04f2163a38ecbab0e3a2a120c2c631103e06123e8c809101a1f4245ec669176122ee5118df0916f146c2ac48af80de09623d4c38f0a390a3e14789c1137a08e228ec51d03521ea2446c82b136521fe36f86ae90ef0404621486b943e25e44d8481d943e25e44f348018fe21c323e3ce3918851dd65538775191d0a5e14b8d331952300c6bf47979166119a3c7cdd70df236ea1aec7b306b90fae33186830f6a0a4c1f542c1947e0b02274c0d909d11dee7958ccc8e0f3cac66747059e561f1a373cb130e091b5e5898f168da72c2438246c596123c5a1aace5906a91ade72c8d168d5b32fc7184689997e38ca005ccbf001502ee05d8e308d0702ec71946638176002a14ac2950d11190e14a86ac87030a54717435386a60e0224bc353092d0a5e14b83808c6f1294261870685bb0b7411a45e5908e198a2a8c0e30dcd01d6177807481971a0c2a840c7818e032a2d7c7990f2e16ba2efce0d1761173e65685ce8ac318ec2f244e381c625620b1cb7717d104a60b18128894f190c5d541f78c7607da249c2ed16f10fa61b783e888c731945d8432d967a2072178c2791c3905861788160863b035436242d986e22da2164c0c505ea05bc02240fb80b2215407d8690854f25cc35b4183858e060a119c6030f321e3a118c8c710d500a60148801101e0cec77986df1586387a014c09306763bcc40d8bb10c6a280c2318baf005208c417785990a82206c0b3809d09820ff41198a45085a110422186df065a083418a831d17ba277c1d1824300fe224c1538394846712646ee8aca84632eac38882d8813f23344ba8a788127129c04f8bb11756024c2a084430882138c311825f0eb9027e0498a4517620cec7798b77013e10b432086d30466232411f823108c608d447688f10dad))))) (q (q (q (ReplayFast.packedGroup 6 0x2d6c1f8449f944e275424f823485a32a8c55082d113411a460c98cc3084d19c66eb835285a317f416846639076214c5df463f837631ea31dca2d0c7e16ac17846318c7620722fccbb10a8215465d8853982ce12321f8c8a9143e228a1f7c3ef07e22ef21cfc4fb073d14de60d85f88a4b375c14b450b9f6a142a28ccf07175e1f1433b86d286f30de47e3451196be212a285cb5f1f8d141e7ad8f6c8a073d643f3400b80161ed2274c7b30f69129e802885088e740143d2444ba00a1e721abc08b06ad10be522872881ab1d3c11a406381aa13a2030c05d00c2018a212c4a10d5d102e25e8524880718bc484424992ee0922170c0db0aa1032621282e0818f032406342658a72099217dc2fb1235069e36d87748137069c04d439b88162ec2094c1b502510a5619e829486db05a441141f78f2a07da176c2ed06d905860068160863b192418e439782d222e21c0c6c50e3d0cf61a9838080f301e4114432d8c621f62190c5550f950ace6ad8bae82bf2ec42a08bb1003602940af816704f2223a0f4c2bd0b9d057e00d8a230566050e3208de28283164c0a140678a32019a05ac3fd0735006e2838bb1086e14dc00d40859582355200dcbb10a0e35e42168c31056611042218a450c82210400d8623010a141c5d884410886188c21686df1032059c61882b3148a027409c87e900ee0df40e182d905d601fc408860b0d2e230c280844b11d102165d78a27016a32dc5d38ae90d22102430588ad02820dbc19685010362057c28584410886188c420842d0dbe1e146188a4506de0ff40f485011682021421781b105d613ac30f83cb16ba00f46a5832303ae0c82196c6df0c7a07a200dc8410c822ec42838d79085a1e141598a45067a2ebc5138c0712be0e5c6a984971762141c618842d067a375c1a98683148a100c7b98f070cc63d047ed86cb200a38e419687b71de60a4c3de847300362eec63a87c51bd6155408086c11a461e42239c27910822ec40b38507186210b41598641067a2ebc51388b500d62914201836f1af21104221886708e606c44748b5d0ae2338437b86f509860b14028873088e7219c513806b10ca1a2c39883cb047e235c2884397996e237421585050d2221c420486a1072e1442190c4a514e507a636f881910ca2bf40f482bd1b2e0c844ce8730816b110405a444b875627621cbcacd0f9e1b7c53a81e9158234fc6a5433d9762257c6a984970cc6141c5d88c311bae0d4c34187b502ce10b409c8a4508060bbc260870908963bcc530833d1ace0e0458d87bd1ee61b3c7a08fdb108219046bc87850d960acc8028e391c82373c36985550d8235442688f0908e6289c438842b0a0a204c6cd873910fa140a19ec507176230c40b3842d0272291420186410dbe20643c28279094e1b7419e85011a7a204219ecbb104f2043c03784c106de1e14283842d0882110c6188a4502ce1b74433850112e61ce45ae82bd11d2070c19e89df0592166c22d839707c2109a253cc750b26129c3c08670816b342c19e80b48dbb29d44378aa70245100e31a86df10322d040be89ff0be237846cb415f88061b7469388e916ba057a36ec8670dba100a2afc60b0fa1141e29b85071aad0e465d7872118fe0e4229bcb77103214dc38c855e8b0f289c2c345078a822ec224fc23f0b5602b4114440185321d5a132c49f0a0e100413248718e322e0a3abc3f512c91176499875688b3182c6e8432d95861b7c5d78785108220445138c0711920cb4159840908b2251c4a2840310e61dd459c845c902721046bc82b30b0d0cb65b7832c8fbf187c22341f58dd607d2218cb410862219c43847d9846a224c5c147758dda1dd2157c2af1529112e22583150636022c27f8a168f9f2ce459e8bbe8d4b263c5dd86a48e3f3c1c5d787670e3d1f363518adc8f2335447208dcf09a1075677e8f1103a91cf672787f11c99198601180210cc1006e07280e71299006600c801b0cc11c7e6a886770ef51b067d98f510ab63572352cc63032d185e1f189d88bf3231c2ef455f9af21cf2196ca0106591446677893310821e1440887db0f62180c4d540b58c3e110c05a807d16c9044e0898860883f078c358415982b23902202c51109e10b463528692856703e43348bb084171b047a2415b8abe08d20accdd7070105262168be4824724cc4c54113900e1c2207fcb4111062bf207ccbb10a82048c7048baf144e048c5d88e09175e01a431a89ff0c2e17c440d80f9022603fc4ff8635085a304c64382f305ea25ec65d40ff968203fc0ac886316820bf448e8919029225b42fc87b104721c7c445887e82b327bc4b6829f10da05641d88d96829324740898cad1ac621b40ac8d4281f32ebc31a89ff0c2e17c440d80f90c6a27fc48e89ef12d225b420285ab046903e60b389b300d609c40dd825910c6101412f8cf501f208d414f82d113de1f3c3e68d8682472ec42a089b50b4a26d45138123083e0acc4208bb102ce26d431a8059118205246ab4123883e048c08982b310822d4c5bb8785147e06440ad844f04151cf62278b311995107e1598123176226d45688acd125624c448e841e8e6308a456486e901020eac2b7441f90821e140b384c3183618d4407806b13d627c450389f90fbe2bdc0a2841f15ee051430587df0986208c3c288930392130c223842d1b361ba45ae83cb0fb2) (q (ReplayFast.packedGroup 6 0x27fc51f8b2f02fa2eac5f089a717620b7c0b48749127e18dc60b4651925e24844f745619762194216fca3f02fa18a44ff8be117620bbc5d58c4115d6085460b85611a0a1cc4419825510aa0b7c491872714491d0e7b989268ca30bbc312cbb102ce04e440e88ea88032ec42598401024918364298b5919ed15562aa84c792aa249a192cae714fd07f60e281fc83bf18a45d882ef10562eac07380e90b261dbc151869d0b46241c30685c1064a281c4fc82bd0c4a2bf455d8aa303be19441df84c7139e27443a189228ce7164c3394793976200943c9400b8d5a002a3e3c6710d11108e1ee8688821b043421146738d3a19ca2cec9870b3a1f1c35b49658c4e371a4a6cb5d16a613222a9ca210aa522d60728d6a8cc3070c061824c8c6718cc45a40198cc200644a68277005919de7838baf12361f2433b899092c3022c08d4383870634524a3c4970a4a1a0c6eb833c928b0d9c38f49338f162cc46e68b9691871b7c4158a751186219c2c9860c8f231fe446a45bd8b7a2eaa249c69b0f21082e0f5820a886710cc1bd8492823718a408d41d59e0e07523d4c7630a6e1ea2496c6c71a8222c435d8545070e3f444c285431f651f2e4158d048d2b156c3e541598a4a0562297c52f0d291ede4d38dc504710c0e41583030f6d249e5ef8385104a129c49385449257261c357456d978215b22f2c5e7116a1792493ccaf1162112a395c36f09dd089e4dc8bc6844b089c112872a88bb039422e42a38b260a8a2edc0e901ee176a239cfd308e5158e7e9856291633f4c45846d79dfa1b5a253cfdb094d1aee7ed86ba8a07370428147058e0a140a2aac5550a051f266e087c892371c143e447cb8e0a1f2a19ec33d16351e566918b1a8e9f34c47a346918d222eaa1e2c785078914f634e874e818f14f406341818972060229bc5371761100e3ca840292270da428c49099a6a0d7428c48f9879e0e62063c27f018d23de0b68ab10d7a1ba2474cb99143e32b44f3409786ee025a46dc167176115b62b6823487df18a4184432d995a0cb21c9c3ef07251f8617e82e486071e2c3f08302919b354c6b3835a918f2f1c4dd822e918316a40e648b9995a114a151c5a3054522d62c688f689bf21043138a2b144e0c2426f8966915b164c21c472b938e287439548a396b6214222bc10908ad21de2fe887685772eac1ed83df03260aea449c4491bd121fe7a8855b12a91bbe26184c11b7115b6377856c88df1a7456e434d88de08d2151c69d069a0a8a3abc4070ead1176077878b08b921de2f5869b125908862f5822090e709ec6fa454d8c021f8c5d243c596b61bd441f83c489eb2b544548cc50dd629142a68a5285733d442ad82b888bb1bd4426845c880b13d420246c78d8e2cfa2ddc55b0b750a7e14f8d2890e301ac608486f95a630aa3f8c7f112f921a63cd836490a32a9c66e484b959e16fa411ca2311fd060626184c1030120765228c168f9f29a43e748199c02346a3f4c44108861fa2237c47508de17723b9ce251bae38e43218773042d106e20d8a5e8fd32ac43f448138db6116a3f4c6bd08e11f9e5508aa30cc610aa3ecc833103e2a2a398c627103e3412224c6bd136d087e313821e87e71a745da421f90821b92059c25b0e61011e2248046810f021c10f83f301650d6e7128dd706a638b414a835b0fb1118e5fc846302ce2ec23eccc9314d2389446d8c930f9f257435247b79a0a08e23dac36f005919be2a0866e8f6715044db466f885a19ba3d2cbb105de304a3cec8a7162d06465d5884d0dea117c2d181908eaf1d5c11a47918bfe14323bac1b303522c723abc8a709351d3e2ed864e8e6309842cf468f9bd21a3c5d5472990663412167cd531ace0b3a390c99f138e2f1214ecd5305391b7624f8bae8d8b2eac4ed88bc8d5f373c46683548d4f156c55b468f9bae1be443b41d583aa3d12325cbab15aa1bd422f45518dea154231fcbab15aa1a9a2a8c6110ae114de0b68a2e86eb0dd41bb8ab0859f2984167452b947e2b544268b5319ed14a635e851486f33f6c5d88fb50a3a0de47e085290c1e2582294c60f0a2107b65c381ec84431a6c11044fb8b6218a451384fa88372edc20d44fb9b16376224fcbab0dea2b542d8884d08bd106e2bb823487e3125c23342bb924a12ba132c96307e106be513862919d9057e0af8bb10a8209940b082ef11d6187c05e81ae84cb057c5d881670a8206c45c988550aa218fc3578b530f1626a44348265166a106c5d882f305fa1abc0af81670a8206c45c988550c7e1e2c43489a904f2154415d84c31836305220dcc13147e1ee420d84410886305220dcb6b02be2ec40b38b9310aa2ebc20d8a2704f22bac5438b7b0576279416842bb947e2ebc5a98a2702be135467085a504be10243ae86451a4909960af8bb102ce15040d88b9310aa18fc357878b10d226a4136827b04f2127c1b78bb10a8214dc27d82bb04ca12cc295449f8d8a2ec40128b53175e15042a885291762307417982f50a82059c26188f91836187c31182430586192c24f4529947e0bf45a98baf144e135467085a508121a3c692860b0c8a27542948b7e8d8b1b1422084430c46097c3ae46c5947e0ff41b78aeb0c4a0af433546af82be2ec40b3854103621abc220844318291b065d8849d132d1abe5d8836f0e811a5e5118c348bb7288c4b185da87e3) (ReplayFast.packedGroup 6 0x27e41ff83950fce0af42b98afd15f22bfc57640a98d8202a426184bf098218346778cf719c20094327896510aa20ec2bb8add1a0609542d58261046a0a642b9856f11aa2582054cbb101fe017c0428443148a289c0b38539129a18a416981a703ce1b9434d885515ba24c449480a91041079e4288629144e0fcc5d8886719c208e42b98ad1159a247c498846915ba0ffc64686551c2e29dc4b38725152a21f45f141a7976203fc0b382d3010a13741b7853909fe29140518deb129a21443148a2707e600940f3821f0dca1a6c2bb8e6310aa2b7412a80590b5620cc7b9853500e208d477983630daa24cc0d341e79762009407f816705a6017c04284dd06de14e427f8a45014637ac3148a2707e60064433857316f63dcc29a8ef3034e398c5bb84df130619d20d3c0ff176214e47e0860f1f66017c2ad8f511e82354c6b38a61128e125c29288990f7a375c71282950f820e9c2d988251e0e0dbc69a835b0e3e26444aa8d1f17be3d544968ab70d860de43b940858c52289c1f98bb102ce14e44a6836f088e23f426184c1147e1834677802510a233dc670864f107615dc56e85ab046a1bcc2b9882111aa2464234405f86de3d4407f8085175e382446d8d031762130443982ef0d821c2425183e71aa6125c5308d670a4a1a0c6eb833d1132398c69a83690a661b3c78485b50ace29144ff862917c2017c218835b0ece1f2471285610a02340468d8a4f091a3f043078fb3099e38e446581ab1a421c1c4aa8f73124d017e1b78f5101fe02145d78e0911b6340c5d884c110e60bbc360870909460f9c6a9849714c2359c29286831bae0cf444c8e631a6a0da429986cf1e1218a43e5835b0ece1f242b38d051ee633c471c8e25119620cc12a89ff0b6a291410a80e90236022c34e848d1f82183c7d981a71a022ebc26e84db00f6077402f821b046e2e34163833f01f5069e493899512aa2ef438383411a420b1c1ac408593fe18a45f080ff1762289c1f982a70a72059c14f8d03148a110c15c81a70c52289c1f989ff17c22ec41be896f079636c40f384c30c1a33843d88cef1696246411c8add010a08520f3c9ff0c522f844338bb10e120b4c6338c17042a1b5459b8b3b047232b467781e70231069e4ca83030d8225340d38ce105a62b445668c17166e2cec39041a787e62ec426184bf0c1a33846778b5d169608e427581a7042a13e45608abb163d0c0e5f08bb105fa2c0c2328303166e2cec4c68c05178a2d740f38ce086072f84433817d182e2bf411c8ac1157626244288bc516b234fa0f3cad103cd0ae65d88b5312d6293c6708b03158e235a14fc629144e0fcc07f829f09fe2ea2153c8631af20a9a156c71f0aa90a9e24182ac853f27fc3148be11762059c4b58a4f16062baa14ec36f09fe2ec45d782ef098234043da8e21068a0b1c15a8081171a01545f6417f95c204a43da40ff976203fc7a0817f086e0a7c5d8817f086e3f0424f8baf0d9e37a414e8d5314c2359c29284970d062eac37c87951e1203fc2ad8f411132183c7d98f5102c6398c7b98d3506d214cc1d385b3104a375c1b3838110fe2f7c65788b10ac60c5c1c38fd1130a2adc7aa8d1f13223484779888d042d0a7e5d8895f1c722eac37c8d5314c2359c2928de9053a0dbc1c18fc1093e125c34187951e12156c44c860f1f663d447b98dd714260d541b48533074e249c4aa838108f6338a0bfc49f175e1b3c6f4829d1aa629846b38525092e1a0c5d586f90f2a3c2407f855b06de13fc7a088990c1e3ecc7a884ab09ce139471c81631f82398c69a83690a660e9c6eb83670d6a0e04690887f1a3e0d7c7aa82b9104a32bc4588563062e0e1c7e889851ee62ada051c84d0c52289c56a852b014633da07fc36f02fe120c2ba8e391bd20a746a98a611ace14945d586f91a2a125c34186bf1bae284c1aa849f11320da42998bb102c6153c7e089ff0c522f8439888670e2221bc5d786cf1e123d441818a45053e2b3c07f82ab0ece0a9c2b6888315fa2cdc59d89c70dfa3bcc4c887070e0a29145d889ff0c52183c7d98f5111062bf459b8b3b138e2f144c98f6312aa3dcc4934303975605fc0b188fc854f1c4440f858d0e5e144c3b689a70d420f4a07fc9ff0c5203fc2f2429f8e6235e44ff862917c22eac37a871d053e0a9a16fc63717210a9e5228bab0e221bd45d8871d129210bc44d856c82ff2eac24f8baf0d9e3c2437c8d5314c2359c29284970d0615d435f8e391bd222643078fb31ea22ec47318d3506d214cc0bf854f1f82375c1b386b50ece3484383870510fe1d0a0bfcd5314c2359c29284970d0615d435f8e631a6a127c44c83690a6618a45d586f5109a27fc5d88baf05de1b3c7848be11bd2183c7d98f51147e2cbc15382df176e05f421b817f06063f04779835b0ee613444c886c30e0e1c143a78f550a0e0d7c4128f730d4d15d65d8895f13fe37a414e8bab109a1bd46a9849714c2359c29288990d0618a43078fb31ea22ec451f8b2f12d60f341538b031cc6127c37c8be1176e05f45d78f090f2a0c0c3678d351bae0d6c71283690aea1b9c3b38d210e0e1c1416f84371f8205fc7b985b3104a1a9a0bfca3f165e05f44ff862917c22eac2cc8ac3140a278c2e2890102fe353c39389508d4f3d4469d874f1eaa141c5ef8caf1162158c18b83871fa21a9c4c242df8c52))) (q (q (ReplayFast.packedGroup 6 0x7c02f8bb1000e110c00c868b0795006601a8bb1000e110402f84430892207c31a80e10032006a00fcbaf193a0bbc20984c1059a0b1c68087b5003e04a4224804b008a13241d2856f031a02044fd870880972ebc02b841317620bbc5d4816304f2059c2e4404597622ebc177816302ce09e4471401b8992145c1b7899509fe2ec40b3868b1a9a1b045f9826104b62f6c0288b8b053210341fa856f073a022c180810d1b4900665d88441088611240b386c10c6a09e4421816309ba207c6bc8a45129a0dbc27f868b0d7a353430f804504c2096c11f80511716049c22780710aba12fc59482990ade2cac04589bd100d001e01a80e100be00dc07084ff175228fc1b7878909e212ac2728035129a017c5d8808d1af2210c4308167150e111c2608025000e034437b80e109fe2ea45d8803500be02340b3844709820094783836f10c2128c6a98dd706a612ac71c801b1c4a24440b18deb02022ddc13c8d79092e1a0c35f889909ca3f042ad8f410c1e3ecc7a88f73009637e46048c430d5e338c4898767070219dc43f85b317be209465788b10ac60c5c1c38fd1130a2adc7aa86750a6a15dc77980191a19012e5d8836f09fe061c2b7808b01ae0ffc38082c915c1001e41085710596217c28b8007047e28cc11a400795422a8c5d884a316ee02cc003836b11aa01ac41885d6806f2ec417a82f3183a13fc5d480eb0f36059c22388431af228fc25584e5129a0dbc34583cb025203fc07186f7176204a427f8ba904f2059c0b1836f0f1200dc0c382590ade01ac045841501ae0ffc380804b0216063c0cc812481c715c4093800314be038c0a7883511aa035a093ce210e02022c06b40ff87f609842a540eb89fe0dbc27885170f122ec44a181670252340c5458261183612cc0928299081a0fd40858df70f6900de5d886f70dea049c0c3803681af2ddc31a830901ae113a068c6f701c213fc5d48bb1006a017c046816710c2128c13c81630252049c0c3856f03a20964513806a811b13fc1b784f10a2e1e245d889b702ce03146818a8b04c202cc24c84b3011a0492059c36f09fe2ec424e864d011b0a6420683f5021637dc0bf403581c225341b784ff00be2ec45d586f5011a058c388895f099213bc5d48517148a11040688baf08262ec41778ba9148a2654037868b15622fcc0298035089a0c1c1878301068e02cc1378bd081a32eac41f86f515aa294c6db88a50b5d02365d586f5129a0dbc27f8bb10cd21a2c05480ff175e0bbc20980d10882110c30f8ab10d7a014c5458515011a00d4226826104fe0c1c18083491bc903465d7841317620bbc345866906de13fc278878905da145c5588a8b1882098412d80b315261134165805900a630cc22f822901a2215407583ec81ff02a43458bb117561bd44a68a53034e2eac37a8a53114a15c40f680ff0c5e260c2c987eb0b4e05a432587d9109e20e446a83090cda2dac2a841a797e605bc062851510aa192c49486dc81c3017c5d881e7175e0bbc0708c9d013a0b3415f844881c3079c4ff805f17622eac37a84ff06de25340708635079a207c41f871112be13bc5d482a7148a069c2618b910bda33ec5e241a783ce0a7c02f40e1929a0dbc37a8baf08262ec4177868b0cd202a414f84c3096212f441082cb01c2110422184870c3e1af45458053011a098422682990b3e143c1eb40e1976219a437a894d053e130c41082cb175e12f4258836f01521a2c20982ef05da1e245588a8b0bb2098412d80b31852069c070844c853f2ec434582ad08820a7a156c68b175e0bb414f42a78b261d543b0429f97622ac45d782ef088e1c2414ac4430c3e1af4029870b06162e3210fc17d10a208e20f3c2a7093e218c4ff805f176226dc0b38645018a030c6818a8b0fb2187c1308539088e130c25984bf09fe0dbc6ab829909e202a44b585f707de10345b88b6b0cfe2c442b98c61133a0b2c131845507a903fe5c386f516a6106a054ca45147e23f2051cb4110561b7c423812280bf017c07f8bb102ce0a5407f8bb10a723f0402f894d0ab63d046a9849714c2359c29288990c52183c7d98f51144e02145228443128e02a44af84c91c720564051885107e63f045d88d53092e359c29288990c1e3ecc26184c119de266c4b28dcf1cc60da428c8c931ee60ab2051c0a305de0f2c7b980810ade0eac374806b1cc634d41b48519074e249c4aa871f03ce2332051c0ff1762059c360805f0152132428b836f0a7213fc0428a45014637ac4a68851144e18a43848dd709463dcc14f80ef043e1b9434d8d0310a620ec56e829900b215bc1fc808b0ae2235408d429f932a0fcc7e08bb102ce25345308d6719c20a7c4988add0d46069c681825b04da22ba14fcd531762257c71c8159128e156c7a084970a4a22643078fb31ea20a7c00d8e2511960d541b48519074e249c4aa871f19c62064155429f932a2ec40b3855b1e82354c24b85251132183c7d98f511cc6340c69a864d06d214641fa83a71902249c352894512a90a565d782ef098221cc36088eb0e12128c0c683db07be0a645ed8925115e340a0c6cbb1175e1304177836f0ade020430f8055171a0bfc0c641e78d96324a0d3cbb1094632ac32640a981fe2ec429c805f129a02145228851088618a451383f302ce0dbc0548a2709fe18a45d882fd079611a41218081140e) (ReplayFast.packedGroup 6 0x2ec4216804b06ea34da032c6df037620ac5fc8bb105de2be45878b7116d601945fc8bb105de06ec57c8b0d161e2dac0a5893d000e2d4436f882b024603ac0688bf917620bbc49e8445161e001c5a886df037620ac0ef8b7717f22ec41778097053e08c20efc54d0dea2e8c5e9810b0d0103ae26c86291446124c12e8007144618a426c86df10562ec407481df01d6059c09c425d90ce090458b86eb198a1dac45383970e5e311a032cbab0cde059c260862902721c245bd8aa300ca19f43c888de80cb2e5c461806504a109062fd8006829711140038b510dbe20ac5d884a510ca116c5508aa30b1a164c433867d0ff2055c0a583e5080615e2118c48f08e2031430f4123961e2be40038b5117f22ec4177842d09422abc1738a6f064a0604674812283772fe45228b0b1aad061e00380ed116900de0038a3b1446118c01b41718dae35440f5820b01331a542dd8098812725545ef8caf1162112c0498473104a16cc367850282bf14ec25e8dd482932ec4223870905ea187a094cb750aa502662d98bdf104a32bc2538098819f350406740f3943e258c2fa40cf9162261435d8fd1070e024a04cc8b10896024e18b8bf9069d01fe43685ce80ef0974679404b80962ec2014c02900ee2ddc0af843b175501de731802901263dcc0af8bb1048215040b8807f17621f0c03b407f81320dbc5d8854105de0ff4250842d0866123c1188ab10a8602f403f82c307560e7a04cc0cf01320a7c63e40cf8c1e2cc47d98de91bae0a945d586f90baa1a241498d350d9638e42ad8f5117621b7c2a082ef0d9e359c2be80cf109a127c22e814902523d04784853319263bcc1d3877b132216cc43f8d1f17be061c288850b11621aec2a283871fa226147e084b9086e03cc6ef893f14b905c60b8815f12ae2eaa0b8c26f00ef00a459881bb17621b7c2a0824107fa0dbc03b829f17260a441358275084a0af4343817104be110c23e847e82e32ec40148b31147e0ff4148886515462a8436f8425057a127425184a503761504177815f17561efc6208405001231245de8171064e09f4021841708b50a7e0b7816d055e2ac2148c029147e2ec42a082ef02be2eac384848f0986187c004803d0f7605c4195832284df1f0c5d842518b261702120cbaf02be127a0f3c2d904a107465d78a27175616c431c8a6b113e27540f3417182e222044728b310dbe07444448171052218f441389a711de34bc24241ed93463d420f3cbaf081218fc69241c186f60ac415440cf966a1e2c2f386df019e2eac42681c10dbe2eac4268b35147e1bd449f83b1184907065d882ef07361bbc64b40cf97620bbc5d58bb70e26248c3c6888303820e6c25c80ce83832d4c21283970321033e0b48713019d02de2a08c7d18d22ac2014cbb1005210dc2a0836f0a361482014cbb112be02dc0af8bab12ae07047d9855b1ea21b2c4088e39176209bc367884500523dcc38886df127e034424f82391e121f140f68bb105de014c04c81e70c3e130c12041ed9ace108c14982a7148a0edc7a083a703da21fc6a881491b9e134414f8ef2854f2ec42a08d56853f2b0c342426f82be127c5d741bf837e187c0dd85410bde005c47d41c397561c443c2883f01a2070a029c0530f75090617687be83cf057c5d586f5176217843dd826e83830dbc5d88541085a152412081c083872eac37a81e683332eac11c89a7083102de05b8bb08133070c04c418f9aca0ada0a7c37d0c2502de15380b70882110c0dd86230a8201dc558825f049d02de14f8ef306760ab4367815f054e10dc216849f1e121f14365860f1f823ecc7318f73175638e40a782ad054e110422180b6829f359c4ab842303323d4414989910ab634d4268818e816f053c05b42ad82be127c5d742a78a82355a0e0c5411abe07045f240b7816e1c5214fc15f111a2eaa14dc5a308bd09fe6bf859c82ff150412f8741036205fa137c0b90a82355c04481b11b4d0946558824e844f289c62a41f789fe06c461741ed97623f04307892683cf24ec37d41999cc606620eac6010a9a2fdc68441d183ee29b20e7c5971add072e4268696836b20ac6e641a7909a0a6a0ccc1491925063e48d8707098d061e7a8855b1a3105fe1ba824e829f05bc0b6871482931e5c6f48bab1bae1be46bf8d1482532b0c5db8a0513c5049e11388c6824b2754636411f8dd62a9c3b58b62821b001c6068c0a8217001c5d883970e261d5a07fc855066103ae003849308b6164c6a740e3975e001c5d88025021210fc22b40b381661b62070c00701f2378a06bc69d000e178c302852e81a32a9c0e740b38b26243a028c59317620bd402888d708421e042e0408d9e0e075469085bb0d2a249a042c11f08dd017e5d88148809710b45f240459562094201bc62917620bbc59789ff12d62f8452b862519e2341201ac8831621006e4ff863280132d34004400797621504003801b175e1e940d88bb1000e10b42558bab0dea006c5d782ef094208b41f4894d15ce0dc4004857d109a12dc62784070b86120454d8b0f162a11d40e588d50ebd006e5d88007085a127c00d80351762001c24f822d12d62ec42168c871b6100d660980370109007e00d836f176210b442c851709e6128427e816701fe340c2008494803706dc0da85de800f06c4003401999261da42ce40079762017c07084ff006a)) (q (ReplayFast.packedGroup 6 0x48e0b1827900e1047e08f8a3f000e18245d882ef0982189c420879b02ce0f3445d84ff0a8206c440f82e300de048c388822b00e1048e10687191bba1c5c38888ab04b20f8413d88950d82128c270826d12a60a640c68007143e228c4548b9916b62ec426086350c121ac447883e302ae276411c8ce106ae247c16e411f8052022427f825f00f606c2085c95b025a08a207cc0b903cd038614b8bab1bd21be413f40d7811e0a22033c0151082019a03cc95b00f1034639e8588816738946e787cf0d5d028e71288b301761e5c4ee8de91756375c37c8d7f125501ce42a883f04ad019e12f800d096a01f4305858480cb001c5ad88a90c6a25e43cc860706ae185c4354063800e2d6c6bb83650c4e056c51181bb1182219c436879d1781013e0038e09175e28b4454862712c618b44a98bc30d620f3c2d5804e80bf001c4bb8b5117fa181c04589b107c60e62028c007145a061a027c86d1145011e6bc832c803718a4027801b008e2ebc0038bb113b610dc315404f9762150200fc2550c12306200dc04f17622eac0b38047175e001c50f801b085a03c400f89ff0276017a00fc01f1755006e5d5882b00a217c44ff812b008e2ebc5a0801b000e2ec45ad8ba304ca21b429c821e80a3013c5d58047175e001c5d8806300ca018c36f8047175e001c0288b3102121e4c0da406596b61f8c300878700ca0094084834c80cb13fc0d88bb102ce011c5d780071aae0dbc26483ad0882110c4ec844903a63144372406397562ec429c804f02ce011c5d78007143e2d6c5d18063004a042407182350986091c0324063976214e40038ba309fe06c45d88167008e2ebc50f8d5706de13241d68a450882110c4ec88a30892074c1f982550472018c31d812680cb1bcc2238a5f088211241f9405189fe34f2027cbb10a8206c400380a517622eac0b38047175e287c4df853901f20bc412c81d3009e099403284c8809f2eac0238baf000e287c5d8853901f20bc40b388a9174603846bc804f05660cb46568a4512ea218c442889711462564392823900a2187a032c3ad0add013e0238baf000e2e8c6bc8cad1056287c4548bb101f20cb420488c512ea290444b8447114608e40b48140808f18a4033804f17621504003806501461bd45ad87e30c021f545fb878b008e355a032c06700e60192023cbb1008e15042208443024614a2051c0471762150404b84ab010b15043f44073976220ac027854105de001c53f876f02d21c3c128858318ba2d6c5d1810b029501960278bb10a82001c433806516b6034411c88a109ae355a032c867009e2ec42a0806505de001c5a88a3f166227f443287a7127a047c120406780ce001c511882b009e2ec42a082ef01ce03a453f833101ae164c0b48713107a215c3a5875110da10e42c188d51929019e003804f1446124c4ab8bb10a820bbc43386f516b62e8c06888c110da090461f87a8809f18a40278bb1175619bc260854102ce16d436f8b41188a222c19a85f110560bbc00d89ff0256189407680a2809f2ec45d584c1008e15040b382ef009e09e44db8661018a187c47a404f97622eac260854102ce19bc2da86df10560bbc0038a23009e099c2f5882304421a6c46f818710aa36941ff8a0713f201640398071095e067c1c5836d16da0af439c81f91542198a027c00714462ec45d584c10a82059c2da86df10560bbc4758709148a013c3d78865010a219a027cbab1762150426081670cde16d436f882b0ce62e5c027895f1761013e0238bb105de2eac0b3854109821c244758a4510ce21943d687ab09460afc27f81b1000e2d6c30487d518321bdc70a8255112201540e9838f13b2013c0c9404797621504059800701ca03b407783c5000e029405980ef04ce0394076863517620bbc5d584c11c120afc475853902ce110407c87090d82043c2c783e10dee070c5d884a302ce13fc608825b03a6025c03389df008e077a0e1cb5b1331043e0038a231a5902666a88d1f013102ce5d8854100ca02cc388881b0c6a35b2059c1d50dbe2eac0e18bb1086e29145d580571036001c5ad8167027209e408784af17a602ca0efc31306320e4c11b41d59762001c4df81d512be255a0eacbab0c6a03820e1cbb105de1cda0ddc007108a208a0adc0070c4e26920acc0ef01da001c3278d7c824f32b416e40e1800e288c5d880e102ce1232041c0e9115901965d88bf905de056c5d588eb0882059c2608709027218a415f80650dbe20ac00381c3144602146a98dd702b637ac5d5882b00ca2ec41778bf9057e059c260870911d611040e18a611ace251c0038a230a723f043378fb3027206c4314860f03760d4c3678497010601944af8bb0810738e436580e102b2398c6e783eb19261b9c0ea882311be088404188770432281c7798f411382049c7b98dbf02e107560038ba316b618245118bf91762059c314886710ca1ce43d587af0f5a0a843c38c1904720954450887d03c608d435889d704c5070e5d88bab02ce06c45fc82ef0b1e015c35e84491a9a1bdc40781d31596166c5c589df071e2b2404b8bf516ba157a0adc065000e2ec44af895682972ec4177893d1056001c091848f0e12130c0c0814b1762130422184410d7a130c4af80070dea070c0ea414b848229fc38787130dea2e8c0ad4123976213fc0d8816f02da0e3c3458bf281d7) (ReplayFast.packedGroup 6 0x110c60a809d175e061c6bc8ca10497090c6564247836215040b38b9314ca05dc05f80bd0fbd08de05e8186846313040b38541057e159c2208c1483fb027453241d188a6001a0e5cbaf08260a1a0ccca1b0331067e0b48711049d063e51185a30c121a62090c629039503fe09086f50e99036e53f8833033e03fc12a40d990463512068c6b71926034432140d5801a00546da40d385de058430f88ea80bf2ec402f81b1143e13fc044866906de276c0548b5b175621446e981670c121ac40e4817507c6272c4e688f880bf06c450f818705de2d6c06a80d901a6036c3178607031e27bc4d883ff13f2281c0e883e309fe19a41b7829f0882110c30f839d13b6019402f8bab09921304224805507860f243f3834305fe044a06ac62916b6061c0d88a1f056e27bc1ff8a0709fe19a41b789db01522eac0f48189073a0af444281f701aa091c3798c4b0ae224c4568869f008e11220fbc23f02122fca0f4c3e30d61061e5d78bb10a8200e40c380070dba287c45481b10c522d6c0fb8a450882110c30f8449047e35e45cc81d713ce0adc4f78b7707fe132427f836f075a01940f4839c83ef001c5ad85410dba059c3148baf1152287c07881c303ee234c468853918961bcc656860703a226c20fbcbaf0a821b740b381c3000e03c431488a9143e0adc4f783ff09fe355c334836f00be038a0ebca1f179232b45eb87f70c0e022c4d883e30add074630380f11aae0f8c5ff847506ae15ba0e1c4c3088d061e5d880391ba6127c5d74039976219a40a2825f036200e45d78a271762150401281c302ce05445a981c9030e075c2d5847503a1061e5d88541028a06c40e18167175e289c0e48039147e2d4c0c3802510ce33842b984c313aa07dc2d5891d046a174c53280bf0c3e111a0fbcbaf144e1a343018235047e1f7a0e8c67910b6259a0e4c85510822e4a0e1c18700722ec40128145036215045d581c9038607420ebca2715d2186c322824e83a32ebc5d58ad50b6228fc513863f0b1627540e8861b05fa219c11c889f09aa012c1c88af303ae2bf20e4cbaf02d220da0c3cbaf030e127a0e1c855108a2e4a0c3c14503622ec42a08175175e289c1f941758c8a1904532415184be21c45f5414580722ebc5d88541000e1b743148025147e22a40848b5102ce14e40a28bb10dba2ebc01c80250c52289c221861f07960fcc0364145888e130c4108a9d028a2ebc3148a2707e5051643386f3069901b62a08167000e14e42168b51115228fc3148a2700da27e4503815100da0ffc03484e109b6001c5a88109115225dc3148a2709860b4c0ba81870bfe239c48e83e313ce15bc1ce8af9161e0d5c15e814482eb2b345688ad500da0ffc27084db000e2d4408488a912ee28fc3148a2710ce297c3ff817510aa04140e186f300be0b744e141758986281c4fc873f058a009c28a847516ee237416041518fce2a720a2c389046901b60d8800716a222a44bb8a3f0c52289c23484c5020a093401381450986247456a805100da0b120a2c00716a222a44bb8a3f1042135454e817510ce046c0a888e680d306c40038b51115225dc51f8629144e01a443c89ff1962092c5b88b6b020a09544198d050cfe04d41b0410590aa0bc4282891d0fd9023643181b102ce150460a8623187208fc3dd80591af2161a035c26512a6312c2ed8cde80731b745d780390b62049c27f81b11762059c2a0884d0e4619a44ed836f15aa001c47e8bf305c22af42208443047e08d43708c151782138a01ccbb10cd201ac01c8e631bd606c45d881670a820dbc47e8549015211042218fb3182a18a400381271c4a359c45980bb07ba277469a8f0714c2354c1ad8767175e289c1f9860f1f8224247b98609114602c47a0871f0ee60232058cb5b12c6099444e406b89fe2ec42a08d3c809f150427f8d3c807313fc5d88541009e0dbc69e8bb10a82049c27f81b117e608fc47e8a4509d62d740fb854916ea20245b7880d175e289c035864102ce0b442b886f30162001c55e808904be1b840ee8105007229145d785710de62ec42a08145046a07244528a73100e12940a4403980720ff2082c089047e190451383fd0072180c11a8863110a19aa01cc9cb0fb6161401c821c8163289c45486d10c1220a454e86b10fb62b340f781fc809f0dbc5d8816704620bf42a08baf0d82289c0358641024e13fc0d884eb17e6013c044825f111e0ff4134882d007a077413d805901ba02c4082404f82ce150417e8baf0afe234446984ff000e013c11b8065044108de2a084ff1a7908c65d784ff03622ec42a0893706de07dc27588fd0a922fcc5ae8a45047e08c45d78a270c8227ac1ff836f194201ac0938bb102ce150455e866b0dc230e415e842b19ee29cc26184a5029108c6003863112ea34f41104215842a06042da422196b610fc65c421f8a3a13d2106c855108a10d20fcc867134e08e4375880083cf1a6c2ff8dda83bf001c2d584768387001c5a88bb1147e070a0e9c3c903a50756511800683a70d042fb41c38a7221420ddc8671762090461f85b5143506d642a8809086902ce4c380b28327064c409413585fa130c48182d30269067e3ec8a7e832736442da8a450301056e4338007153a33f44b8415781ce020a0a5ca0501f9050665681d0825b05b400780130a8227ca095c11f02c62eaa093c0290035)))) (q (q (ReplayFast.packedGroup 6 0x1c5c0258bab065208d409c81c714e501265bb813c806319045bb897713da2d842e684ff03622a040ec80670dc20bbc5bb854100060d2c0248b4508c20174392803116da187c2cd8e1b05ed019e1b7839500c22d1a02ec8670a820af466d8a73160204e471140338c8208ec5bb885500ba0bbc0a181470052043c55e86e101120ff411581a505de289c32084ff16ee15040d8853506de285c033800700521904115823d10aa13fc0d2836f01122af46408df7016a2ee437083b50cbe199433380dd0d2603ec019860b0f762d9c37484a5030e187c70d873280cf01845dc82bd0612186457f842480bb043c115823d10aa046c1388173024e13fc0d881a507fa061c39286e906ee0ad402e88ed00cd05ce003814503be00941218220828f2ddc42a89770c82288c4f6814704f2197c41441478c82288c4f68bab05ca288c320823b09fe00a404481b104be07742a08abd0dc22d44434846b04221c0c16d8711127e23fc4fc8a070cca065433388670e762c040c9828f0959050e5138541000e28fc0e888230a0a2d44454891f10ce160c54e411b9756374430586e9030d043e5bb8b2f16a61e6c51f87b88157095c5c9816d0c4502865118629071902461bd81f0810f258c5ad88a9143e253c0a185ab0d62182442083cf178205ca022c25f008901d635180dc809f388401fcbaf09820282002c0051762013c12f811b17f237f46fd81b104d200fc00980bd00fa282c1be876502f603540da888f0efe26543058b6f16ea20343ed81bd00ea068449287830d4a09f42db40758df22eaa01fc0051762061c01f861f02c21be45d5403f97620bbc08d8bf911d600fa027cbb102ce00fe37c8baa800b00fc003800516a22ec402782ef0df22eac26081671bfa37ec0cd81a102362fe46fc8e0100ea1a9411788a10c52288c47a87090ffe128c213858f01560ecc1dc83bd077614fc048830507ea0d0c5de80590f9a021a048c0910d46043c42a86090d25043e2c78b4f00b21f32055c005000e25dc37c8bab1762059c08d8bf9009e04e45dd807508c6293c352822f1c0237e451188a1004200b4280825103c61ac2048c087151901d6002804f0236099c0cb80070bfe2d445d882ef0df22eac6fd8dfd0efa1e0c4bb8b6b16e2288c0c18629095226c405588a9039605da01fc04f15522a9433d8182800b013c0028aa9154a060c33d40058036046c0028201040607fc37c8bb11756059c5fc81b10c52013c03a813904ca263c6fe8a7514ee1b8439684391472222c32986a4800b013c3148147131e2eec6fc8e01007e13fc0038059021e00142ed87b4807f00fc5548aa5030619ea01fcbb1009e0bbc37c8bab02362fe40b38629028e05dc2468265007e31840d78bb1009e0bbc37c8bab02362fe4314814702ee001c51184c111ea37ec6fe8783126224541788b4f0ffe096c5a489f91372089201fc1af000a065c5d8804f05de1be45d5811b17f2059c314814702ee001c511848d098223d41328dfb1bfa1e0c5dd803f1756059c5fc848d05de130447a8c6104261c6c10c8ae300de151c0488d93061900fe1788b4f0dee1ffc64a8b5d04b6086456489f90d4201bc01f81648433084c38d8b7d099a2e120d7c14717621be45d5816702362fe42468629009e130400382651bf637f43c1898f177608bc0878823043220241fc8b7d192a2e04498837f0e3505de37c8bab131e2eec0038bb11bf20b2c45088a9045e043c133805909a5051e5d886f91756046c5fc804f05de130447a8167091a001c13280570b1e1bdc0a3804f15522a940c1867a828f051c5ad8006828f1ffc5e98de7068a19ea027c0070df22eac027827910aa2ebc4c781af0bb600146fc8e0109fe1ed2078c97716d62dc42b486b0809f2ec437c8bab02ce046c5fc8177000e2ebc50f88a91bf637f43be87830236051c0278b5112ee2dac5b88e12809f263c0a380ef0d562eec00d8e251806354c3e3867113ba001c0528e63121234d43228baf143e03c46fc836317621be45d581671a22046c5fc81b1091a061c21682551ee63f043308fb31066359c466864f0bfe013c5b987731de602c47a0817082ef145462b8809030e05dc352809181221ba20bbc0070d16208a0a3cbbb10ce08bc3228007175e287c08d8bb10df22eac13281671bf637f43be8783131e2fe40a3896313fe28d4445813b129605dc4548b5116221284089417781d612340be8e111b51051e35280211bf2380427f87b481e3046c5d886f91756059c5fc8dfb088e12ec0bb811b17f22ebc5d886f91756059c0e18007115209946fd8dfd0efa1e0c5dd80f1143e09ac5a88b7716d62dc41b0851511aa10f44338611137626c40a38645178909ae08d8bf9030e00340098015062109960b38bf9148a28fc22384c1030e003400980150621046e08d86f91755098e37a884d0bfa1f4a004cad3001102be057866a819b2ef449284cb0199046e5d8811a84bb2af42218130848f13fc1b78398835b06b42a084ff08860dbc273411b9c02091c6fc8427023602242b74251947e328a08dc2471bfa37ec3bc8df91c0209441b984ff0e023884016808b000a046a12dc0071bfa172c6fd4251800e288c31489ed048e37e470084ff06de1c02126c00705fa0bbc5ce89f0848f091c51d8006848f0dbc0b384ff049a37ec1e68246849b15040d88bf10882) (q (ReplayFast.packedGroup 6 0x130433782ef088e0b4c53a84e11c2e1b543928395073a187c1ab823f046a229c0f440258a8200ac29c802f175e00e401281090ae6326a004c02f144625dc01585410c5227c429c89ed13f2281c01a8243006e18a451f8a23039a213400484930c420cca01bcdeb007e00bc2a08027005625dc51180370b9a3bcc51d8f411cc6049c7128d67116602ec5308d530a4a1afc69a835b0ef6196c6eb835d0da609346098fb30a723f044f88629147e183c7b98167000a38e410b820b03d616ec34a8bdf06be144406786c7059e34ec72788a90286247c3bb403f975e04244548cad0fce1bcc2b24035805e1504013802b12ee288c01b85cd1de6049c7128d67116602ec7318a611aa614941ae86bf1a6a1b4c1268c131f6614e47e08a3b1e8227c4314860f1ee600140a288eb1bae0d6c30f865b0ef600fc2a0802b005e25dc5118037028a0934475861f00aa08fc0b384c10292128c31489ed140e27e451d86c10f421e7c4748035031a21cc15d403f86ca37ac10b820b03d616ec34a8bdf06be144406786c71a760fcc0264037836229940ba80bd13ce00e417e8230806702bc1cc402f806600ac01784c10a8200dc6348d0b13f6187c2234037805e00cc01584c10a8200dc0038977005e0bbc209802b00ae130404e8d7902ce332c091850106de00fc0038977199614045bb8065117100fe01f80a70f6900de60d8448806700bc22082ec805f1a2c0c3402b9756058c013802b0cd2127c5d780330052097c27f8089036201ec5e68abd06de150401780bf017a187c3c484f10a2e011413483fd012201844ec8bb905de02ac1ed808f100900be013802b0cd200dc24f8baf1756213451f803300522af4370825f09fe02240d8807b179a2d4c2a0819f049e10d449f816d011e0174017841105120a3409b8a67026100be5d786690dea13fc044802903622f343fa821d1722219c2618b19005e0bba02ec84d147e2d4c5318263160204bc0fc4045975615f451f86e1176e2d4c5618a050b8a113c11a87e5000222040858c450eb22c0453d8190806f00ac5d5803306de058c05b8526806700cc5018ef300563d0400d8e251aa61f1c1f889dd1756009c0b18e631a6a38e44888bb7000e281c62989f90d1e1adc3bd865b06ba1b4c7b9860f0dba0bbc36780090afa127c1b28f09161e264434a8d1f0b762f7c1c280371e822b3c53786c91f6606ac2888d3b0d8e033c3348fc0806f04343348756806b28fc01386f516a600244268669144618246c187d317a6212c06c4033800e25dc5d5802706ca288c3148b0f13d900b617784c318821c2422082948057009c5d5802b000e02845878364805700ac177849f175d00ae1e6825f0cd228fc0d88bab004e2d4c2a0802b085a12845378ae719d2126c16581c1015600cc49a402b8cd22cbc51f817d004e2eac37a8b530a822134019802b005a02fc05e861f006a11e414d4035947e0b7c6a740338092097c0d88b5304c61fd4683402d8a822eac0d8825f033e009c039802b965e28fc0be8bab134e0efc5db857d127e16a443380350469000e04b808504e6061c0af82ef09fe18a40038049036211c454587d918822bac07a80df04c2331412080030b260a8c0ab87350ce6116c1ff8ae701161b8424e81db0412078430a4027806e00ac0228187000e00b40528033147e288c5a886290a8212ac32b8085004e124c02e802b000e288c3148037005a02940228541095602142498187053e0dbc0198a3f16a206c4454821f15aa351c52989c304821d2c06d405d80ba09dc120884d0661017651186290926017417788a1135a143432786a30302025402d405d962e0484433405b87162e3201bc02b008a061c1778007005a02944bb8629036215045d58a5102ce09c41428037098220cc13084ab0cae04fc2218085004e15bc038808b053a19cc454805f009b23440364045805a147c019802b147e001c5a889770362150412180c300b6013401d80451756059c138820700ba15040d8802b000e00b4052804517562944130851f04e2013410381670076102c01b84c10d2215ba02ecbaf004a042411a86f305d2070c21684db00d2276471083e3000622a42b888e710cd011601680c3006600ac51f800714462d443148009092601140618493048628fc5a880e701ee1bac6628aa7159e2a5c45389ad1246143424486db0f6e1a843868ac10b7d01160908240805b026c0158541005a00cc51f800716a212ac0d889410dba2eac0038a230c5211040428ab10926118449c83310482219c3758cc5152e06ec3a989ad0d1900b60158007144625dc314854116ee13141b7887907fe37dc25584ff0136187c0c382fb025600b2015c54100ba1104221862300962ac4022802b111d01762a084aa809702f40a740498052006a019c4370a8206a42724031975e221c0a0402b805609e40b18baa8057043c115823b047a21542a081b10c8200cc5d782ef006200cc5d782ef021e13fc115823d036200a413481a507fa0224683808f06de091c710806117720d2c06e802b171a03046534031800e006c0ea8a3f10462d44018808b00961b840ce808f08c21b6c339823910ce012445087111c36225454e8bab072e09ec36084a305320632025c0070036075451f8641104600c404585410c822ddc0038c0b147e0bbc230867310ce0124388880b023a) (ReplayFast.packedGroup 6 0x260048bb081572054079407d8dba0094316807d0d1600b65d88441148a00945ad89db0dea187c016823f021e208203ecbb10a82038a03dcef312fd01de28f8077009605b40b7812280cf097c0248067011e017c683811f01c6145c12e8441026603e4055828b01ad01e611b8a64804b01240128bb10a8206c4003825f00f6110c2208c1502ce05bc245848715620e8c03c807d0236127c27f80df023e0ff408b83c707821d6a03dcbb10a82038a015cd671c7224440684025976200240128baf000e061c006837d18d2116408d40019762187c2a081b11af21bd4575863702da0cbc1d1802b0001013e20985bd077e130c02c82f9005900960128711107e048424f893f0c822ec42a0800700de06c412f8d790dea20fc024808f06de341c06580e3129a017c05486e1088228cc28b80b503ca2a9426b8a73187e2c6444d85b5046a122c55885a904d2086c30e80ac804b2ec41b786f5107e001c02780c115aa19042d880250a82374c05482271521013e5d88049013a0dbc003808909fe097c0d8807b009d02d605a81f8805b1504558802c82470e8c02a412180c22ec200cc1271c4a006207bc0f70db607e2087c8a7021d000630f8229006a00045ae8bc1034e08d2060cad50181047e27f87a2822b08d45e0887481db20fc37a80ed0c020f143e987f50be5040e08181151051037604483fd01b901be037823680632ebc07f825f036215040c38237002a090c0188baf030e090c4318d79024900c621a875d10aa02dc01840199bae0d4c0808018820b338c0028c4280b72ebc177805a81ff014400340f396de1682028c86312c6287c5d885411152047c0288ad501e61b7407f86451aca290c36a86f10e1e1b345e7810502de200c2f4891702f10416028886301fe359456a86f1176215044548abf007103fe07986dd00a22b5408f89ff12c633543288905024205a408285930ede03fc2e8412181e61b745d882ef00a215042c189da820b258c50f88a902f103ce0288ad5023e03cc0d889ff10c6258c50f8bb10a82059c0908629030e33545e5800d0026005412182650bf2250c656892309f61bc406d8a9080a303cc0d889ff12c6287c5d885411756059c3148cd5179604ec1328c130242061c082800d0026005448e894305e2014412a8729026904160798bab143e2ec42a081b102ce18a42fc89ff12c62f2c1328cd5023e22a40c38013002a090c2248cad020a2f8412a883302ae1bcc5484121943e2ec42a080f30362059c31489ff12c604ec66a811f120a0afc32888eb05e2110412a8449106601440ab8a34823f27fc4318963143e2ec42a080e701da04840d88bb10a82047a090cbab02ce18a466a8bcb0276234c1328c130bf204d410a8d711936061a08fc4f5117903ce4ff80f30c5a35e465640999e82026200cc911003103e612f80f8822f008c08b411d976206c4118411b817a005425a40d58026035200dc25f0036069206dcc7501b5002621b80090ab102c650f80b082272ec40048926821f1c442b6401f803e2ec2086c84d031d01e63118078821700240bf41098346054203bc1a300ed03ee5218cd881e30024424405583620152075c0090359038e0048d5681c300243a040df8012366a069c1a9001213b2067c01b179903361bb800910b9032e00d8abc8183169c41740b39c4a02ca05fc35d0a6502d63f88262815f375c0704029824e3894356401b8052006a053c01b1c4a354c24b80ba8143002407540938012024a04cc0090131026e0048170812b00240df409180121caa047c00912bd021600484ee8107002445b407380120912038c009029901b600481fa80d300242a74067801208b2030c0091965017e00484c880bb00246604057801223ea02ac009151101360048bf2808b00245d4403980122b2201bc0090fdd00d60048520805f00241d7402b80121242013c00909cd009607680f703e900265d8802f004e0024420879b00562d4c2a08025006a001c31a87e11ae6057423682e502a6059c4bb8a2311421ae435881d707c62ebc475818d022500d601584ff004a022401a8baf0012047c1b7804e806b002401a8b77006e260c4c08674806f00ac013802f00122d4c3cd8841144e00dc5bb81670a8227b449b82fd0afe142451f8afb040a0b442b980cb0b4a247467040378bfa21ec3eb40358c820022012c3cd0013150401581b10012001c53280bd005e034c01c401f8362299405e82fd046200e2004c02f00122c3c013802b024e06c40b38541004a07241a881750d2e288c5a9825f003e21ec11c86090d2607145c9827b12ee340c2ed88a10d62022468383e303de088c12380f105060fda012c00916162be40178a2312ee182401581670a8218a401a8b03182600dc01284c105a629dc53a86db007e193c349885500122be40158037004a2c2c2a0802f12ee00d45818c1302ce13041698a77057e2c3c01383650c52288c56e8bc500b219444ce8071053900fe450841e806f00ac004854102ce00bc4bb803516061b0429c8629161e2dc45b58a230c1206c46818b530c222a8c5508aa5154e1a4c42a883b0cc6095413e883304c2020c5e2867f0472022c2ee8e130ade0f7c0668a7b01c500d6017862900122dc45b58a230c1200d446a8611031500d601589ff09fe0ffc0048b0f0c522c2c57c8a2312ee18240b38541004a))) (q (q (ReplayFast.packedGroup 6 0x389401580031aa63d045d88dd70172019c71c80448057359c346850d007602bc32c865d008200f42288523043a00e45ae87dc8007213437c8dd7004a3d045d8862914461e3c001802b1cc602fc0258de90086019c71c804480872ec40128a231bae1be43c7802b1cc61c4405f801b001e0ff40248089109a18a46b3803b00c60aac02182ef0d52044468784a5020d000e3c78bb10a821be46eb8f410c5200940248e2514c228ec4ff80b50bb62d6c5f0899b00061bd40128b5b0c122ec404787d08007398c1ad859d1926359c08089111bd238e40b385f904ca000a025cf411762374c04e8062805715040248e250b3a04046f481091ba600aa01dc25f0c5200945118609121614345d7803b00e9006600c804b009200945118bb10a82042405180671acd012e71c8025003218a402b801904be2ec401286290092389401d8dd7054a02ec0258dd308ce27744888d351b9e398c05a8d1b0082040c06e4057975e061c634890a809701247128dd7054a02ec12f884d004a18245118d670a1a1a5c14b89dd1222373c04483fd1a36010403a403b8172015a00cc62900762ebc009c0a71aa61e3c20e80491c4a277469a8e630e222ec42a08dd70df202cc0808de902ce04e450d84c118ea009417788f50bf229140098bb105de15040248e25014e354c3c789dd1a6a375c37c80b3020237a426088f508820afc7318711108a155c01280bf144625740ac8dcf0e8e244406b8e390b36025c4ef401396b60902004c62900263ecc3078008802701845d84009804a2ec400780491c4a3dcc0098009000a06c42a0820d1bae01b400c806d002600246eb807b1c72011200ccd67052e242c3718697175e006402c832103fa37a46bf8987022625540258e39020a176c4cd404b97621eec5d782ef0a8209a4012851f009601dc02a861f176637fc1dc80d318920ce2022c2a51762374c23380491c4a244412f85410362067c1068025008a176c49f899b192601f4731404583622ec42a08dd30dba014c634861f008a13dc177802500d201c406384b9005e0e84558812d06d6103a03dc00900da2ec42148dd3015a01f2036c009036200b2033c0970129018e5d781870b620c7c5d3402d81120dbc04f4019975e3c2403d400980260094033836503661bd45ad86091c722ec401d8baf14c2354c00c87d1147600946bb8bb10a820dbc00480e3013e018c040802c80330124731835b0032359c3d98de880cf023c5d8403b80da0052013c06d002b009427f8bb106ca276c2a0836f036610dc0134013804a004c4ed88bc8027020c05e8d5300760054009878f009238945d7818514c22ec417780251bae0d6c37c85411ace167407a810100ce37a4143809d075215ba036cbb1004a276c21b81a90a8201b205fc0a51cc502d634e810c813f2ec4012856f09fe024e1d6807281072ebc04180b9175e020c6a98baf030a2ec417780491c4a00142a080c51bae1e3c30f859d020223ac6f44083830a01246b380571aa629841ad40579ace0094052818517620bbc0248e25023a02ba007c08300ae024c007816f1761003e008800f036230542a08bb08127036402b8bb102de1504522842d016a020c5d8802500ae15042168a4502de027c5018ac30362359404980e701b603443938594812700940418057001e00340c3809f1aca08fc5cc820f009238946eb82a50176398c6a9878f017e3c2411a8bb1086e10b4522800500221504033859d13ba34d40b786cf1586024c5d88437148a15042cc8a03158606c401287d9102e116c36d8b5b0481024e07e890d11b223840dc85b90126090411c8c7903da0b52049cbb1086e3f042168fb30c1e3dcc3b380931aa23d0429e8118816b166456180830362009436a857b08b60344322846080cf0404449855680af2ec4033816d01922ec4041806702ce1b74177816d02d2030405a8541158606c401280490de21b545d081cf01ca03bc27f803900ae2d74220861f010207743f881e702da15040d888f70d7a182c140825281cb009411c886711420b5c5378b5b153d03265d88541036200940a582430c3e015a033c0c1016a020c0338bb10a82166456181b1004a039438786d5039e116c5d087d908c2095432288550b02034441182ef14de03245ad815a81cb2ec401280d90c3e090c0a540d99762150407140d18b32116c16b88330fb2095442a8a2301b1030605a8bb10a82009404f85991586343c2bd871302d2248c6b2820f04862ebc30f8181088d02d65d88541148a038a033c083036202d45d880c114ca019a060cbb1017a187c07140b58a822ec2041cbb1011e020c01281b101822804561871111e6035c09489f7095a2d2437a8d0f01a202d407283d9047218043f9853081831bd406084ff17622d741b780728183012427f80d1147a1c4401280e9114203dc068802501d222840798c5701f2043c27f80d11586009405a80ed107e164437080c115e903ce0128bb101e607cc467808f016903de11c85ad01ee171a087c08f176103f6511849281f32b0c388881f0b3228e43db40f39762192404780b481d32ec4041882101ca023c05a40e58e220c742c8874501ad020e0d88bb1086e020a068c0e501a1035e40f8a8281a31c44074881f0b5902d60128d77016903063fd845a816b35e407e40ad98d206a42a080710bdd02562f780110129) (ReplayFast.packedGroup 5 0xdc1bd837d13f6070c004800d00162ebc002806b0005003e0058baf10c6000c0068641010e0012004cbb100022eac21b84bb0012306c223816b00b900360058baf01fe2ec40008dd31755002e00180011c122eaa002cbb10a820012004c541176100160018bb1000a110c22081b1000e097c0008bab02ce01bc12c885502ea38240038bb100022eac6e98baf030e0dbc04682430236182c0018bb100022eac6e98baf0062218c5d3880d101e16ac07d8234800b06c4003825f00022eac0018bb102ce01bc12c885502ea304404e8baf030e289c006824306fa046c01a860b117e2d742d588630229000e0d880051cc600040148deb1756012471280030d9e2ec42a0816709820bbc681800b1aa6001c33889dd06ba34d447585f9057e1c243608dd70882112425181011ace167453086e7042e002402881d301bd002636b8fc10c1e001c0048fb31ee63d0404c809b1a423bcc78488c9062a0c6c486836f17de0eb4124400b80062ec40008bab02ce150427f81b102c203541b7804c80072ec40c3837701022ebc27f81b1000601cc00380ff075a2762004c0611761000e0008bab0362150403c400180022ec401284ff06de21340018baf05de1bd431486e30d2e016407e800916b6219c039851b07860cdc52280e080072ec4047801480032ec401280010006002c6e980508017000c0008bb1004a2ebc64e809d07920ee43d980c501860152001c0011762009427f836f0a8202144ed8baf193a13041e483a9059a033401a818d13f60522000c0010c520124712800b001e3bcc3568d5307e227743de8bb10dba0bbc367860f00063dcc2a08011002e3f040508fb30026023c5d84013802a3c244c887c50132004c32d401789fe2ec42a0809080232ec42a086dd05de004421b84b90ec614dc0784011800218a436e802513fe2f845d8854105de028400880090d16017c1b78ab116ba02a410a80b5048100465d885410022005c22080f080032ec400080b9003211040854019800202dc5d84001800206c40164009804a06cc0d483648003211401280191762019c5d8805305de1c44012812912c619044228a2306ca002430485db16b61bd440687fd0fa627b4634800113ea013c0cc87f30ee202ac2564019975e061c6d588870495002601286c480072ec40078ef30032156c001801f0da600247e08437004e2ebc17784b9036215043b18537005d007e0078ef30092389419d8d53014e13a43de878f13b9000e7a08bb10c5200942a0884d0006354c658802b1ba6007c052804a8057000c6a980cb0dc2012404481b109fe033c1fe8025176218a405a8f411476213430485411446)) (q (ReplayFast.packedGroup 4 0x382000c00506de000c6bc800709fe2ec40068001000e003400280030c8e1e6430383570add00060008a1f195a17d41ff824717de02044428b43046a0624296823f07a207da000c007001e0f240058bb100022eac64e400f976213fc1b781b100e500365d8836f000e13fc1d681b100e5002e1b780031762023c0038b5b09fe002c00886ed0eea28cc03983c90786003443688a3001d00461b78bb109fe004400386091446000c4a98829000a0dbc6bc8b5b09fe0f241d683c3001a2e6400788a91362055411c803f13b2022c119807e802306c4039400f800619040038a230c1221043468059176200045d5856a801b001c1e183c900061904511860910821a3402c8bb100022eac2d5856a80172ec427f800a8013024c2b74007800e00241fe400b8a820242004c1b1000a001c04484ff06de0e64640800900062ec40008bab00e60eac2a0801b01d601bc17588ed009a061c37f816480130014004800706de13fc35982b480130014004808909fe0dbc01983fc8013008c00e800509fe000c6bc800b06de0194656800912ea1c0467c400b8006182442086410042008c5d8800117562ebc26088bb00b5002600284ff00060dbc0328d79186e011a002c009001a002c5d780050006003c52289530c12228c058400f8002003c5d885411756) (ReplayFast.packedGroup 1 0x2836f000e13fc5d88001036e02040044001800e000c6bc8001173208fc1b78bb10c3e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4a00800000000802000a00000000008000004a020000820100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4a00800000000802000a00000000008000004a020000820100000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4a00800000000802000a00000000008000004a020000820100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 59, 77, 85, 87, 90, 115, 157, 159, 173, 183, 219, 229, 231, 234] 0x4a00800000000802000a00000000008000004a020000820100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
