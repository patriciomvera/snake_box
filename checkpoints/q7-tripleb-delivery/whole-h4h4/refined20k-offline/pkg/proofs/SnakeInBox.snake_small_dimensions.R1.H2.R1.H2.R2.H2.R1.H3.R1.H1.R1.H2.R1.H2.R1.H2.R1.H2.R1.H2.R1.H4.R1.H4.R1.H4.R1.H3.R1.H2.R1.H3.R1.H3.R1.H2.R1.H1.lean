import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x16c6d129c)) (leaf 0x16a2b4528a3)) (.fork (leaf 0x19e1bc2780f) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1de1bc3382f) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1822e45a899)) (.fork (leaf 0xbe16c2b84f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1da39452865)) (.fork (leaf 0x19e27c4788b) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1622bc56891)) (.fork (leaf 0xee15c29817) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1be36c4d85b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ca334648c5)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12789e))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b62744d88b) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1857032aa)) (leaf 0x1d62bc5582b)) (.fork (leaf 0xe616c2b853) (leaf 0x20230440841))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1be3646b8c7)) (.fork (leaf 0xea1cc2a835) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1ca1b432863) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1aa2744a815) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1722dc53897)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xb6565234))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x14622c41803) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1de344678c7)) (.fork (leaf 0x1d61ec35863) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023c460881)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 53 6 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 60 7 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1776e75cc)) (leaf 0x1d22c454889)) (.fork (leaf 0xc214427811) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1aa34c62855)) (.fork (leaf 0x1e61ec3b873) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1822f45d8b5)) (.fork (leaf 0xe619c32863) (leaf 0xce595242))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x16625449883) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1762d459893)) (.fork (leaf 0xc21642b849) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1a23346284d)) (.fork (leaf 0xe21a432829) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1161f7)) (.fork (leaf 0x17a2744d81d) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x2bd)) (leaf 0x1de2fc588af)) (.fork (leaf 0x1aa1742a845) (leaf 0xd219c32863))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfe1dc39857) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2023045f8a1)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1b22644b889) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xfa1742d855) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13a2444688b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfa1b43282d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x11620c05803)) (.fork (leaf 0x1c22844f89d) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 56 7 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(start h 6 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1508f0)) (leaf 0x16e2bc53827)) (.fork (leaf 0xa213c26849) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021c434851) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x1be17c2b84f) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1d638c5586b)) (.fork (leaf 0x1a224447889) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e22c457891)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1ec3583b) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1151c7)) (.fork (leaf 0x1d21a433865) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17627c4d81b) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x18bf102ae)) (leaf 0x1da2f45682d)) (.fork (leaf 0xea1742a853) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1be35c63857)) (.fork (leaf 0x1ea1d432855) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x17e2ec5789f)) (.fork (leaf 0xd219422825) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xba56d236))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1be33c4f85f)) (.fork (leaf 0x15226444809) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1be33c6384f)) (.fork (leaf 0xe21b43582d) (leaf 0xf15db256))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x6a054)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 88 [87, 72, 120] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 62 6 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17e6f52a6)) (leaf 0x1762b45588b)) (.fork (leaf 0xae15429813) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1ea3544a855)) (.fork (leaf 0x1e61cc29833) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xe619431823) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1aa2644a893) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e62dc59893)) (.fork (leaf 0xc21642a849) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fa3746689d)) (.fork (leaf 0x2022043f861) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1da3344684d)) (.fork (leaf 0x1d61ec3686b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1ee1dc33857) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c631c61883)) (.fork (leaf 0xd219c23827) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x13e2744d893) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1822e45b899)) (.fork (leaf 0xfa1742a81d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1a233464851)) (.fork (leaf 0xfe1bc35867) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x10e1a1) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 58 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x16f6d729e)) (leaf 0x15e2a4538a3)) (.fork (leaf 0x3383705009e1282300e) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1b635469893)) (.fork (leaf 0x1021c43786d) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x17e2f45d83b)) (.fork (leaf 0xbe16c2781f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1da3ac718ab)) (.fork (leaf 0x15e27c4780f) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e22c4578a9)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfa1ec3583b) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe21a433865) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1b627c4d893) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1887092ac)) (leaf 0x17a2c45682d)) (.fork (leaf 0xe615c29813) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xfa1d432855) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1822fc5b89f)) (.fork (leaf 0xea1b434865) (leaf 0x124898))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x16e2cc53837)) (.fork (leaf 0xf616c2984b) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x18628c41803) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1be3446788f)) (.fork (leaf 0x1d61ec3584b) (leaf 0x12b826))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x87)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 54 5 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 88 [87, 84, 120] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 61 6 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x17aeee2a4)) (leaf 0x15e2b45588b)) (.fork (leaf 0x1a214427811) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1e61ec39853) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xe61ac32863) (leaf 0x122894))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1a626c49883) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1762dc598a3)) (.fork (leaf 0x1b21642b849) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1021fc3783f) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1da3346288d)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1ba2f44e895) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1de2bc5382f)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1dc33857) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x202304588a1)) (.fork (leaf 0xee1bc34867) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1722844c889) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1722dc5a899)) (.fork (leaf 0xfa1742d81d) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1d639471863)) (.fork (leaf 0x19a2b44688b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1e2344678cd)) (.fork (leaf 0xe21bc35867) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x12222408809)) (.fork (leaf 0x14227448821) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 57 7 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 87 [83, 119, 23] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x151872)) (leaf 0x1622a453889)) (.fork (leaf 0x1a21442784d) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1762cc5583b)) (.fork (leaf 0x1021842c821) (leaf 0x121812))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1a228448889) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x16e2d4598a3)) (.fork (leaf 0xb215c2a849) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf61ac2d83b) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1a232462889)) (.fork (leaf 0xf21a433849) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1422744d895) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x2b5)) (leaf 0x17e2c4578ab)) (.fork (leaf 0x1aa1642a845) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1ee35c63897)) (.fork (leaf 0xf21dc33857) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x17e2dc5783f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x114197) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xc21742d855) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x2023846f8dd)) (.fork (leaf 0x13623445883) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfa1b43582d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x2402803004003004)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(start h 2 (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x181efc2a8)) (leaf 0x1d62bc558a3)) (.fork (leaf 0xb615429813) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfa1d439865) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xe619c31843) (leaf 0x123896))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1da394668ad)) (.fork (leaf 0x16a2744c895) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ea2e45a895)) (.fork (leaf 0x1b617c2e85b) (leaf 0xb4561234))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1c237c6d89f)) (.fork (leaf 0x2022043e841) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d61ec3786b) (leaf 0x12a824))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xee1642b817) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1be3746d85b)) (.fork (leaf 0x1021e43b859) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1aa334628c3)) (.fork (leaf 0xee1bc33827) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x13e2744d81b) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1f22e45b899)) (.fork (leaf 0xc217c2d81f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1d239462865)) (.fork (leaf 0x15e27c4888f) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1e234466851)) (.fork (leaf 0xde1ac2782f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 59 7 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x14f86e)) (leaf 0x1ca2d4528a3)) (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1b6354698c3)) (.fork (leaf 0x10116f) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1f22e45a899)) (.fork (leaf 0xbe16c2b81f) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ca31452865)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1622bc56831)) (.fork (leaf 0x1ae15c29817) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xfa1ec3983b) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ca354668c5)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x107145) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1b62744d81b) (leaf 0x148689510)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x15687c)) (leaf 0x1d62ec5588b)) (.fork (leaf 0x1a616c2b853) (leaf 0xda19426845))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1be3646b897)) (.fork (leaf 0xf21d432835) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ca1d432863) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de3ac678af)) (.fork (leaf 0x16e2644b893) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x17e2dc59897)) (.fork (leaf 0x1b617c2d84b) (leaf 0x11b806))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x14624c41803) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1a233c6384f)) (.fork (leaf 0x1d61ac3184b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x85)) (.fork (leaf 0x13e26c4b81f) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 54 0 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 91 [89, 95, 75] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1528f4)) (leaf 0x15e2b4558a3)) (.fork (leaf 0xe214427811) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x102131) (leaf 0x1ea3646a895)) (.fork (leaf 0x1e61dc39853) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1822f45d89d)) (.fork (leaf 0xce19431823) (leaf 0xcf597242))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1a625c49883) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1b21842c857) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1021fc3d83f) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ba3446684d)) (.fork (leaf 0x1d21a432849) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x63e)) (leaf 0x15e2ac5388f)) (.fork (leaf 0x1aa15422815) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xee1cc33837) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x2023045e8b1)) (.fork (leaf 0xde1a433863) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1722644a889) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1822e45b8b5)) (.fork (leaf 0xfa1742d84d) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1d6394718c3)) (.fork (leaf 0x15a2744688b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1a233c668c9)) (.fork (leaf 0xfa1b42682d) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x14620c11803)) (.fork (leaf 0x1822844e899) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(bitC h 23 0 0 (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(finish h)⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1736df2a0)) (leaf 0x1131a7)) (.fork (leaf 0xe21442784d) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1b635c69893)) (.fork (leaf 0x1021c428831) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1be17c2b81f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1a224446889) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e22c457831)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf61cc3583b) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1a232463889)) (.fork (leaf 0xe21a433829) (leaf 0x128820))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x18ff1862e)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0x1aa1742c855) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1ee37c6b857)) (.fork (leaf 0xf21dc39867) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x17e2dc5789f)) (.fork (leaf 0xda19422825) (leaf 0x12581a))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x2023c4768b1)) (.fork (leaf 0x16e27c4b817) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ee2dc53837)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x10d1df)) (.fork (leaf 0x1922a444809) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1be33c4784f)) (.fork (leaf 0xda1ac3284d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x2102202402803004)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14b866)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 55 6 (by decide))⟩,(bitC h 18 1 3 (by decide))⟩,⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 88 [87, 120, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(prev h 63 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1548f8)) (leaf 0x1d62b45588b)) (.fork (leaf 0xb615429843) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf21d439865) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1822f45689d)) (.fork (leaf 0xd619c31843) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1aa2744a893) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1e62ec59893)) (.fork (leaf 0xf21642a849) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x2022043e879) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d61b43582b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023fc778df)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0xb215c29817) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f23646a859)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x19a324628c3)) (.fork (leaf 0xde19c31847) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x17627c4e89b) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xfa1742681d) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1da39471865)) (.fork (leaf 0x15e2444788b) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1c234466851)) (.fork (leaf 0xde1ac3382f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xda1341680d)) (.fork (leaf 0x16629451883) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1706d929e)) (leaf 0x16e2bc548a7)) (.fork (leaf 0x3383705e0a013c25046) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021c437831) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x17a2ec5983b)) (.fork (leaf 0xfe17c2b84f) (leaf 0x120890))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1da3ac5586b)) (.fork (leaf 0x12223c46889) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1822c457891)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfe1ec3983b) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0xd219c32849) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x15787e)) (leaf 0x1da2b45282d)) (.fork (leaf 0xe616c29813) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1ee3646b857)) (.fork (leaf 0xfa1d42a835) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xda1a432825) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x114a27)) (.fork (leaf 0x16e27c4b893) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x1b61ec2d853) (leaf 0xb956b236))) (.fork (.fork (leaf 0x104139) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x15224444809) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1de3446788f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x5b036)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 54 7 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 88 [87, 96, 72] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1538f6)) (leaf 0x1762b4558a3)) (.fork (leaf 0xae15429843) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ea35462895)) (.fork (leaf 0x1e61cc31853) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x17a2ec5689d)) (.fork (leaf 0xd619431823) (leaf 0xd159b244))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x13a2644a893) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x1b21e42c857) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ba3546689d)) (.fork (leaf 0x2022043f87d) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1da3746688d)) (.fork (leaf 0x1d61b435863) (leaf 0x1298a2))) (.fork (.fork (leaf 0xb214424809) (leaf 0x10ea1b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17e2bc4782f)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1c23646a899)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x18e31461883)) (.fork (leaf 0xde1a433827) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1e638c59873)) (.fork (leaf 0x1b22e44c889) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1722dc5a839)) (.fork (leaf 0xc21742681d) (leaf 0x11e88c))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1e6394718a3)) (.fork (leaf 0x19a2744888d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1a233c66851)) (.fork (leaf 0xe21bc3384f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x15222414809)) (.fork (leaf 0x1c22844e821) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 87 [95, 71, 23] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x176ee65ca)) (leaf 0x1d22a453889)) (.fork (leaf 0xe214427849) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1e636c69893)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1762ac4d83b)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xcd593242))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x12e25449883) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xb215c2a819) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x104a07) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b234464889)) (.fork (leaf 0x1d21e434867) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x13a26c4a81d) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x2b9)) (leaf 0x1de2c4578a7)) (.fork (leaf 0x1aa1d42c855) (leaf 0x1b235c2c857))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1ae31c4b857)) (.fork (leaf 0xf21dc2b837) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x390360680ca18822024) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1422644b889) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xc21742d81d) (leaf 0x11d80a))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x2023846f8d1)) (.fork (leaf 0x15626c45883) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe21b43282d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xba14426845) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x14227c4e891) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 56 6 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(start h 4 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1558fa)) (leaf 0x1d62ec578ab)) (.fork (leaf 0xe615429813) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xea1cc32855) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fa2f45689d)) (.fork (leaf 0xea1b432863) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1b61742d853) (leaf 0xb5563234))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x20220430841) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d61bc3582b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023f460881)) (.fork (leaf 0x1be2844f897) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1622bc568a9)) (.fork (leaf 0xbe15c29847) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1021e43a869) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ca354628c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1b62744d893) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1f22e45b839)) (.fork (leaf 0xc217c2b81f) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ea3b472865)) (.fork (leaf 0x19e2bc4888f) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xde19c2782f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x7a0d40e815)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x16ced229c)) (leaf 0x1ca2b4528a3)) (.fork (leaf 0x3383705e09e1282300e) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ae35469893)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xfe17c2d857) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ea39462865)) (.fork (leaf 0x13e23c4580f) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e22c4578ad)) (.fork (leaf 0x1ae1dc2b853) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfa1ec3985b) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ca354648c5)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x103145) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x185703604)) (leaf 0x1d62ec558a3)) (.fork (leaf 0xb615c29813) (leaf 0xba15426845))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xf21d432855) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1822fc5d8af)) (.fork (leaf 0xea19431825) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1fe3bc758af)) (.fork (leaf 0x13e2644b893) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ee2e45b897)) (.fork (leaf 0xbe16c2581b) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1be36c6789f)) (.fork (leaf 0x18622c41803) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1a233c6388f)) (.fork (leaf 0xd618c2582b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 53 7 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 60 7 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 45 [47, 37, 13] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x152874)) (leaf 0x3a05c0b015229852028)) (.fork (leaf 0x1a21842884f) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1e61dc39863) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1822f45d8ad)) (.fork (leaf 0xce19431843) (leaf 0xced96242))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x13625c49883) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xc21642b819) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1da374688cd)) (.fork (leaf 0xf21a432849) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023e47b8f5)) (.fork (leaf 0x17a2844e895) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2bf)) (leaf 0x1de2c45782f)) (.fork (leaf 0x1aa1742a815) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1c23646b8d5)) (.fork (leaf 0xee1cc33857) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x2023045e8b9)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1422644a889) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xba16c2a81d) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19a2444688b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xda1942682d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x12620c09803)) (.fork (leaf 0x14227c4e821) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 57 0 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(start h 7 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x172ede2a0)) (leaf 0x34c3985b0a814e28843026)) (.fork (leaf 0xc21442784d) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1021c434831) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x17e2ec5989b)) (.fork (leaf 0xfe17c2b81f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x16224446889) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1622bc48831)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x19231c62889)) (.fork (leaf 0xe21a433849) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14585a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x18c7112ae)) (leaf 0x1da2b44682d)) (.fork (leaf 0x1aa15429845) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1ea1d432835) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xea1b432845) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ee2dc53897)) (.fork (leaf 0x1b616c2581b) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x19226444809) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1de37c6784f)) (.fork (leaf 0xfa1b435865) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x73066)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 55 5 (by decide))⟩,(low h 83 [84, 81, 91, 67, 115, 19] (by decide))⟩,⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 88 [87, 72, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 62 7 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x154878)) (leaf 0x1d62ec568ab)) (.fork (leaf 0x1a615c2a853) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x760d419813) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1822f45a89d)) (.fork (leaf 0xe61ac33863) (leaf 0xd259d338))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1da3ac6686d)) (.fork (leaf 0x16a2744a893) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1e62ec598a3)) (.fork (leaf 0xc21642a819) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ba3344e85d)) (.fork (leaf 0x2022043f841) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1d61b43584b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0xb215c29847) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1b235464859)) (.fork (leaf 0x1ee1dc33837) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xee1bc33863) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13e2744d88b) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1822e45b839)) (.fork (leaf 0x1ba1742a81d) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1e63ac71863)) (.fork (leaf 0x19a2744680d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1c234466891)) (.fork (leaf 0xde1ac3384f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x13a2340e80d)) (.fork (leaf 0x14e29451883) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x16fed829e)) (leaf 0x16e2a4538a3)) (.fork (leaf 0x3382f05009e1282300e) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1b635469853)) (.fork (leaf 0x1021c437869) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x17a2ec598ab)) (.fork (leaf 0xfe17c2d81f) (leaf 0x120810))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1da3ac7186b)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1622bc54831)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1ae33c638c3)) (.fork (leaf 0xf21a433865) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17627c4d88b) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x188f0a2ac)) (leaf 0x1da2c45682d)) (.fork (leaf 0xe616c29843) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1b235c63857)) (.fork (leaf 0xfa1d432835) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1822fc5789f)) (.fork (leaf 0xda1a432845) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1de33c5786f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x16e2cc4b837)) (.fork (leaf 0x1b616c2984b) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1be35c6789f)) (.fork (leaf 0x13224444809) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1be3446784f)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x4f01e)) (.fork (leaf 0x1be27c4b81f) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 54 6 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 88 [87, 84, 24] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 61 7 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x153876)) (leaf 0x1d62bc568ab)) (.fork (leaf 0xb615c2a853) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ea3746a855)) (.fork (leaf 0x1e61ec39833) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xd619431843) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1762dc59893)) (.fork (leaf 0xf21642b819) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1da3346284d)) (.fork (leaf 0xf61b435863) (leaf 0x129822))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17a2744681d) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1de2fc5788f)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1dc33837) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xde1a433847) (leaf 0x12681c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1e638c69873)) (.fork (leaf 0x1b22844c889) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xc21742a81d) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1e6394718c3)) (.fork (leaf 0x15a2744888d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1a233c66891)) (.fork (leaf 0xe21bc3584f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1322240c809)) (.fork (leaf 0x1822844e821) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 87 [95, 71, 119] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x176ee62a2)) (leaf 0x1722a453889)) (.fork (leaf 0xc214427849) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e636c698c3)) (.fork (leaf 0xf61d439853) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1762cc4d83b)) (.fork (leaf 0x10218428821) (leaf 0x121892))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1a22c448889) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x16e2d459893)) (.fork (leaf 0xf21642b855) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x102a03) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b232462889)) (.fork (leaf 0xf21a433829) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1422744d81d) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x2b7)) (leaf 0x1622bc5388f)) (.fork (leaf 0xea1642a815) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ee35c63857)) (.fork (leaf 0xf21dc33837) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ee3d479873)) (.fork (leaf 0x13225c4a889) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xc21742d84d) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x2023846f8d9)) (.fork (leaf 0x13623c45883) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xda1ac2682d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x640a813024043084)) (.fork (leaf 0x14227c4e899) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 56 6 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(start h 3 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x15587a)) (leaf 0x1762bc5588b)) (.fork (leaf 0xe615429843) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfa1d439835) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xe619c31823) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1aa2744c895) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ea2f45a835)) (.fork (leaf 0xf61742d853) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x2022043c861) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d61bc3584b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023fc60881)) (.fork (leaf 0x14227c4d897) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x1ae1dc2c857) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1021e43b839) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ca334628c3)) (.fork (leaf 0xde19c23827) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1762744d893) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1722dc4c839)) (.fork (leaf 0xc217c2b84f) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x19e27c4888f) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1a233448851)) (.fork (leaf 0xfe1bc3384f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xde13c1780f)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x14f8ee)) (leaf 0x16a2b4548a5)) (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x108a0f) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xfe17c2d84f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1de3b4758e3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1822c4578a9)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1aa33462845)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x17627c4d893) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1568fc)) (leaf 0x17a2b45582d)) (.fork (leaf 0xe615c29843) (leaf 0xea1942a845))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1be3646b857)) (.fork (leaf 0xf21d42a835) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1822fc5b8af)) (.fork (leaf 0xca18c22825) (leaf 0x124818))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1de3ac5786f)) (.fork (leaf 0x16e27c4c897) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x17e2dc59837)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1be36c4f85f)) (.fork (leaf 0x18624c41803) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1de37c688cf)) (.fork (leaf 0x1d61ac3182b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x7)) (.fork (leaf 0x17e27c4d81f) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 54 1 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x17a6ed2a4)) (leaf 0x1762bc568ab)) (.fork (leaf 0x1a21c42884f) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x104131) (leaf 0x1ea3646a855)) (.fork (leaf 0x1e61ec39863) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1c619c32863) (leaf 0x122814))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x16626c49883) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e62d459893)) (.fork (leaf 0xf21642b849) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1021fc3b83f) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1da3446688d)) (.fork (leaf 0x1d21a432829) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023e47a8d9)) (.fork (leaf 0x13a2544681d) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1de2bc5388f)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1f23646b8d5)) (.fork (leaf 0xee1cc2b837) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x2023045c8b1)) (.fork (leaf 0xd219c31827) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1b22644a889) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xba16c2681d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1d6394718a3)) (.fork (leaf 0x19a2744688b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1c2344678cd)) (.fork (leaf 0x1da1b42682d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x18620c21803)) (.fork (leaf 0x1422744c821) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 57 6 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 87 [83, 71, 119] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x173ee02a0)) (leaf 0x1161a7)) (.fork (leaf 0xa213c26811) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e635c698c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1762cc5589b)) (.fork (leaf 0x1021842c851) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16228448889) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xc21642b855) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1c23746d89d)) (.fork (leaf 0xf61cc2d83b) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b232463889)) (.fork (leaf 0x1d21c434867) (leaf 0x1288a0))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x2b3)) (leaf 0x1622bc558a7)) (.fork (leaf 0xb215422815) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1be35c4b857)) (.fork (leaf 0xf21dc39837) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12589a))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x116a2b)) (.fork (leaf 0x11e23445883) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1de33c4784f)) (.fork (leaf 0xda1ac3282d) (leaf 0x12c828))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x610a212422843084)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14b8e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 55 7 (by decide))⟩,(bitC h 18 1 4 (by decide))⟩,⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(start h 1 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1816fb2a8)) (leaf 0x1762bc558a3)) (.fork (leaf 0xe616c2a853) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf21d439835) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x17a2d45689d)) (.fork (leaf 0xd619c31823) (leaf 0x123816))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xf21642a819) (leaf 0x11a804))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x2022043e861) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1d61bc35863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0xbe1642b817) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1b23544c859)) (.fork (leaf 0x106a0b) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1aa324628c3)) (.fork (leaf 0xde19c31827) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b627c4e89b) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1722dc54839)) (.fork (leaf 0xc217c2d857) (leaf 0xc4581300))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1ca38c62865)) (.fork (leaf 0x19e2444788b) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1e234466891)) (.fork (leaf 0x1de1bc35867) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1c62cc51883) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 59 6 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x150870)) (leaf 0x16e2bc538a3)) (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e635469893)) (.fork (leaf 0x1021c436869) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x17a2ec5583b)) (.fork (leaf 0xbe15c2781f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1de3ac7186b)) (.fork (leaf 0x14224447889) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1822c457831)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfe1ec3585b) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0xd219c32829) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1578fe)) (leaf 0x17a2b44682d)) (.fork (leaf 0xba15429845) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xea1942a835) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xea1a432845) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x10613f) (leaf 0x2023c4778ed)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee2fc5b897)) (.fork (leaf 0x1b616c2981b) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x105139) (leaf 0x1fe37c6789f)) (.fork (leaf 0x19224444809) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1be33c6388f)) (.fork (leaf 0xe21b435865) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x6704e)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 88 [87, 96, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(bitC h 27 0 2 (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x17def42a6)) (leaf 0x1d62b4558a3)) (.fork (leaf 0xe615c2a853) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ea35462855)) (.fork (leaf 0x1e61cc31833) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xe619431843) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x16a2644a893) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1b21642b819) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ba3546685d)) (.fork (leaf 0x2022043f879) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1da3746684d)) (.fork (leaf 0xf61b43584b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023f47a8ed)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1de2bc4782f)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1c23646a859)) (.fork (leaf 0xee19c2b837) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1a631c61883)) (.fork (leaf 0xee1a433827) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1822e45b8a9)) (.fork (leaf 0xba1542681d) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x19a2b44888d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1c2344668c9)) (.fork (leaf 0xe21bc3382f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x19222424809)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 58 6 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 87 [71, 119, 23] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1776e72a2)) (leaf 0x1722c454889)) (.fork (leaf 0x1a214427849) (leaf 0xda19416825))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ba35469855)) (.fork (leaf 0x1e61d439863) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xd619c32863) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x13625449883) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1762d4598a3)) (.fork (leaf 0x1b21642b855) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1021f43d875) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1da344668c5)) (.fork (leaf 0xe21a432849) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x13a26c4681d) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x2bb)) (leaf 0x17e2c45788f)) (.fork (leaf 0x1aa1642a815) (leaf 0x20238440861))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ee35c4b857)) (.fork (leaf 0xfe1dc39867) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x2023045f8b1)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1722644b889) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xba16c2a84d) (leaf 0x11d88a))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x2023846f8a1)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1b43284d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822844f89d) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 56 7 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(start h 5 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x184f022aa)) (leaf 0x1d62bc5588b)) (.fork (leaf 0xb615c29843) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xea1cc32835) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x17a2b44e83d)) (.fork (leaf 0xda19431845) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1e23bc758af)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1722dc59897)) (.fork (leaf 0x1b61742d84b) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1be36c6b89f)) (.fork (leaf 0x12622c41803) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1be344678c7)) (.fork (leaf 0xf61ac3184b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023e470881)) (.fork (leaf 0x1be2844f88f) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1822c4578ad)) (.fork (leaf 0xae14c23817) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1be36c6985b)) (.fork (leaf 0x1021e43a859) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1aa334648c5)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12781e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1762744d88b) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1822e45a8a9)) (.fork (leaf 0xc217c2781f) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1da39462865)) (.fork (leaf 0x15e27c4788b) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ae354698c3)) (.fork (leaf 0x1de1bc3384f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xba1540e815)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 60 6 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 91 [92, 89, 75] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x200441787f8895708a418444a9861230ec18144a5893a126415a4485970a2cec5d8448397162e3c234447f8a4218ca23ecab5157a2f7a23aca6514d20ada239c135026e0ad222dc449088e0a62153cbcd054e309c15144518312235405886730539113e21c84350531113621e843b0531112e20884170569100682a906486cb0d9476543ff86ca3b221fec3651d8d0fee1b28ec487ef0d9476143318662378a1fac3311bc10fc61988dde87df0cc46ee43e78662376a1a4c3491ba90f961a48dd287bf0d246e843db8692373a1ebc3491b990d361a68db6878b0d346da43c3869a36ca1d8c34d1b610ebe1a68dae875b002c6d343ab86ba35421d4c35d1a9d0e9e1ae8d4c874b0d746a543a3844a34ba1aac3551a3d0e861aa8d1c86af0d5c688436186ae343a1a5cd0106c20d2c679439f86c233ba0c5cbc7031502f65e380bc87332f2c05b83858a1e049a1c1c78f123d0e06221829886ef2f3c2f983758736100a1b3c12b17950d9675f80011d810d7e5e58bcf00a2102c034812a86b32f2c093804702590d4e5778af1053d0d466938d29013902ee3aa80bb17990d366d582cb1b590d266e48dcb031320445e6818917a50d1e6dc8c211b7506de6f281b71bcd0cc66eb82cf1bb1046e6cb8d95183235aa089cd7f02263602005c00b1b2235fc6c0832900160d3c1ae8d91023635046a88d6300160d741128d910236364c6bb8d791ad6357c6a783651a7d0ca66aa8c151aad046e6c08d7f1a6e302469c400b86ce046c1ae8d53069e35141ac8d3506aa34941a3833106920d341a883290016418c8308cb48017002c6614329865233421a8c35119b50d361a68ce886930d2467c4331866234221a3c3531a2d046e1ae834f044a0d541ab8d671ad235546ab8d511a82350c69b8d391a62347c688811b06960d1c6788cf319da33841138cde8237340467d8cfd02360d7a1b3c35d069e08946bd8d7d1ad60d8c6b18d511a860d966978d27180234a21b1cd6b1aaa30446ab436186c2337415c8cde86c30d1c670435f8f862f2a1aecd47059a35221a7c22506b234ca112c35d06be0d3c1a583471a06341467e8cf119e633b4670822519bd0d7e1ab8d1286bb0d54690435986b20d5c1a98d1486b30d5469143579a16000c68643559a320b2468d435386620d3c683433186920cc467b4349869a0d24673434d86a20d3466c435186a20d4c830905f19650d4e0058cc086a30ca4667434f86620d2c67a433186920cc46724349869a0d2466b434d869a0d3c82f905d19610d3e0058cbe869b0ca4666434b86620d1c671433186920cc466a434986920d2c82e905b195d0d2e0058cbc86930ca466543478662334c1a3834920b2415c6554349801632e21a3c329198d0cc6198834720b641646564347801632ea198ccc906532f1c662400b978632da004c00918d6002a18fc00918d2002a17bc00918ce002a171c00918ca002a169c00918be002a003c0091882002a002c00517de001a167c00517da001a166c00517d6001a001c00517d2001a000c00117ce000a165c00117ca000a164c00117c6000a15cc00117c2000a15bcbc9178a2f6a15acbc717862f6214fcbc517922f5a14ccbc3178e2f5214acbb700150a4e5d4800a85232d44005428f95be002a145cadd00150a1656c800a85072664003428192c6002a13fc961001509f640d800684f3206400342698fea000a133c7f3000509963b4800684c71d94003425f8ec6001a12dc75d000d09563ad800684a71c8c00142518e36001a126c719000d092e38a800684871c4400342398e1e001a113c6d90005089636b80028447001c36a80048407001c36980048403001c368800483fb001c367800483eb001c366800483df001c365800483d7000c364800083d3000c363800083cb000c362800083a3000c3618000839f000c36080008397000c35f8000838f002435c800a837b0024359800a835b0024358800a83430024357800a833f0024356800a833b1aa4004419b8d4600220ccc67f0011065e3098008832b184400441938c1e00220c8c60d0011063e30480088303146c004417b8a3200220afc517001105761d8800482b70eb40024159875600120abc3a9000905061d38004827b0e94002412587460012091c3a10009047e1cf8004821b0d9c000410b86ca0002084c363000104161ae800082070d5c00440ff86a20022076c1a1000903960cf800481ab067400240d383360012068c1990009033e0cb8004819b065400240cb83260012064c1910009031e0c78004818b057c00040c382ba000205fc15b0001028e0ac800081430354002409f81a6001204dc0d10009022e06780048107033400240818196001203fc0c9000901f6063800480f7031400240798186001203bc081000101d603e800080e301ec000406f80ee0002036c075000101ae038800480d301bc002406780da0012032c06b0009018e034800480c3019c002405f80ca001202ac0630009011e03080048063017c002402f80620002016c02d000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1c8e003896a8e4300044b946a1863e1a8238fc2cd0edd062e0c4818a817b02e405e471d80020da228ec2cb02c10b4e169851c8e370b3c41147198592021238bc2b900650ece00283b28aff15fc5e947158b0e2f4a2c2c58517a5160e2c18bd280e70b3c0d14003800601ca389c2cb0ff10a861508bcc85470a8c5e6435b800e0d6a202c405179d1c4618f8bb0881b10345e7440388062f3a004c009177104a60948bca824f049c5e546f785921caa355c7d7179516663e68bca8b271f445e543c380121aaa1d3c5930b322f721abcbcd11ce13fa070c3c301c2367c08d8d951b2e36843f18bcb1b0236146b783571aaa03e46ab43299aaa1e4c6ab40e18dee0e9c6c08d7f06520e9c6bf86f701c20d5c6b88d59074a1aa41a883a106c21ae41cf8ceb17e633b2194cd6b1ade0ca41ab40e19aaa03846ab470f84521c3619b830a8e172a743c18a868e0f0f241e782988e0b2f4c3378bd3030e0d3a07ac0f501e20a62380ce17110a386237ec52d05311bee00486910d5504b60968bca8d731ae467f43a7874e36222a2c54520511be62a290268def0e9c6c5435186a234aa354c6a91a751bbe07d82330db11bae80290070bfe2f4a372c271184609d236fc5fb0bda2f7236ec17301da09ca36dcf2f08323cc236cc2c908721a9236bce6911da39aa36acaa3150d1b4e37989b88da30d6415a46cf9126087c15b800505691b36752833b1d451b2e73b8e791cd239ac72e8c3d1ca91b2646b8bcc8bef17dc5e946c78736161a362c4a50856137c23846c3970a2dfc5ef46c1971e0df42ac46bf979e0edc284867c8d7b0df43278558854b2f3415582a48d772f343a984ba8bf317e40d585cc8b031ba44d94343905e20d414f433b86760d0c5e6895b1795102618c8300875b09241238298875306d418043a388122f3a1b1c843108a0a7a1aec58117a50d3e2fe867a869b0ae436f4349907e20e414f43479412281414f413197960d9c60381308663126c24b8bdc844b3cbc2148f3082272a2464f8a8480170d1c35d833106920d546e3834d07520e8c0058225069e0d746d38d951b5235541b181131aae365c3cc8d28822734bc6a181131aae35546cb8d951a6e34e408887bb1795044e6a88d3f1a9e35946bb81131b190e8e1d18d5f075a046c6b943a9875a046c1d48d771b1e002c6d446bb836e37c21a3ce031c021aec1a38df28d770d546e183e507ea0f160db8dee86ab0f1435d83a71b1e0d541d48d788d7736941d38d891afe36046d18d97183636521d3c3551aea35cc1b183578696356a1aac34b074635821a5c3a70d761af41aa83570d720d2a35ec3511a591aee3548d3c8d731ae45e58cfd0e1233ea35cccfb00ba33f235bceb1000e3aca35aceeb000a3bb2359cfab0a223eb2358cffb16663ff2357d045063e411a1d5d04d0012413a1d4c3a31aca0eac354834f1a810e8e1d486af06a20e8a357c6a91a7d1ab676f8bd3073a3b7214ec29d17991aa669b80b91a711a9e6ca8d970fd21f9c15b46a581220212351caa30dce26ca34fcb7516ee286c28a469d971222745ba469b87260f241b443bd80020ef41b883688d1f1dcc37286de84f321c413c88748c4b2f3433786250c472f343118683815e0ad2312cbcd02fe1892340cb6f19422dd21c0c43f070119fe58a8c8f163919f65e7844b056a014426a412589120494247467b873615f233ccae515ce0a7a33bcbcf0a1e19d602b84028ce71f7415b466b980609ca32fc2ad02de09d232ec185053908b611680848cb7175c29585588caf148c2ad86558b1a163c15a464781c6039c14c463b979e1034288463993e227ec15b463797a6032c07685828c6b0c041858c3f123d18b631e85290c65189615682a48c470a7415180cb0c3f0abc15a452797a6149c589461b8ca20dfc581855a8c2f05c427a46158b1e05c42ae46138b1e05c42af461187362f3a307cbd307221634306c587184a160202ec05d179d182e3f587ed17bd136e50e84da8c13286c54346078eee2a42302c77d143a2a1a2f4c5f30bd1098e5778b1484b7193c234425584c613fc12a825b0f59101e2038bce8c07387471945ef9cd20acc73545e98736103a097c12f1795099e1338bcc8bcf203c46b4517972a145a132c72d09e5098e13282630f59179640187f885c7403c17190108b7b30e418045b99efe127c7c045b782622f2a095c95512b20d9a05dcbcb180a04aa05cc0b901762f2a2d5cf531ecd169e7da82d31f6d167e817859e8b4b2f2c19e812a8b4723845e642f785ee40e22cfc2f7206d14462888bce8b3b0c0c61b82fe8b2f20cc58d45718ee21caa2b7c6970a810636303818c8acf1e0c545455588da311c237455390fe220c5ef454f9fc616447f24545a046194481242f7a0660bdc81a45198a322f2a2a0caa30eee2b1c544451b916a22cc14f45039432140a28cc7cd19061f3a28bcb9917bd145645888af053d09a63be87ae84cf09a413388e08a0f20ac58f4503942e0a7a27fcbcd11c2325446c44fd97262e5c5ef44f58aba311c2af44c3925a130a279ca1d11621df439544e58b0631342c244db94360a7a26acbcf0816312c203440b88162f3a267c33d061113264bc89b289872a8c3c187ae87770eec1da8298897b15642b080d30b1a0ad225dcbcd1736235a25bc8a509672e2c5b844af862a08d418244ad8596) (ReplayFast.packedGroup 6 0x1c4c14f48dd872e183246dc8db17951ff614f87fd0e25236e19e812691b323ac5ef42519eee3e2a121c251048621ea043c0870e3103a602c80e891af0d0c58a48d59f9a3f6c7f448d3867a1d4c5e548d196860022467c58917b9233647482b6867f0cfc5ee48cb904a20a414f48c9966226d2463cb31118b26d464b89b6918723a439348bd8dd20a7a126c8e90e961c9a125c6ed136a092c1268c790f6922ee39986f691570bfc61583049153029409746e38dc60d32450cbcd101a239c395489f8dda1f743da474f8e9e1bda44acaad0de21cfc49b87ae912321042044827925a209a447cbcb01ee0cdc093424b849a092c3d8488d853e20dc1a648898cc619c45b748878afa12240c48885817213fa441c39d14b61222413c827123d216631e885890ff076460f81de90ef0dec24c847090eb070c0e2838090e71b9c1a64837907620dc14f483183620a622ccc0b9016e1662416c831105a0a7a436c6e906992196292852305310a865e682af015e0a82430c97b0e41217e493885b9066247a328c6510c7a2dca396c20b00821cb242cc65116e11bf629586fc90a705d42f1837d0d7a31842ab41a986de1c72074c03701d206a438b4851872e1c72427c17103b921364a78bcc90930dcc38e4847840e082c25248358a7614e414c482f8bc605d4411c1d51852075a410c20704160ad240fc09908d1207607b850509ad18363068bd290370c840b481d687a714dc40943d187a20f4c14c481995d62bb414f48179f1616e240ac2c704d512165e9858b0cb21c5218fcaa1063e24e4242481397a619bc0c2857c90232f4c15a865502f2160a405cf5b1ee91fe679a8f4a87430e8478f47f19e123c7a35bcf091e491ad635b86b48f5339bc741476f9cde3a223b6c6b91cb11dae7218e588ed3390c72f43e787ce38ca0dbc1b71c1d1b366fb8e0e8d5b06dc70443f79bee38221edc3db0ede3cda1edc3a10d9a3c821d0c6ad07420f6c1fb8ed48d5b1ab478543a18ece0e843b68e9a8ecf1d943b58e848ecb1b3c3b48e708d9f1ae43b38e5a8d731ae43b28e448d730f9c35c8e3487cf0f5c1f38e1e87af06dc1eb8e0a836f0ebc0db8df88067003c00682b900ae0eec01946b18a222b4a042c2c901c6023c11f80848d5f222c10b86ce8ae3286439982c9114e1d3c2b8426585921d141324545975a1fc21a5c34b0f510d861a58d8506c21ac46ce43af86960ebc3578d8685c70b8c2a247718ee215123cec2e30f391fde3b8879c8feb3f7c7f647f39fc23faa3f6cfdf1fd51fae7e38fd08fcb3e741fe47d99efa3e423ebcf7b1f211f567be8f8e8fa73dec7c747d19ea63da23e7cf2b1e811f367968f428f8f0fc478a43659d1e0d923e2ce9106c91f0e7338e7a8f7b399473d47bb9cce39f23dcce3b1c9d002e0058e2a8f6f002c71447a99b0a0eba1a5c7a9069635723d4cd591ae10eae81e83aa87eb40ec1d543e5a07a41021e2d03b208103860708e12873f0384708400b81c2002c70a4355873e37ea070c7a9078a0fd41f280e106aa37123d4c39f1bfd1e9e1cf8dfc875740fc1d542f7a0620bda2a2d0210a891e7680f85448df3407437c4799a0361be2171cff905c51dc67fb82e28d533fd435446b39fe61aa21ffcff107fd0ff67d483fc87f73e9c1fd45a79f4a169c3598fae8b4f169c7dc476f9e3a1b363568f0687e33b6c1f843ef9db20fba1efced707bd1ad676983da8d5b0fdc36686b51da21ab477046b58d6a3bba366cef91df50d96750836487633a7c1d843a59d3a0e9235bce9907410fde3b683f70d6e3a5c3668ea68d6f1adc75a476d9d021dae73687699cae1d9e72087659c621ae670d83e79c0e0f5e0db8df4875f366c1b041b78d6206dc1f383d71b7a36641d741b7836e37a2358cd830d5f35646b6435199da0d42200cceb06a10eae20083ab0d5e412a1d5c3ab20a5100620086b10d5e4122358c3ab20a10b8e171900d0d62400a171c2e3202d1aa6354900b0d624002354c2e320290ffe1ff90090d623ffa1ffc2e320250ff61fe86b31f650ff62d38fbc87f70fec3598fb087f7169c7dd43f187e20fec3568ee887f71ad477b43f19df23c0a1f7c3ef07e21ab477343f18d6a3bd21f7cef91e010f7e1ef83ef0d5a3b921f7c6b51de50f7e77c8efe87b70f6c1ef86ad1dc50f7e35a8ef087b73be477e436586ca0f6c3668eae87b71adc75e43b187fe0ec43668eac87631adc75d43a587fa0e943668eaa874b1adc75c43a187f60e843668ea887431adc75b439f873e0fc40708dc107bd0e7e0db8dec86c30d841f783db076236fa1b0c1b71bd50d461d286a906a20e841b0839f0d7108b616480b104591d8e189817504e51d860da84088ebf0b2404680848ebb2f4c33186c68d37000434d4161859614940b581608d830b2406c80b1010919ae5c486c08cbf0ab40b7866b0cbd1a3e15c868e8b0f2f4c5a386110b0d179616585e48c2f163c30b436980020dc429183688eb70b2c0dd818302c11d66164857089e70b242794757862a12aa3aacd970fc636523a4c48f189a1242352c0ef059202cc21882330d491d0603d809f09191cf62498c0709191cee5438c87151d1cc61808c2d0609068e167858f02fa081c0b881a28e5b076460e81da817702ec09740d7859a035a2bec57d17a51cae46f8bcc8e53236c5e6472791ba2f32392c8d91799))) (q (q (ReplayFast.packedGroup 6 0x2cf65098abf15092cee5e783a31892101a597c393085a2122592c0f30e2d27ae50389ea96330a6432387169613252c48682b6960f2a8c37887b0960b281c580ca9d150d1a3e414868e8cbb2f34337865c95ff03bc57c4afb8632076210ec219043a2f7257cc0b30e312bde5308fcc95d70e6c39e4ae9988611b2572cbd30bea15f2570cbd30bea161256fc7970f2a0a7a56ec37b15a12b6e0938c0d02512b665528a9908d92b5e5cd8b7895a7123c624848c95a311c45ff846a959f0dec15a4acd929e1b22565c05105692b26028812e958f060c2be4ac382da09b2560c51d0ada157a55dcaeb10c12ade0288366956305a4557c32104d92aae3c18aa995462a1a550c219043a0cc254fcb3113652a6e26d8b78952f2a9454c846889871bc42614a9397362f4c52c8bcc950705e40d8851c950305c42c7856294fb0d9c03d812681772f2c09680bb0156014432a474f8f121d3a10fc42b01d614044cc42179c2e386410b821f056929ee2878a79816e1222339c7db0ce529de0eb80cf03b129d65518a8894e709b4068827094e306241ae4a6f827204ec5ee416582ca29b60bc851c94d710b41cb81a894d3057415a4a678ef21eca532c5d50d7928662c683790aad275e04d808104d51e9e0ba803b04c306cc0eb425d84c209742ac44678f4e119a3f2c0991432193c3d3cc5708d11dc6320846889732a9428884b9151d100620087708ecb275c3f243ff88020ffa2d3c9d70b4d1bae37587a68d6b23ac35a43df91d60f7a1a8c6eb06a21d9474443ef91d60fba3e3c8eb0f8d0e7e375839e86ab1bac1aa41b786a21bac0db40e18dd603821d0c3510dd623ac1d0476d8dd60d443b646cf8dd60d4436743db86a21bac47583db1e951ab61a886eb0d591d9e37583510ecd27661a886eb0eca3a0a1f3c6eb06a20f9a1ebc6eb06a20f5a1d7c6eb06a20eba08dc6eb06a2046a35cc6eb06a21ae472f47b980161ee23fbc4010fed0b8e20082e28f3b10043ce46a988021aa2359c4010d651fae4ec87ea87f7275c1fd43fd93ae3e7c1fe4a6393b23f0a530c9d91f891dee3bd877f053d297e558871094bb1dec3bf835294b3061428e4757866e1d5a529c5b516662c5a526c789143a2a12525c29907020e5c2444a49925228a2523c2b50caa0dec2ad4a4583ae018c0ee41bb837606fc14c4a4386fa137c2158468948316d45998b16947b0c1c60b830894771dcc41f88729473070c0e28298946f17bc73b4a358a222afc5e7839b091128ce5e5850f025a0d9c0598057053128c64f782d317b928b618c81b503ad28a64a8883d123d0e761ce8bd2944f2834507829e944b2f2c06f812c944710ac2528554943f39a41638e6a943302643278466942322b45cd8b6e94170c543984a05835e1022501c4e30aa927fe6cb87e31b2925067ab85b9128127ee0e08335060d27e619b80dd060927de54e8781150d27ce5718b7693df104c20a8bdc93db112c1c7840c93d72a64543495b8c9e256a4f4cf1b179e3cf479f89e78db63c8c4f2cf051e19278e79c8f3b0db63c143f849d585ee1e642cf89d48e4b1c9464886c891af2cc446b49e18d2e1a024efc0eb062a1a5c39849dd8a0210ac24449db8a22100a3dbcb291639002e37587b70016083c702400b873e002a4eccfbf15e63f02375cdb902ee36ea200c6eb179d0d461a886f30801275e7d18ab31f41275682183aa93a71e243a686f693a303740d98992939f06d44e6c5f30b9921b63c686ff10d9272e31c84d493931c046f949c797a60e6c4e2c5f30af9270e01b85d7138305d40eb498d836626324dfc04d006a1c5a1a7c34f17a5180630085f5162d26c627584f117b9213e103884e935b2a94271873a93532f2c3c4874d0d55269649c88770569268e05c87530919268614f83491339267e2888abf092526763c686ff0699266e1c884990e79266627184d6932f0e6c2808492932b1e243c6829e849b09345e6499380ae26324c8cae316f1263e509898a931b00dc38b498b97362dca4c4cb9b0ce2124a4c3cc790f61230e5e6874711851f863ef87e117bd260e5e587db0e8e1aaa025c03500961c5a48dcb29123525f64dc89bb0de62ccc0eb47598e9a1d624bbcb310a0d25d619e859c92e72ccc4da497186e625b2141c9b5050626ca4b7c6f303661c5a3fec29f069220243fe496d872a1c724b5c65509c9021e054808692d321f4406887a92cf039415a48e191c226ea4b2c41f0569258e332863292c302c404240a7814e021a2e7c5cf17b9257e43e82b692b7026448849599fb23f9a4a9cbd302fa163c272494b9cd223dc73549458c921a824a0cf5f06c33dcc7c3434b8e9a1b2208dc34b02360d8249fcf0d1e4524e604a849d0aa9083e70b820f1c3124ae15a8821007a21fa493c2b905311ff61a987fc92432f4c1ae8c4b0b0924767e58fd892372ccc48549158ce2198c5b949139c7e391a1abc357179924460ba826c920b2bbc482490d9cd223ec735490b82ea157a484c04510fd09f6393827d0d91241e5988b1486af20341ab490592f21c82481c32f0682233a480cbd30cb2162c1ae48ff879a0f1c14c48f9847a08fc14c48f5865e0c0a479c23104660a62478cf571ebd23be70b888b1c3123ae766837f1d9d233e2c588ce91cb0c741888bdc8ff71fec38948d991ca236246ec8dd17a5238663889b891bf) (ReplayFast.packedGroup 6 0x324e6498b7699432dec3f04c9f8eee2a8c5484c9d8cba08f45e64c9b853205ac64bc8650caa13d2648c42d07130e2438e4c8f8192031c0ee4c8d866a0bfa066cbd307361d74066857c99172a8c3028c55150d32265e58b5b816e2d6a03bc511133e01fc5aa407180e201dc244407f892601fc2444c878cc619c45ba4c8589be10ac26b4c7d80b225ba63dc4db05962a2a63ccaad0de21eba4f4cf2913d112ce50384b291b72f2c02d88da98ef05d418988f3012209b25d6ca1316dd2b9e5738bac847708ec22480b30ebd31d60b9858f0abd244e73b86cb0dae244a639cbcb00b604c2220c63f0cc6110411a863298e3193c1364c6d8ca62e241364af596662bd4579855898d71bfc3bf4c698bde39ca497cf2f1e6208944b24879950e22cc56f45f790f621e402e85f70805248e491892f17bd319e00282b698cb024c08742a3979a0cdc15180cb053927165e989c50be630f60668714938b27145e94803839e07944128803101e30f204dc09b0545179657685e498c70ac41558bdc98bf02ac2db4c5d95321cea5fccbcf081a2fe41d14c5b96462cfc58f48a5914a229c14f487d9e5e18e4798471b900e239c43e871a98b32f3c2fe805b080531563c08352989b2ccc58a4c4b8f1a2ffa624c7930b522c6a621c43316dd3106329863d16e930065718c0091d73a541928e9281c323ac0708c331c1903860708e249867385c70c8c331c0930fe7a38f4508651dfe3bf8872987b206446f408192aa0202387c31301ee06d43874c358ca62e1c2364c2d883e2f3a30cc6530c322dd2615c22b0a6e2962614cc3504d53096022832103bd2e3602a803103bd21364db8c6f13751e2e19d830b0b3a08a4426478789ae13a426e8bdc87170e2c38e40db8372036a106c7870f160a7a104c20d04122f72040c0f7179501e615a82ad012e02045c6807901ad308658e8c8d1625306e5e5850506b130665e9834f0bfa0e6c60acc610afd304e6f986cd1c42388c1078e0507ed16f62de830296030d1c5804979862623cc180472192f20d1c3904c118f22136c542485b929e1dd442d4c0f8eea247a606c3150c8e0c02384c4330a2231645a4405d8e1201745e547df979625243ef86aa8e071c0c2014c09862a03ac1804c0781ee28ec5e54c0584e6300e60182749803281c3e14bff94262afc5424bfd8ca61faa5fbce69058639aa237c46f180611c25fac64d0d412d162888b4497e7144455f84a50e910c1e1808c13060d1f0e5c387ea8f771f0c3dd8e691cd6398472a8c3d1ca52fbe55482fe97db2a645038a9084bf1ec412f87ae97d709044fc4a618022005c1c083930a0212223f5cb71192a2dda368c16d0eb50ff65e583810a0a049436840638aba07740eb80630ca90f7e1fe87ea874b0e941ef439f873e3892475c0e11c4d0fc65308fce87df0fbc47583f11e2d2f161f78f1297630fbc78843fb9f360fea5a9c0fb17611e4e2ff8bd28ef303e43bc8bca8bff17fc5e7479181f21e4c5e5454d81f21e445e545498a9215345a94ad7862a23cc1824a8b8e0e0a6437e8b2e94931dd452449718a0214442878a8b17951d3e4fe87370e9d10d61e3843512e12a0e5008ad6932703f4554481f8c9e207a436c163150520a6414886c81b7036c4c94abb97a62f3c1cd85ff0af9224641e8890910719c444148498a460e5c4244a6b87922f121b7c53906dd0efe1df853514d51a3e37f868e942b28543a7469b94362aea295c52b085a0dcc34d498d81ce26321dec523087e0e5c1de46cd8dd61b325f3c73517cd2fa62158501073612425f3c75109e52a2e54e877715152f96215899697772ccc5dd42a7854e2f325f1c33b066e1c963928bcc97c32f2c0978c1302512f6e598828297b32e2c5b94bd797362dca5eac5350a6e0a625e8c837123d2f260ba826a978f1e0c413c94d115a209a5e2c53512d92f0e7cc83fa896f2bc425b4bc1837e2efe02c8716977b0d4c5b74bbb8b1215825dccb310de226ca5dbca0117162ed644e898a975328045d44bb390ca25c414c4bb181fa0a625d7c0eb021d2eb6402871294771bfc51d4bab8dfe21ca153c337054d2ea61a98ad68ff720243fd49638482258a56bcb8b113a2b5a5d3c69716912e96297853105312e8e370834c9743142426b4b9f81f61c625cbc0ef01e60a625c9c6790cfd1d963b287ea97230f5c1f38603041e38122dbcbcb025a2fe42db407980f201f41384a639f0e169e5318f950b4d2e3e5e5805b0b492e3604580a104e10206040809b04e1257e3d98c6d0f692206440895e96ff253c48f4b6d9b2e36540a189ff17952d9e2a78bd2884f108c2138bdc96cb109c5e74b6183be2fd40ee47298e4e32243944b5f97a6163c0bf89208f0b1e146ab811b1b0235fc4ff80dd1ad60eba5adcbcb066e04b221dc77d0e66226c21d4b57835e06cc14c4151919e05440aa865496ab056c15a4b538caa2d46136808304e52d3e5e68e530dae39747394ae197a617d42c18c4d15c109de327809904ed235653088d4969b29f44104aa98f0a2aa25a5c03d041607825a4ca8f190a2a1230fc3530e410ab6156861e8b0b1904319413d8afa04f42c24b4790fa203443c443b942a1d4437b436f88760dbc1da896c827304e409d83a708e5173e2e985ce8d9739e43658e531cb92d165e783b906ed090e4da828304860ada5a0c609053d)) (q (ReplayFast.packedGroup 6 0x5d41898bd30f26063c6d3830916660cbc58b8b1d107e0d4c16482990a3a15e42bd8493066136ae2b585691b53163c5344da782ea15745228d8f0c2a15ac5344d5597a636943c98d550d2e322a6aac7b71aaa2c726d2c79315e614846008b1d02ea2ccc6c84da39d160ec26d0c23111e60e044284d9f82ea2dc46918d2b0aca155a690c5210caa34825aac07f00d62d526cece211a49329e58b8ca71625366e6b58df30c0603e447786a69b3306bc4754cdd870233726c9c8f30a39364657985650fd6194c2ab4d8f8ae615a461147c395c61f0a68ec5211a3911262248c1c9b1b05a452c4cdb87360e044b68cdc8d5f1abc70c489b8892336a39bc7371135362e79c8d28868b0d141cc4d898f2227aa6c3c07d01422b4a6c2ca990e75360e022804313652c063be8b009afb3d7c7b9489b9136274a3abc0dd0ead3076059848895f303d457c427184de30741384d7b8c0639226bccb1315eb2bd458b4d778f6e2c7459985589aeb2f2c6bf89ff0d7135ce11487629ae3180c3b54d6f88561a0e25286829adb0ffc37c859e83233ce46948f5e831f063c0c881dc883f3cbc20f8f3093c7278c6944d698626069c5b04d67813e1242584cd33000a2c22445ce171c32085c166888a9a2b392468a47a786261e9a68ace53169e397468a46838926123c1c686829acb3a1c1d24d638c06392472e4d6181121c62534c49300fe29a26afc06d04d90a8e05b82a293ab2f0c3f68af71fb63fa435989d4829b05345ee4d5d811202a438c42b18452191415887629ab70e4c38e4d5980fe112a6abcb3316391d9e3b386b49aab2ccc68e497581ee25d26a9c6ed136935467b08f730b723e1a371c6f50dc5353e54c8a9087430e841ed87f91a9b1b6c7824d4b8fe21fe26a4c89911360a7a56dcadb1795351e1a986809a8b2df45b9485b915a216a6a1c8af1a83203c3894d3f929a247a69eca6f026134d67028d349a7708dc456831306012b9e41c880f15cd34d63568d349a731aa44ea4d3781fa23ca4fdc22913f534d630189c901f1278e78d8bcf1e1e3c8c4f147598e6a1d62449c1690531222e4458893056d30ae0b48c2a9a2f0c944968d169a6739a46798e6a9a632afc5484ba386c62e8c14f451d82d21472697c2cd056d34b60bf80729a5705d451b4ce797a617cc5e74c3f92be1ed437981d6809300d402447af8f021b9c3d74b2580ae2c9247ac30f11e91e663cc859e97230c3c51e4a8d8eee2afc5464a378ca62e1c2ac49d9946e339a07cca3701f22e423fccc3f0ff10d4607c8a3706a11f4661f87d08b5730fc2d541b781f206da1d0c0f9146e0e823b6c0f9146e1db2367c0f9146e1b3a356c0f90d591d9e07c8a370ecd1ee607c8a3713b10f9e07c8a3707cd046e07c811a8c0728dc30146b9946e03e435c46cb946e1ee2005ca37001638ec72842f78d960bda2cfc6cb0b3d34a661f8f4e9a4f28dc71c4d25946e38da5cfcc3f1ea10a860548089173d018e2ae82a100c5348e329863f16e10a862b682a09a4305d431f85628093012438b48cd91ce2332019c03b0065347e0b5851c9a3b05d431f85589a371e0c48f43db946e30fc07c8f1b07b52756365879d13a934662f78e529a2f05bc5b080d504e5345673a8e3f0ed531b604c8c6c9a2710bc6214d0d89420ad2080c1011a19344632c86690411343604c8d0d01ba2f2c17982d706e6191c68188a31491343e022834c8edf1dbc1d24d0d81d615344f587e49a0f010c6834d0b96662c52684c511157e122a683c16b1a0b178c0eb4d0382da31c2680c8350c6533fe5948ae3162933f604f806916a933ee28683c282c705e40b1851c97b3281c5ec4cf982ea31c2365cbd3205619c4816450b9cc61b2a27ccbcb0caa29f427c850b119d33de31c8bcf0be60f2c1cd8501081933d641b8951123d33ce16382c3056928de71682371c5d27c65e68e551cc228da3d2cf2f13e23cc22c9c5930f4a0d32611c56118461572678c0930dc920c657b8fda807f13bc01f41b9837220c2675c65f19d533be5a984d699db1ea435a4085816a10c404245eb877227bc5ee85eb081900fe01f83e899d70ab415a809704e9302e2488c0b092533a61be855699cf03e410b8b6d1721339619b80f71155333e2778cce87af2b1446843af81f22f2c6bf89ff07ad0ca61d780f99aaa355c19480f91795338e7248e5d18d133865d88f269217175c4854cdf851e2f7a66ec29919b702d42444cd980ca101266bc44b057a27ba1d7c3af023627fc6c04cd58c9e175c0ba8c770dfa157a669cb530a023212646c5150a3632345e64cd1862608d41d44ccf86fa1f92130c03704c1333633789150a2a2f32279c0b9016e13cc5e64ccb856a0dec25e4a798cde29e2664c78110e5331656784a5198a0ad253dc39b0cde29ea663c49d015a1d22662c6550765330e05b8c5699830e947398e868c6318c43148300997f10b414c4cbd885e32ea62bc48918ae122a255c3130955324e6498b6e8b4f25042d34cbb894a266c24780ad056932e61148a3c996f01a45f04cb582e2163c2ab447182d61562045c469011611c2475c18502c10e9647583a48d6b23ac35a43b191d60ec23e2c8eb0f890d964758364874323ac1d043db91d60f6a659c359094932c632781750aae31842ac4b1991fe2c62657cb9b113a2dba656c865123532ae26384cd0911) (ReplayFast.packedGroup 6 0x35ac19483f70009063e0d88c2a800b063c3b5800483333c6c5e78f0f0d6e3c8c78286db1b15057e0af819881b32f2c06c8ce2878b0f141fa489b8cce226a5a7c5a3190222820a4cb4f1ac90016676894b143e2e7c6cb8d950d4e05240028d329a4f046c1fb4d259e7a31aa3dbc79315c61eda152c32b0549345678286b699c702cc0974ccd9c7e391c3b48ccc96033de47c5421b9c2e086c70c46b78d6e2c0478d87f085c73f9c1714cd79c7e1b3c6768d190f71334e66b82bb13dd324602b8c77889613525cfcdf319da1ee448686af8d5e385a115c1af045526465ab84a890b72e6c4c84803802a003463b472183d61c8230fc92d10b507a60e881e90c3d1e5e0e587968f8b07ac45788028da3149411886d087df1f141f7436586ca0fba3e3c7c50f8d0f961b287c685ef0bdc1f243c585ee0f123e8cb9f0fa132365cf8f6498d72e7c7b1439f873e349a070c0e11a4d0ec674683b09893388c69246718ce22f4a2f5c5eb179d2e8e1db8cd280ef2afc03b4ae7846e32323fec8a50ff908ae1158d8c88831484220483b907631aa387c6990e1d2b3624e866f08561404057839b09291cde504873692bb226457343d792ba0f5a11dc0d9047520961b58c908ff720943fd49059666312221ac523086913962728bd290db14dc4364849941a24123d4c42d10910e961d28d14806706cc01946b58f521ad23bdcbcb14de289238ecbcd0ea62b321c3c3870e3908e63bd8239174508b6048822c814b02946b047b98f721ad24eac7651f16275249dce730edd0e9649d8ce286a30d441d24cb9862632e26acc77d0f020a7a69fcabf1a9d34c603e826a9a5308a467249118c7e2442686c6030ed1341e3b5888b0c05336e19b824111551ea63b685ef0f5131a654c8a8e983f12841694607957e181a5f8c69717e1304e54e87771a612fc61208ce486c30d841fd41db83ba2fc40ed4b5598263492580cf3b1a51294e32a89208e1b2d5c38649d9863206bc68349a3907a34fa49dc6b11ce506660cc8bdc922f28dc3f5485196aa124a3e0cb2d1276297a37cc319034e183c495459f8736356228cc73d0926268c288851887ff365c0a48d9485c70b8c1ff82f70df20f942cf83aa8893143c224479783ca2c020a6c561183e156a019c0f3006504b605c84730259052e6ca814b02991e56167892e868b0d145e546b18dae39520cec19d0d6915d635383a08adb2d5c180456b873a302a14ac28f052a1f04358456598d22f32173c3f11fb50a76187830a833b35c43d4418f9ad637cc6cd8603000a2762044c6470811018e0c7806305de018c3c9818f0aca2c4c5798bd314a602240ce8bcd0cde06bc17381b307022904611856d053a02d45ab885111fe2f3a031c089179a08a45e9818f14a602245e681750f2615945898af30cde0c4c0318b33162d110634b84408acb20f40c744f79e46362a0cec7930aba15ac3ca8797033a20f46bb419d86a62c4c58e89171666367a0c7c793031e06745e98a4116262b8c658419d97a602240c78793033a2bcc589419d979a08a4189866f0f262c4c571817500c62ccc58b418f81122f344208d7904520c4c5e98a3d033a0cac6c78d9106021a2c0ba818f11d620fc3378cdb01122f3442083131af208a45e98a3d033a0cac6c78d9106021a2c0ba818f11d619bc57985750aca148c33f8b330aae075c3228bdd09ee33740148025099a2f3c27b899702be102a66dcd3d00c62f74599867f06a60b245e784f70cde0e6c47f8cdb16be26fc2668c0b00fe34326c8cbcd045223ac07d80fd16a621941c084d310a1363e3c98ae30f6d35e662e8d89179612ae19b84aa9aef329c58b8b331a39355e479830a81131e4c04481751af2193a044c83d011135560ba85e10c96156269ec6450b16156a666cd150bde39ca60ecd3d1795294e3c98ae3107a2c4a33cc037053115ee37981de8ad72ca42ae87950f2e19e458e455d95322a1a044c79317a60224420857b183a33340d781b3070205d4420879314822c4c2ae8d8f14a615ac5e5861516ae214447f8bce999b21043c98c8b162530763c9808910822bcc58946158a0a30722bdcb2915c62c6a2b4c42b06621d22044cbcf17a602246aa857b062633341808233046223fc6d08d57046a16740ba82b90a020e6c0c7819d0f2618545778a5306a615a45e5873509e623d402b8cb1025e122c2f0817b12062f74322855a9aaf02241898ccd060208d46004d5581120c4c6668301046a15ec3c9817519161852682c0431a093336044857b0f2605d46c480f717962f4c52984410c291c5e2158331092500d601a8b8d0e2d15ee5e9857b0a4230022bdc1750a4215ea5fec15302a12eae1e689d094a728ec51bcaef0a2a1d641a9461597fa35da2bdc79315e6355c6c8451d86a6131e1a48b128337084c5ee408997a636946aa8175011213340cd84cd0f262ccc6458b1c833728dc64587ea811335546008bd31b4a066c3c9857b182e1a2c26384d110a202245e98851180205d4189851d0f262ccc58b8b1d15de20fc1a485150eb1147651b8da70fd621045ab8af115de0b244ca8bab06a502265e5808902ea2f4c0d980491b56156c32740899b42147442081af05ca2d5c5298aff0166363c30a808907f915ee6aa817517a636942bd87931666322c58e457b946e322c3f545698ad23334329855a8a3b)))) (q (q (ReplayFast.packedGroup 6 0x22ea335c6530cd6318467447b38f660c9461f4e219042076a1fcc3f907962f3a60dc83b183537662528c0a92cf157c4b381dc93f31b0c5b943f989a2134c4fc83f9179e0f1c1e68b5712f1306e26d8c9e95bf0f1c1e688f9078e23fc5ab88ea8a372cc44158b1689972b8c6f743f99c4220f44fc84c509962f4c3378bcf078e2d7c1cd88ff18360b2c0c2879307f2248458b8b1316662cc45778adf02d637644a8860714d2247c41d851a9bb32f2c05b888e983723fc1e6881310ca2f4a48fc91f064a2d5c52249f9979e27e42658bd30cde02d426284d30736376460d84889bb3132c2628e2117a60e6c5e9866f16be02d46ec84a493f327e47118bce93f3131426884cb09a602d400a800d17a619bc24489f90c0e2f2a711c39b17a5388641e84c50996134c2938793179e2f4c1e6886518c219bc1cd80b50afe122424a817f094a306e05a860717960cdc60d405f881a017c2014e1f979602dc60d4e1d82e609ca650cb8119412c6e3c98b1a9c3701446294e1588962fee5e7840b17f61032404c177100a09ca3ffc8090ffe0fd2709c06503bd196e32783730cb52ece1a98bd305722eca69ccfe7203234e2613cbd30e2a309c2c14bf58bb22fd2637c37b029930a60ba864f185233e2157c2af18dd354628f82b50caa0dec6a84967948a259a5fec37d103d05461e58bce829f05445fe814f0ca938465e5850900b629f2707c51f119e13d2343c6870d41382e28f8699079636ea637c09704d526de63789b68eff0d8c3bf4e0996ea1a743298cca9c0f0dcc2ad4d53856e18e46a9446d812e12742364e03811e2bfa700cbcf0bfa016c6278c589bff14442808a849bfb284c6fdcbd719522842122c08f048904a65e5850f02510da61ca83689bf32bcc61e4df7979e14041bb49079066241a3eccf790fb21d943f687f705ee1e643598fe91fb62bdc5e185b91f15197e11483130cbd37d600b801108b6199c24441ef83de07d431c4df18a2214145444def965219fa61ecc3d0af937b611a864114e5252e3b6894b19d9274e45889d2904b209414c4db597a636d415a44bd97a60e6c4e24379856a0de425e4deb813a02642614de9940e0dec6e04271856a112c1c78bf88143025c050827098c7106c6314de789320e344cf470b940e1c2a6f2c5d708e1196e0ba865a989f313c2024de3965226ca247c09f00f6123a44cc8991a8137860dd8bbe95d32ba423540a181422ba404149139c8e27c4731891293230c644c84ddf803e006405684a5091d359e5e580ad1ace2f82041c0a1010611aa6eec49d015a04d406b4ddb80ba0dda6ecc66f092934b632a82b5055a34b26ebcb33166207726eacbcf0736140462c80b311fd374e2808dd1873601fa4acc64512b11ae66438614874b0ca43758e0d1b3a392435c83a506a1373e5958b149b9b2f2c28480f711b51ac636786b08f7339543dc4dcb811a2aba485c51f0caa242a629cbcf080a314c2054dc989b62dc23e4c0b90f92049a5e4c3251791371e192817503ad37164568b6e9b8710cc215873a8c0f2a8c50986069b8310cc24c8ad09b7f12945684a0b8466282a4e1c321138536f65e988650c1925162f089449a331a2c3498bdc93f30cdc47c88aa86672f2c32a88cf009e0ccc0a283668edf0c5411489f886a30ca43758e0d1b3a0fdc3018ccd1c7e1b3c1a88d190edd36ee2eb89ce8d7f006400d801d0d7d36e60dc85db0b9936de4b2838f080936d632a838f0e291eb655686f10f593646280805300b20e045344cfb82e6163c2ad4cd38a1e0dda63cc73518f12abe0ba8aae92cb10a44b2440782e60b0c1354123880e048c2014815812620524afc43f1b21107e2d587d288231cd44af42c18822105c160433f855a1084631432d865a0cfa160c2c119a5089646c872a8333362c0cc841f044a34cc676466d8cda33ea607c92d181d2f5e4568bd693d3070434c85cc93ab3c344f48f2918d61f347bb87d10fb227526d9c0d304d52566160826a858b2f4c7eb854f12b10b0616282c1056903365e98663019904ee09d82d29b5f05f410246619b5e0ad20a0c66119f5047e08f8141081d317e5e5813518bd36c65e9817d0b1e24826d7c11f02822fe259dc053082e2cea26bc50109ad33ce73983b098cf23dc6338cf29b5b2bcc58946ed8dda1f743d84dab96a20ad26d3c7530e4d369600d8019003a24aa6d0cf3d0fa1335e67686d719ad1db666b876d0dae33b26cfc5d71b1f0c4c6c74af595ea2c4a6cdc32506321cfc3d74d91878e356a6c7c17503b936364868ce7943e1aba5cec21300e528b626e88ce92af175c0ba8a2c81030cec04088aa8bff281c2ff8bd289ef2f3c78d86db09ed1ade4a6883d19c5002655e8b9d12ae00222ffcd8d179a339c2ff8be7163a2ccc35b8cb09b1b17cc5e74d7996662c7658e8b17107e0d4a4e0c3211381237e59b88de99cf339c0314d7791e630326b0c31311e60c1a002cbcb1b0200126a8c5d702ea193c2b145a381661d221d5c7470b450bde17b83aa99c724a468d4c81979a253444b87b68297052c6cb46b18ede1ac41a84c2b84260ad25d0cf8707f52e7e19a8cb8969f35441fd494b92961a9a59ac0df17411e565e28f268d831e5443e4245848a1b0246fcb350a2d1ede5e6880d11ce2d3a35bcce70f6d0fd641b88de836332042d140059ca62f3471f8e051be6) (q (ReplayFast.packedGroup 6 0x178c0b34239894a2ba20b3c84f108e1294020887e82232ab4264410989b62aaa027c04f0222134c17c82f30a9a0b5c55186090c0a0d8c5248cf90c9e37ac04b876302ea097413f8a450bae2c5457887dc809f2f2c08884d317a60bf41798aa90866013c23f863c809f044426980dd1552153453a8ca308663dac2888aa31ad61e1437580e100163e4c5e982f905e60b5c80c8b050c1218141b18cc702ce38fc67c864f1c9637ac3dd8df316aa1d8c0ba891304ba08e416b82f90222134c2a6816705e633e46f581750c9e1d8c12e8bd3155229d465184330a22331c55186090c0a0d8c077802f0eb6180414c895302120414174804f041621fc66c42e982ea193c32b8d5119fd08e670283f704fe33a4522860307b2175c6668f05162a0ec43e38af104721f746c042399be62f4c2a78fd719d20ffc522835107b2175c5e28f051fde33fc11c42958c7a11fa13fc1750c9e2a8c5e9865514ce0a5467f85bb0b6609fc6a8429598de008c2bd427f991e25aa11ccfc913a9059e5e9811109a62aa42a68a75194610cc28880ef005e0be417989290f660a640848a790d6e2f32088c64f0221050e2ea89cc8253059c53641118b2a2f2c07b8129028603744968bcf05e60ba42a682d714ea2a8c55486f1160e130c304825f0c0a328c219828f013a356c67c8b971146217c165827f052a08e456a85450fde0444609865d17a5050e07b837f06fa0dcc5cb8aa315522cc4165858109b504a65e78595179603dc06e82f905e60ba42a682d7121e0dfc1be837306f62e5c5518aa9059605ac30484db0dce1dfc3518de300ba2ccc4b38b51015a24a40a18128921f2f3c2ca8bcb01ee0bf417c854d12b62e5c165850f15462aa4304860509b60d8c3bf805d121e2ccc2eb8b170f260dd45e9490f88e22ca467f8ae3121e2c7a4adcbcf165d1ece4758c13179916562ca8bce8e3b194c31e87288b2b20f438e87b317a60b2c52482d705e60be467c809d0c9e1d8c0ba825d1c1616541318bcd1476274c14f47b39b762d4a38ec71d14920b5c17982f90a9a347c5e982cb19f202740c28bcd13a61f7238eca4905ae0bcc67c809d02ea256c32788030ec61c7417c8aa304ba370c3028bb30f651f765518a3b16811f6680c87d884bb025c3278b3316622ca44b3837b04b91efe67c864f02ea025c5228e3a8e3b1c7459982f905e60b5c5248cf90c9e05d404b876317a62cc46eb8b29148a0354523471d85f20bcc3df8dbb16a61c743ee867105f20bcc6dd8b531a3e05ac524864f0ec6032c5e9842b0a020be416b8595132e2f34252861f17191f7617c82f30f7e36ec5a98d1f031205ac28087dd05ae2544524864f0ec62f4c2ca8bcd0c3e22b45c687c10e551c760b58d1f1526062438e818517a51c765e688ad0e3936ee1b9895e90ef10ac43b47bf85fa15345e98a7515461efc30486050efe0d8c1a98dbb1629299e2f1837d19f2193c0ba80970caa158a487c7930b99165617c82f3086a16545a9436d86da0e1a1c4c36d07111ece17c854d14ce1ecc48785d716292e365c684d500d6384a52cc653122915ee5a88273029a0ad41bf80d50af626ca2cdcb5112cd16560b68a58827304e42ca859b14dd39a61cd8bd295f70ad4410803d15f5399e64c89b49a03198c6804e6583122b82731c8cb1a81119e329837d08cd397e3378a4a93ab3d5c2dc89d49cb726545444bf589e22fd272ccbd30be614cc3ae4ba5885e129424a445b974a0a6422d8c8386e2356a23fc66308fd208e1898822912b060c27247ad912a24dc39f8c830f591ec615c88f28287050c55187b093bf08d44ef4b7f915a2dfa350ca1b143a0d0c58a4141837a06b436f8140863b0c743504e3d95c638f272bc4e31445394619d894d0605393e1238d1e9c8b198c217899a9c8710bc5b84e4181721c9271ecb890e5138ee30b8c6e9c732c8c46c4e37809e04c26dcc3c11b7127a61e089e88a27144c37d4d578626355a2fcc7070bf138d65e7850f073631624b5cbd30a3e25aa2c9c6ff0b2538ce5e986650a422d7a4f6c9ed056910265ab84089c6310ac2364e2b846e38aa717c31511e60c223eccf5f0fb138b65bd8b74933310ac4cc4e2b8c5e2dba3b7c23711461d0a3abc76f185e1d5a34ecae30d3938a62908c6e9c4f0e6c287849498df0ad432a8c6e9c4b0d4c4834df78cde33726f0c15702ba155a4ddc5d70c2d26de4db89ba8e870c844ad404b80960a62397c72f0e861bda409cbd30736204a0a8c1511bed122e1cd848a9bbf007c00c8433094a2b4a618cc75188a33ea609c8ad134527f63c985f3184125f62f7890d179918fe31f82350ec51ac614f86ff111918b634a862c873f0e7c70b80e106aa37cc6188e1886a31ac41a848e193fa304a1f3c8e112f90e961f383a49bbb00446f04dc1940e370268bc9291a2d06660cc8bce9b372a646cd4d3f93fa34fa42dca1310b529264518a488eff072c3bf4dc7942610cc6ef4bc992522f22669c3cb19fd32964968dc69677334c5e7489796762f3a35bc8970d6d1ca65ba8ca516e110f63948bcc848b10f41224369876a0da2633c0951bb9274e50e89d283632f340d8872a8f930cec3e440e9879a03a23e0c8fb18cd036e1e780da8e432e143e041d183a21c820f4ca1b03d1388e04b8ae899d3007400c8216987f008c00f8216891719bc24548bb943a) (ReplayFast.packedGroup 6 0x308a194c3291b3a312461983f685ff03dc19e82fe86f3184c1bc4d499ae224ea403cd0d1982201c2f78d489c2b138c40f4e13979635fc4ff86ac9c07083c6ce438d8a0200741c686029beb2ae454a8a90973f069c5cf4deb88562692613cbd30be6309a253cbcf0e0e38d2250c8210942129c10444498cc60e6c2244d35885e34d2631c39b0a1e19d219fc33f084a0ab219fcc63067d359640089f08ceb2f3c3838675053134d6332822f1a690e1602d83849a93394c6b846c9979a25343644d0b8de22a8c4da4c458abe31142ad4ca5979a39542f78c8d9cba33ca3fcc7f917a531ae5038c688d97046c7068c49160e37cc69343658d960d920dbc11b036d2f1679f8c6a97633cfc64647d19e7e1f423e6cbc50f992bee5e28f2893db2ec43e648eb97623ca21d8ce750761201e73a8d64873f0e7c726400b873e002a070c0e11c9520060708e4c8ed3038400540f981f21da23b5c0f90ed51b3607c8e4886530ca436646eb86521baa3adc201100d1cf6605873c8c23138c30846b1834e2bea22dc9ed179d07c65ab88ea83db352440041bd837a1d6a0cfc1f103d905060cf8140874b0eec22d420d841a1ac21a8c3a506a131362eb8c4c8cf719ec5e94b0994262c225a0c3cb19490a9e5e680b7054d20165098b408a5b0edc68543398d320ce2094c52d038604a2388c8050e21015600f805483b31e240ec45979426165a233cb8b08cd320e1da8c82852b10bc14a4ddf8f0629d22cacae30b29144e1a0851297eb14c47274327864e2fd257cc4311c0506965098dde82c306940b0422d81e208b2440c44315f11a1e5078686839f2bb40e7485595e638aa403c881100e21526f1ca951511377655184db0e7537665e783b706e92ba64d7867e86cb1eec57483649b7f20ac5988b149b772f3472a85ef0f79369e16483528237046c37547f9830e30623d9cbcd1ca61b5c3d9441985960eea0d4c42d035101c620c840c805701c401545e7929a179a3f8c20903b505860c181608f731fe43b687f08d9f1b3c3dc4d6f95461e0c027422d887208b266bc5d7037217323dcccd70f712ac604c8ab09ad3062468f48a589322b721a2cbcb00b60d123a7c8a50e9d317e5e580dd066e317a6adc42f1b7d25067b589408cf7198c33d4d4d86a612ca40dc0451035351604c8c7089172f2c05b850f0b6e027c2454801853e20047314d358c8218ce34a85330c65342e2738b34878717ec1e14bfd89de2ff23acc5fd06e91aee5e68955101e1aea343c8b10eb1096e0478a028123024412d448d81521232191c64d064613843434d05805e135a66cc5330d2a333257cc01500262be21aecbd302fe163c1ae48eb91f223ac14c4ccd846a1532604c699181132f65e98bd5138d32de5cd851516dd329634c821e930f261c3da4ca381de08b247bc79300ba0dd2159c8f705662f322a6c42f0a99323e78d8bcf0f9a1f3c6a68bb098cb04dc028813298b3191c14c8707006e3772615c41d18c50dd65e7850106e930460d38974981f04dc01e810e98070dfc4d9475f91e61d7a54fcbfd0fca0dfc54f4bdb9736369a5e8c3530cfd2d6e5ca8d4489a72f3c28484d296ab04d46324b4d907e26725a0c4330932302a584c433092212721c9cbcf07262c2239ec4910e7a2cbe05c86710d912c261e48402960f381438087fe95d3244c6d1456d862615b214ec32f05391cbe551860483b32874397407982de034413940558032008403c4031806201540ec4ad5894a388c15a4aa79a6a1daa549c92512622f7a536ccb7081d299e67e840e94bf2ccc2d9867e821729a438a41058216041454b4a4b97a60e3c2c68c26945b284c2198a7a8f9b1f3478d8f269453198c65e4a0995461e0c304860517a1275628780b7072637d21fbc32907ed26062a5855103b5256e09a80ad02652466011801d1b7d1b4e73386d28acb15946b241ed83da2d323ffce0d1b3910461988ad085472a743be841083d70a8c5e641cf839e07940f588b30ffd243e29281288e33023c38c45998042008c00e863d1c511466249848d0b321cf428c8bca8b3314442cc8bcc90bf14844b14339836a03dc69d870f17990cae195833917b9211e2748a2c90132f2c2828b5a8fdf1bc45ed41438772050a3eec80f0e491ece7308e768f0b017c534477f87fe2c223b1c7791552328c53a471b901a1c6a015cbcf0a6e2f54383802b06ed1d6e24c8aa118551c460bb8c031011186627d84971815184655286091cb5180e2158dd88c031ccc4e945bb9262297a2cbc0af1bbd165659585968b0b2ca458f457b8cba292a2a6c6630b0906a61c981a88a8b28243ac452780a6082c10240d181a203540ee44d3979e0e5462c44c9930226da1c3c05108090dae1b5838689872bcc2d68d0a85e7008c00f816f104235a216bc65316a104365938931154e2e04388406f979e3c6c49787ce809f2a246518a86805f013c086891917a6147c291852516a622cc2938793005e043445182f305ae01bc67c402f90ca00bc15c802b1822276c30843d982ea291217ec5011add0be65e783b71c290ba63388618821b043407e804f01f621945e9410d809e04345e580f301de21945e9427f9066303a086c04f15e60be4179854d05ae2f4c28f8aa30c0a18241b18b15166615345248a2919f23294037802710c900be086802f053109760ba8d0482cf))) (q (q (ReplayFast.packedGroup 6 0x23721f8c0890c3a2f4c5e785fd0eba0334331834f068a30ec25a8319034e0c240f18da51302356a044cbd3068a069c1f8862f0a7614e404448dd9b4a393453443f197a608d42a642e390623fa435987d514c61d947e583f11fb20b8a316c0e7079e2f022a5c9490e4512d611a8bd3052a1a5c25a8b6b191512d65e98663046a18b46df44af8b12233c19884fb08420b4a254c54b1ab50e5e7f786b284771ddc53a41f78f1a2a120f9cc4b06a504e61a28bcb067a037409c8315095104e65e581f3047606fc342868d17a6198c41a813883e70d145e5833d01ba12ba09ccbd317960cf406e81bb072e237409c81f303ee15f2258c4b1096a2f72615c7651b250de62f1837893f320846d782b489fb13f44fc4add95e6148450849a592a62692107c7ed185506de10781b68feb2f4c32a84050b0605f415a8cfd15b90f163fa83c48fe720c43f94d9384a21fb45e18c2b8fee20c417b87f39fd21fca5e2c25115ef1d945e188bb8fda20c41e2c7f71fd20f143f9c6b30f310fc61f887f28faf2bdc3f947bd9eee1f5a3b4c7690f79002e00587bc8f771da43dd47f7a0321fda3ced0190f391e6680c8798850b2a141428a868def027437b410b82162f4a42dc77716091d6e0078d928df7088c3ad45f18be21bea1d5c89d10b50e361d58bcc867f1df445d41c798560cfa0dec023071906860e381bc8287147c0a1414183420502335cb890cd5174e34485d2951b2f145e545d9879e2a3207cc6cd01f10c8e2ec832283b3229c0ec41a9876a06a25fac1af17e93a167428bce8d9b0ca43664961887225824f4c51f0bea27a2743c4871c41021e04382989c432f4c2fe8e869b3b0dec71041b7836e367268ac5e31a2904e609c8130991b2f3472986d719193a9e3b5893a8ba7174c32484f106391bee33486fa9d4b0dfc2ad495b8a1e016c4ad438581660e12504c94d14110eb61d6829493d317544f44805872220126ddc00b1b753a8e20d82b482170ad41c8810a9d43060c1a74e9f8166315a748c38517952a5655c8a951511205e7b588168227144428081129c9b144453a47679afe1d9a710c5470a7e3882642c501076e321240bc8170fd23dda5d8cf6b0fa616e23f4ce4d17611e966cb87e91b291db67298bcd13c6362c3d2876d04023a42569c53b02c51b662ee8a6e81e303c436c40af815e12745694e9d817227721a2cbcf1d3a00bc524834492c71a5c4b14063944e018a44acbd30a4a2252025c8ff00953a7635b8bcc9c8710cc7214e9b8f520a626f1c61510c937665e785fd1bb1296655c8de292330dec4cd8a5912313a660118021125d3a5e101822310f93a5600c801b125d3a4e4518e3c9d232db436043ab91d20eaa627cbcf0a22313c4ed47598eb22f3a706c4db150d258e2908962947f2e2c5008a3e9a1b3434055410382060cc2701ce0d1c053a3e32185569cf3395473c8bcc9d1b3a2c36b8cf29d1735ec6524e839796142447f80f11d05258e21b863d12c53a266c58bb09d0701d409347a59b16278c3d28e829d0f36c46da485b9712216a234c4ef011e11a2742c79513cd393e7868e4e9cf335ec73c47f997a619bc3fc4333859e24ba0a3cbcb0caa051c1994e838d4e1db2727cafb1c9d096e12d82989c031a6468245318782137c40e44718a6211c24a0cbcf0736143c70043fb92820fea234c37d0c7a11a2740c02f1cfd270e57988410b8e2c4a0dcc2990372270a739c7930be639ca73ecb330bae19fa619c655186538ae70286cb0d5a38aa73dca0716f12f167028d7f1ad627fc3568754833b2f3472a85ef0339279e69289e7178939e672e80ab8bde330204dcbcb179a02ac04d4d1586fa0fa227bc4f71a2939de2668a7a999731d4665477181321dc224ac4a50856125273acbd30bea25aa631cbcf0be6318a262c511098a2a12739c83d162512fe55284bf150d39c63d98e3f122523ae78688ea8137026c2db4e6f97960cf46394e6d8eee2cf2316c42f0c5939ae1248a388db302cc36c446789de119a65fc431197d36ce0768db29ccf1dac6b88b6d0d5d029607782330149113e1848c2f06090e2e14c844f07151d565e58d7f0eaa38aa0d5c1ab0bb61cb26e8c6631ba124be4978bce942f285c50847d19c9a1f42731cbd30b1e398a583c329160e37ca731c17f0afd330e1cd866f0a1e330a35ec29910ca05b435e4e6186f632c2365ce050d95393e5e28e4d9e363c8a628c3a318a210121ecc31307b1392e5e580b706b138de5e58057073134260da83130615309e378882914db044414f481397a60e6c2f988130a3e309c684865514da382c71b4a6d9796143c02880b714d938de4098bd30a3e0e6c68485f3184e19543bb8aa300be14445444a8d838a26fa409cbd30a3e0e6c68485f3184e195440983c90e0e0f2c05a8e37151a14447244a8d97a619bc1cd85f30a3e204c6138d090caa0f241e58707016a38dc05a8aa3151939263bb8aa315112a3662b8a13151938de5e5850f066e2e5c1ac4e2b9af627243664d09815e00645e985f30a3e204c337839b06ba14ac2528e2b17a62b3428f866f07360d7400c84a5015e34240d28b489c572f2c2878495086219d2294c6950a521732209cbcf082613ec2064e298a822f2a269cbcf002e005447f84d29c47193c216837315a233ec2524d37979604dc71b4c49947a34dc2ce4c338a3e) (ReplayFast.packedGroup 6 0x147c32786ad16da0ffc2eb8cca8a870d4c65b44839ad6120c6b8453181ea387a286ccf3143e14321a8c42b0d3214c2101ce3f1ad608947238e5d06a20804101897d0a850d4671f82251c8e397470283f70d5e399c1a845438d4e3a9a1a8c3510efe24ea286ccf3076224343578d70895b2f342f78e551c7e35ac0ce8ced090723bc3b58e6704061a9a240cd7113921daa21cce3f1c0a24ec673835080f306d4189864f0bae01e40da831302ea0f645a88d5083db284c65b8515195207b207cc25b087234344e480f888cf17442b443a986260ea221cc0ab04b5009e32785d702ea196c0da831310060f640eb80270dfa335447985590dba2d44567441d887202421c5c7d507150fb67c9862e872338fc676877f0d9d0e2e1ef8ba11175079e7868f6b1762205c2dc8cd91ee61d945e181e6863f2dac645425b9ca639745e68cc11b1a201a112c6eb160d08261c882b4840b284c65741ed94262e6c5b940e9973603a20f3c83114c6079a044cbcf0ff202220f3cfe91f963f645e041a58b5618ba074ca0116e502265e78bd301122f340748bb7113a069460c817d09662bcc5778af10c1e1aa439b89951a9a044c42d82b917a630640be8af3073618340c185fd0702364403f86f90dd22a646288dd912ca23220edcb3106862c520d2c089179a03a444e867117b103a65e780e9003e008435481a515de0064578899515c62f4c579831903ce10cc26d8939057218445f9807d02ea388c0ed41e781d2007c5e7802103ce1aa20edc8f304ed06965e780e9003e00843548bd303da14ac0d28bcf17a60e6c2fe81ed0a3e12142e985d701d2006400f80951cae0084354849d179a227418c81a70ce219a44448c8705d2344c50d846715a22b6449c837f09d608240ed837f17a6147c2eb8319034e2cc42c08d8309b6078425685511cc9076e4c0887f03b6225457080371b0605dc5458189161a1c4c0548bf31cb5069660c818303ce316405481a483db02245e680e9003e277c5e780210d522f4c1cd889d040a02245e680e9003e277c5e780210d5212745e9839b0bfa0c6424281ed179e2f4c1cd85fd090a2f340748019012a127444e8319034e19c4334888905d2344c50e8a1b134a2b4456c88d709e213ac1bf8209130221fc48d8d8283db18342c481e7086624e424987411b0e13c4275850d041207b446742058032007c04a8e57093a069c0f38433143a286c49c88d709e213ac10286590cd20ba41048ad10a7e151c0ed42058a82124a0f6c32d06b5079e00c801f012a395c551873a81d303a40f681e716c6322a0f3cbcf03da08145e98671183205f40c1839b179a227418c81a7003a183c662851f0836079c28f8499073610cc50e8a1b1bd2262446b86430c9214f42a1850d0fe1079e42c88a5197e00dc6df81e710fd08165e98bcf03da19c460c817d031203a45e6889d0632069c49584ad0d5220a46ee41ed979a022434e825b179e2f4c1cd85fd113a0c640d381ed15e62bbc5788953090a081400e860f18de331433486490ca2106c2198a1d09b6082420e882912122682102cbcf17a617f40f68af312a603a418c81a712560ad4354803d040a175c3168b4b02d62a2c4148da6840b2bc4577899514b20c7c5e6889d12aa0f5c28d8869167e08920f6cbcf01122f3444e8319034e324c6208a1d143637a441081ed17a6006c0be8e75071507b649586a9105207b2074cbcf17a602245e6889d0632069c07584e301d2382c2158205085614045e9843501d2138c1cd85fd0ce2262460c8499030605f414c82b5011e00f402983ed021d081634e820515e621945ba8c930592023c2418a1b11ae36721f6c06918a108165e985fd12a608121c5c1711bae19fa12dcbcf17a602245e6889d1c7a2e6c61588d315e62bbc578820514261d74240420597a60e6c1c5820507da014c662420b97960cf4708420597a610d407484e30bfa0c640d38c5104b6082c01e8421084a01a45d7808f0532060c0b58583040a2d2c2c585e10659096e5e98655056a31bc2c1815b0ca2060c219825a91a717f45e6801b0046068c47688d300b62f2c3a9843c91a72f340d389f911a610f2615c08913be2f325ffc9f9004631ba5e0c7d71a7119163228d188ae315c4542ca3b06a518be7b585b90c5d140e5cd8503192527662a18dea91773f5c5e98fc90a9e22ea46ec05d1a1d00fe20b803e8f3b28ec6ee441d97a617f45e5833d083912065e985fd12a62f2c35480dd067a183c46e84811d211aa65e580dd08e639ba162cfcb1fd20b143ce86a90f320bda1e2cfef07890e2e5e985fd12a60e6c28084e313b2017c3ac8655056a395c02c889506f6023c1c544b58faa362c3b284b493bf2e6c4a4444597a611141c089151d4112d63f68f5f0fee2c0425a4391872233124ecc42b1271256e598867e9293284c64947f59e1a2ec440b8af6883b2f4c1cd848512a62f2c06e850f12b6016c69b8c73080a042c15a87f5083a19a43248a6e91bb1c145e6889d17a62f2c06e895b1a6e3a4474388dc923319c444348dd979634dc48c82b48fe7265469f475d932a2ffa317c7d3185514e65d083df117512d617b8bc30fe50d161ef820e82731e6417b4089868a04e40448a0713be31721f8c9d9074902265e9852101121a5c5e98663085e12d418c81a702722f3c2fe839b019a1d741f8879117fe)) (q (ReplayFast.packedGroup 6 0x9fc6df8b310de22bcc5788b171a1626cc3c9837f19f60abc5e58687184d0abe1cd8cc712ca0e1c662427f886a321407b80fb01fa2f2c35e86870d1e2ccc5e841a59b2e36545b687e70d8106764b488f7168d045601a87011e363dac7f78bcf1c7e35ac1128e470dd6038448987bb1c0a2f3465283ef191e1e543248bd30b72330c5e58d7f13fe1ab41148295034a2f4c5e68035179e330c5e58229052a38146b58d7f13fe1ab43758e3f01c2089448987bb1c8e32941f78c8f1e361e54324866f0a9e1c047f78fc91fae09fc73f819d13c63c3c3f485391f262f9422f8114834b3d5c742825104fe39fc0ce89e31ebe3dcc1c54115862630a2089cc8b1b7d00d678d8fef1f922f3c6b586eb1c7e038411289131c0a37cc1fb81131cfe0d946d18c8f0f2a192408a8bd30a9e3f5c01a8f93034a2f3c7028d6b1be60fdc08986eb1c7e038411289131cfe368c1b28c8f1e361e54324811517a600d47c987411fae3c14327854f07363fbc7e48a0712e231746458127000a39f44f18cb10fea114c36e41a59eae3a14170862e806b1d0478d8f051e1a3c8c2dc8e7f1ed63fbc71f84410cba394c0d284350626193c4018b571892281c157864f100610d45ab842b07360c4c0ba823111e60b7447f803509ae183c230845508c639f42ff8be904d62bcc31b807d18dd0abe67c8301060e11946038bcb196228dc73e41a59eae3a14128838b1ee618447af406d80da122208acbcf1ad61bac71f80e1044a044c73f83651226368c6478f1b0f2a19247028df307ee2f345e98cc30cba35fc7c984ad13c61b3a089cbd305c235ac3758e3f01c2089448987bb055e2f4c3a08f050f8e391c5e78e051be60fdc36d86f91546153c1cd8fd70f06304c740883d1e363fbc7e481131eae06945e7883d0db63a04157878318262f4c6b586eb1c7e03843dd82251226391c7028df307ee1be40898f571e361d047828f0d1e461f1c32788030b7224c449288ad02ea3dac7f785010cba10ac21a8e5316ae39742868c8f1d0a16ac128838b1ee63d7c4f18d8b1e5e3cc474c8e951d2e27d4699888b0a2e04543c18c131262249437c8f2f1e6227d428b842b115a253450d8a1d14fe234454984af15e20d4c60d82b9179623cc14c8cc7121e24ba257c94d107a2c4c33f8b75134e0a4c395880f10ce223208acdc516e62bcc08a86c10caa099448d861b0d460d4a0d2cf93151214440938e531cba14346478e8503490b8611a8294824f193c3378d73050e315a08acb6d198e1d9a089c64f10060e6c189878302ea27ac089875d085610d45e58b570dd22bcc08a8bcb085608c417088f311fe015c5d981270e6a13ca08ac26d06160a743df846508be118c1a085e1029a2fa42a48115095d1ba65038c4d1b8a32c4316c45913110abe18981751e362f3c71f8d6b044a391c37580e112261eec5e68ca504520fbc64787950c5a2f4c3a08f051e1a3c8c32782af0cbe19744978f931b161b3a36dcbd30db60c4c7028d6b1be60fdc78d8e3f0dd205d411487411e0a3c347918d8b1d323a5467546e99ca6193c4298f051e1a3c8c30846db8db62f4c3c188ad18262f3c6b586eb1c7e038411283651226368c6478f1b0f2a19247028df31ed63fbc7e486e917a63c6c3678f930cb91ba672986e91f2614042208737179e00bc64247379e0a1be47868bb10fd2205c1ef88bb169e16e4215838b1ee63d7c7ab8a0717da2d6c3868bcb1b0200146638d4b125e3a5c1678c3f17ee1cda3aec8ad0f06281c5f68b5b0e191d0632788528e6f1a9c1ed470d8f062b146fa8a928df320f45918b3f162d1ba65e9854f1fae1e547f78fc90c9e214c78287f5085e1b7611a847e8db738146b58df307ee2f3c5e68bd30db6278c2568d7f19851b6e5e98bcf179a35ac3758e3f01c208941b289131b46323c78d87950c921b3c7c9865c8d9f2f4c2a78fd70f2a3fbc7e4864f10a63c143fa842f10bd1aa66928bc484b738fc1128e471c0a37cc1fb825a8c2306643088d8a8cbb0c4c0ba866f0a02193c21a865f10060bf456f8b57171919266d087d10db62792316cda11d323a54675427f92a209fc45a8a3b1c49188e71f8e991d2a3a5c699888b1a9115ee3438d46891708a431141fd9c7e35ac1fb8d7103f90e866a58e991d2a3a5c4458d330742365c6ca8b6d0fce1b02092cbcb01ee160c19b8e3717a619bc092848b0a4a061452942ad8bc60ab221ccbcb0a1e0e6c5e682290cde29e419b80b7088638dc2bd42039c7e36047298e051ad637cc1fb85d1179608947238e5d179a24ec101890d0f4a10e2241ca3b10920a7a101ce3f1be638146b583f7090608947238e5d1276287c10145d19ae22724241458b9c7e35ac1128e471ca6397470285d0876338fc6b582251c8e397437580e1122633cc1d8858b154d188e189870c8c233a6474b8d068c1f1184658460d9b02201c07c8d971b2a2db43f386ae85c735f417145399ed6205c3de8af6854b2f3411482a48a6332c42328cf8891f2f34114866f0b0607ac31143fd979a02dc32e8530855b08c411983bd0f4e0a62154cf730a7104965e58337045219bc2828c890b0602dc1c0848f024a0ab4154817f07f9174612d86ad1982162e3d2877e87173f241c5458397960cdc07b8e1e8723190411a8d00868b205c5a7834483fb252c0fe8390858b3f242a782c48a8f) (ReplayFast.packedGroup 6 0x22c0fe41e783e22b7c0f341999ad61bac71f80e1044a244c3dd87c7179a36045e58e530762323c2d58f1b19c2391c72e8bcf07ba06620fec64f166220ac3788aa31b7e2c5c2878d0b13662bcc645879306fe10cc5098cfb055d079e0e3805709a906661d082dd0fb1022e284864f166220ac3788aa309a213042668dbf162e2bcc3c981991a1626cc1bf8cfb0116114a0ccc64f18621afc1be808b08b5009e5e980350d3230bc28f8aa3004e079c3788aa317a606620f3c1750bae0c4c1ec873b1c9210cc32789bb19962fcc04b8d308333175c3a08cb106fe2cc44d94027806a2f4c28f8bcf0332175c61780270225066659880350b621bc45518bd30e82300c65841279b02049c5e541298f021b52089c31302ea193c2ac837b12ce07f404b89d705be09ac03e85b6806b2f3c01a881303322f344aa877715462f3c01a8bd304aa17cc094882b16620e6c08983cb070e14040ce840d1bb61fbc4c18d5282272f3c6b586eb1c7e03841128913006a2f4c12a8bcd178e39fc6d183651c8e1c0470281290226201c3e681991e361e543248fd70c0e20ac6bf8e5310521ddc28f854f1f923e4c4f58ddd1eae2bc46a1817714ca3c141d08f5f03cd071629583ac82532a8c0cc8bcf006a2f4c12a85f31662181c287852b07361a946e18a390cea050c1188129055e342a0cccbcf006a2f2c5e982550a3e2a8c0cc822919860cdc5168e0b16621bc43278d6f17de16d40ba8a65180615620cccbcf006a2f4c12a8bcb006a2f3c0cc81c3038a0a2a12ac51f0be6193c03c88030cb6335c118870683332f345e38bcb006a2f4c28f8bcf0be606641e580f70b9a16741a0832f0796147c2f9839b085620742428460833300d45e98bcf02860fb47eb8bcd1b022f2c72983b11ad61bac71f80e1044a244c3dd83ef1c8e1c047028547178e39fc40387cd1e0a3c3457d87d10a9e3f247c9819904aa2f345098b9b0ec6322c69d8b6e84ab079c12a88f088c313642e7445392ca2fe426a838f15950fb601a8cd917a50f762c58bcc85171a9454541fd82ea166a093c1fd024d09563788a9d140e20ac1ed89eb18d22cc43f589770f021df44098111136a316c5be8b83168629b428a828b17be203c3fd8935128e095412143878baa050c1e585f3073614041c38875081a017c11980fb09ae0f746ae8c3287b7281c3cb89f706a5049e71f8d6b1a96049c74b82cf17ee15d21d0cf0d03310e2e3be8c7883333c6c791819885533dac7af881705510e1e0e2887514721bf464142658866280453d4125862e27ba01ac035024a181c5e5422d915e1aea092cbd3024a148411a854c824f38fc6a58e991d2a24bc699822c824b00d45098bd3024e04945cd8bcf1546193c40182651552322c6b7804f16de1e0411b8515000215b2132c64f10061d042878aa3062605d45098b9b01ee10d45ab8d3b1ca2263c5b78af306b20a4c170897905720f3402b896f06a601243be82650ea21bdc13e826b13960b1c4b98e3a85c32a8c509878318261be41708a9086b32bcc5ab8b9b03621c9c0c487510eb6249c1a943339c0a0e82170c925126211f216ecd2513ce3a6474a8d3319810a1e479856c824f00d41438035024a2f4c0938bce850f181c5e54127866e284c11481750626181c287864f0cbe01546028287024e00bc56e8359148d049e694812684ff209c52e8dc484b7010468a41999c7e35ac6c581991d2e2a9c3538b6d066508b65b683da824b00d45098bcd024a08a43038bcb1a520cdc093caa9115504965e98035179e2f343038d6f179610d4116802f09150456599867e81f3110c0f84035806a2f3c71f8d6b044a391c7028bd301f21c044158115178e39fc40381130a1e330c3a08e530b1639746c08aa31662330458b8d0b1b862fdc3c982ae822b2f3c71f8d6b044a391c7028bcd1caa17bc6618e5d179635fc089893b13fe1202089cd6b1c2503e65e9854f006a3c6c7f78fc9179e38fc6b582251c8e1bac07089130f7638146f983f70226045471f8d6b044a391c01a8e051be60fdc50380f91c7e35ac1128e47179e00d45e98e051be60fdc089878318262f3c4f586f908821d74092820281f339fc12d860d13fe03e46bf8d2918b904567ab87411e0a1f1c08a839b024e330c32e8e28822b394c101825b1cba14343118c8f19c234942d582e11cfe1be47eb83ed129a22b43c1883d1476193c401831302ea10d45ab8115086a2d5c3c18c1312622494456883d1546370c51d864f062605d411888f311fe09fc5788bb309b6306c4e9874d1bea1c3404e8517179223f421e427f989a39cc0eb802506e904566388c0516a202744e98353189a32c448f80d1159d044e5e68e550bde397449d85d11afe330a01acf1b1ed63fbc7e48bcf1ad61bac71f80e1044a244c01a8115178e39fc1b28da3191e1e543248bd302263d5c2dc8e850fa609441ef8387022616e47b58f1b1ad61bac71f80e1044a244c01a8115178e39fc6d18f571d0a09443278bd3179e0d9464787950c9220ac7f78441085610d46df8aa316621bc45798aef15e20e2c58b8f730f263d7c13f89a113a602745218f0513663c341bf8f2319f611ac16e8d8a84ff0e6c5e580f70d4a15b4118827f11e50e1e7c98bc305c222ea16ece95094909fe47f867682272f4c08a8035179e281c089864f140e25c454e882b0856))))) (q (q (q (ReplayFast.packedGroup 6 0x16c13281a70b3909965e58bcf0a1e193c5cb876315520e541b984331ace33ec637413f979e29f46db82b4813b1bb444f83250139035e09f80d684b710ac327846d10ee0ad2101cb310d41027604e891083fb1ddc4f541e78eee071a0ebc7771a7d073655f823a83932f3c1db8bfb05f20b0470e41c79546182439788d6833b2f2c19e80ef070906664df8e9a82db0d4c3c08b04811703843dd405580ba21ea01ac7830ab9009e192892d03b9009620b825a800b009c0028bcf17a600d4012808b182e1a2c349805482af1e4c60a8aba80ab0c4c0ba82290c9e10d407c880300aa301456f81f10556071c4df8ceb0caa0e3c1bd855707661774258412794021a1c2a1408b947615046ee8aa30c0e2bc439d8115062610cc1cd8cb11816115c61440259c7e35ac1128e471ca63974013800517a600d45e786eb01c2244c702802505f639fc1b28da3011637cc1fb812701f3193c21a80f8804b055c01a8bcf17a6009c0028e531c7e35ac1128e471cba022c7028df307ee1bac0708913179a14343dd83ef024e1a5c189802514761a1c1a98aad0a020e6c0ba84d1099a1ddc5038d4f022a2e3433f87eb158a075c5968b230ca62df437987e10f6a0274136826b046e03442bd88891312374c6f082b4804b35ac3758e3f01c2089448987bb1ca6391c72e8bcd011638146f983f70a1a0fbc5e7803517a6009c002812702ae14041cd86930d160c4c32788030856193c0ba8a3b09a213043bb8b8d10ee38c415a8655004a2bcc5778af106a613d428a84db0e9a177437b826b02da1552012c175171a1954327867f1cfa375c48d81d7192e084c10a80250e2e15cc1ba416d85760cc20abc6070009049e7f7854f1f923e4c2a087770c0e3c6c64789eb1eae0e6c7eb87410b560734782862f19c23a143118d24811700d4013800502261a5c5e68bd3179e0a8c089850107362cc441589551476193c55184d1098236fc58b808b033a38c457983530f2623dc4d4805f081a19cc66583e30fdd044e51d8ddd15e236fa07cc80316ad00165e58bd3179e055c66180050226193a002c0271fae2f3c5e68d811796394c1d880f9040635ac3758e3f01c2089448987bb07de1f3478d87950c9200d40f3869702ae3dac6f98fef17a6153c7e482f5055a39fc782800517623c341d083330689044e0938113179e2f2c07c803503ce143c5e9839b062605d45a8827315e6305c5e584d102da2104172835f0caa157c0a68a410f2618dc330416d82ea09b45a88af3171a19540a68464824f044c07c8bcd006a079c60b8bcf004e2f4c3278435100610ac5ab8bcb0a1e0e6c08a8a07196218b40cc4113979e2f2c07c8f1b006a079c60b81570a1e009c5e9854f0c9e10d43a0880308562d5c78281fd15e6044c59984d102da1e4c58b883d1cfe072409341fd97a6055c5e58bcf0a1e079c2158cc701f2193c401843516ae00d4349868b182e0e6c013831302ea13442608115171a21dc64b8d8f02260ad433b8215042615cc38b41e7804e3e4c5e68d811796394c1d880f9040635ac3758e3f01c2089448987bb07de1f340ab8f6b006a3fbc5e9854f1f922f3c78d87950c92079c4f587831cfe001478789e30fd2205c3de83df17861f5c0fe8bcb0a1e0e6c0e641fd8fee0bdc3cc86b31fd23f5c41841e7979e2f346c08bcb1ca60ec407c82031ad61bac71f80e1044a244c3dd83ef0f9a3c6c3ca8649004e3e4c0ab850f17a60e6c01a8fef0a9e3f247ab8e85039a3f5c31741cd862608d431486211222124c22b8d1d063e04520bdc2c91639055e5e78bd31796055c01a868b0d2605ec1148509062605d432784351006079c602417b979e00d45e9802701f2055c5e58509179a05ec60b8b9b140210d4327880316ae066421a864f10062d5c189817509a213345f38115171a2bcc5d9823102c62d4463741c99e36080c7298df31b022f3c71f8d6b000a0e841998f6083330c4c08988550a6105ee78d8d811ca603e41018f5717a61d047828157179e10d43278803006a1a5c013854f02f6284c5e682e1115a25345eb8a1105260d620bdce7f07423d7c093c035099a13045e68d811796394c1d882031eae393c6b586eb1c7e038411289130f760fbc3e685ab0c9e1a5c6f98fef1f922f3c702887708da16e410b87d5024e202c5808ba107be1f5c3fb82f70f321acc7f48fd71061055e01380f906263fbc5e98f931ade1d8c5098c8b022a055c0bd82290a6105ee0138bd31fde03e47c98d6f0ec6284c645811502ae0c4c5e68b9b02f60c4c11a853082f71a0411b853082af39fc01a8bcb0a9e3f245e78f570c9e1d044018cb11e0a0dcc5ab81130956189c7eb819881f307f45e5802717a600d45e782dd182e0e1c19b80f9179e07f45e58bd3070e0994158802705ba00d43458c170d2e2f2c19b8229166220242c1866f016e38dc0bd80b70cde0cdc5988175173619fc13f8af3197208ac0e481cd0702389c04f8d2d0caa055a0bdc2a7091e327415583811c4e05ec36f8a4b15e619fa07cca7b1c6e10fc07c415782ae308a1c3c035004e07f416e869717a62f34151c82b1662098c16e84d11b7e2c5c5038b3f168623dc66483530a2a1df41c582a316b6353c49a893d19bd05b63278cc707361a9402f8677053205b44088023148d0b766df8255940e322a0fecbcf006a2f4c0138bcb0e82) (q (ReplayFast.packedGroup 6 0x76e5e981e7040e2a8c027877d0f020d4c0ed81150ec607345e581c919b6188431383370a1e18f4309821197960e6c05b8e4b1749081e0f38a1316922af455a8aa3009e1df43c08353024e1c845e6889d173619fc59188d914ae10f2079cf0d1c9e09442d580f283cf1a5c21b863d08fe2f4a0edcae31bdd075e21a816116a5072609381c91ade2f4c34b8294839310bc5248bd3179629ec35b8bcc827f35ac6c584f7034a1ad2093c005024e04fa0e3c845162906ee31c81598992354a09fc005027e2b8c6f7413f97a614cc2a641278d2a132a092c7d31f922d9c43e86a88247193c14c8cbf07122b5207cc25101e73c8c5e18d8b05c503be5ed8bcc80c3018443f4091834e0c4c42783d9159e32c203dc3d91c7501b62ee85590abe05642d082b480972f3419a8624800b2f3c03d8091076e00145e985fd0da2012c1cd83bd0a0201641c0889708262fec4798299082a03bc349868b05820a8417c865502fa05cc039806d04221912077cbcf0da20ef402c839b076e14045fd8b5307020f8426b406d979e14041cd86d100b20e041de88f305320a8417c8173076e2fec16081c9011609bc32c806c809702440028bd300961b44470809c812301ec025800517a6281c4a08c5d1795022e186812480f700145e7807b00a6012c5e985fd01160e6c628842900ca01ac10386f1118d022e04581fd0095022e0028bd30da202745e58005179e01ec0298bd3009617f41cd850f080a01a46c48e6e80f700140d3807b17a600143688bcf01220e6c2808059070203cc0028bd30da201ec048809d00962f3c045805907020c4c0ba850108821a1c30f88ad01de0bd451d8353037615ec0008a0d10920a646918d5f110503be0458005179e01ec5e986d1012202740258441115a00bc02c83810a0203e45e7839b0bfa19c44c48c1900fe05f471082b50a46056c0778d5681f328ec2bd40f3979a08a419a8df70c4a148c1e3836c81df07e4202409d979e2f2c6ea8dcc812300145e7807b01162f4c04880ef0eea012c5008005179e2ab45e988ad15ba2e6c3a9894f0c9e02741898175045235cc5a882891c41027639380f3013a2bbc50b40f3929e1d4c5cd88ad0eea2ab4393809d1476049a077c7f91799027611a863f013a1f02048cbcf005e1b442fe8bcb1b9a082c02d8509067a27e409180b311fd022e0028bcf00f62f4c368804b01162e7c5e680ef08820164048807b17a600143688bcf16a610d2048c13f00b22f3c220839b173e2f3434383131c1605d455685fd0de22cc4088834301221a2c07987730b0221cc46488d706fe01745798d3d12be3144479842316ca03e2048cb9f179a1a1c1a18059179e14041cd85fd060625e404883c70ee61c0c439413f827e28ec0dd8001141a0a6448b8653100506ee34586930da20e04280844107360c4c0ba85150af619c44c4848900fe128432a8e211b1e36f429e82331abd04fe4bc843481f30cb418440f38d0e0d4c46b40ef8096075c0454091979e2b9c1a986810ce230640fc815103b5022e0028bcf00f62f4c3688bcb1baa373203dc04b000a022c0d3807a8117281c01a407b8096281c5568005179e2f4c2fe8c5d1b122f2c2878c8b11b6016c19e8273171e01ec11b8235186e09fc5b8802302ea28bc09f83e680972f4c0028bcf0bfa03bc029808b082e03cc1be809109be10740dd86d116a6012a048cbd3000a1b445e7808b0bfa03bc029841706fa03e43bb839b112e313c20283bb15121c2404840f997a6022c0028941179503ce5e78395076a0e8a045cbd3179e022c21a80ef0c9e00143688b5301f2200c025409195660242045c005179e03bc029801d00322f4c2fe808b1bbe05d4410851107361014214806501c2079a045c005179e03bc0298bd30bfa022c1cd8541080a10a4032806b040e03865988d0a81172f2c5e7850f01de3a547ab8f1b1e0a39fc6b586eb1c7e038400283ff1b0206dc4898da319c2349404583e50f9e16ac5e986d11f26014c2fe854f1f920e6c0ce8405094e0194034806b1fde16940798763045a1b4465f877915522dac1c881c7034e0b5443f422d9fae18ba103c17503cf0c4c0d381de81df03bc5e9874081df03bc5e980050da22f3c21a864f10060a6402ccbcf0bfa01641e68374837f08b45e640ef81de193c5e98777154606fc00f809714ea370c5f98175062634c20dfcbcf17a60014077860707362a8c3bb86d10c9e17f432a8a750a82370c0ba8313034e200c485820715462ee40f3837f037d081e132829900b2276c20280291046077c2f082071042214420d8d1084cb0dcc32b41bf95e6053207ac271179d03be077800517a62f3c5e586d11baa3732077c0ef000a2f3c5e58bd30f062a8c28786091ade2aac397843306c6331c19e8bcf1796016c2fe802f034e09944fc84c31cc103be0028bd317960cf43688bcf00b617f428781bf01de134c07a8e1109a2048c07c827e81df00140d3800517a62f2c5e7850f0bfa016c36880ef04ca2bcc19e8a7d0caa193c0ba89f906f6048c52f855684ff0cf402d85fd13f109ce5e78bcb00b61b440778bcb0626133a132cbcf1796016c19e8a7d0c9e17f40d38bfe81df2f2c07780f310ca09920dfcbcb067a1b4413984d312ea03d40df88f3115509ce5e5833d0da209cc2918b970b3a06fc47988aa84e72f2c5e7833d0da2) (ReplayFast.packedGroup 6 0x2f3436b876907ca089440087b31b4627b42d587d317a6382c7c98fc90eca38147eb83f701f205247868e4f039209442d38bc304fd092e5e6889d17122574571824b0f0237220f1c3db0965075e3978721179a2274551877712aa28ec2a08a591c921cec3048ddd06a62b142198349036f203c62d88d912321caa037cbcf036e39fc6b58bcd006a049c6f9832909963f247f78bd31fae0a3c0db8bd3006a132c7e48fef179a39fc0d3816100de016c0b085fd0a1e0e6c44e8a0717162f6425981e3122a322c6fc819d085603dc47f898914ce39ba037c1d71eae143c5e9839b006a132c7e48fef1cfe3c147298d6b0dd62f3436b876907ca2a8c4aa8a3b1b86076c0378cc71be61b0419488010f66368c4f685ab1e3638d467082b11f26134417f41d79b0202747c981d71be60692147c54f051e38147ab82bb1b02083a093caa3126e1bc44158b310fde01bc37d8781024d083e7828e531ad61bac5e686d70ed20f9411288010f66368c4f685ab1ed616e43e98e0507ee03e40a48f0d1c9e07241288f5f07be01b410742bb9e0a394c6b586eb179a1b5c3b483e510021ecc6d189ed0b563dac2dc87d30a1e0e6c2658fc91fde2a8c4aa8a3b1b86076c0378f1b198e1b046f98ce10d5e34941fb82511af60f7c0a487ed1e1a1fdc79182f71b161e647af86b300da2352147c39b0e422274551873f140e2e2c5ec84b3122a322c14780f7059213cc5308cab0ad90a3e6a686e70f021ebc3da8d4f12660a3c28b8b23167e2c72156cf051e1a37cc5798bcd113a2f4c5c589150a9e3f5c7e48e531ed635ac78d81c9102e0f7c3f687f705ee1e643598fe910622d3c5f2849d0932117422c8217029a163c32a892f07fe1ee20fcca3b03f106960d28f1a83af20ac28d806f10de33220d2cf571e0a394c6b586eb179a1b5c3b483e5065220043d98da313da33842d582b1034a0a220dbcbd30a9e3f5c01a84cb1f923fbc73f8f051ca635ac3758bcd0dae1da41f28bcb1afe27fc51d806f1be61b340a48f0d057639fc6b58d7f179627fc01a8a3b00de37cc366814909963f247f78f051ca61bac5e686d70ed20f940db88010f66368c4f681e31eae16ac1568bd303ae069c1898a3d0e6207fc2688758855b3e4c15642bb8652381440081c90f66368c4f68afb0fa2205c5d883df0fda1fdc17b87990d663fa441883fb03f322742a28d4c80df2a8c49b86f11b7e01bc1a941e38f5a069c44e8a07171612cc0fe8bd912e228dc5798bd30ce20ae46cd839b0bfa0d3c6d88445147a01fc6da81e303f221fc0328c5084ff0b9c13f42b19eae349414442ad9c9e0a220e4cf1b039102ae72a8d6b1afe1b34055409b97a619bc5e5833701362f4c21a83fd05420e640f582ab87e60822103cbd30a9e3f5c3c98e631e3624bc7918206854f22745cd875312aa140c3948839101e226445b88e2842310ac2808c170d162f4c1cd8d990cde2f9421a8619093633741e681b3137e0bf473185ed04221b7a0e4cf2303910a8e6748c3f0c050a865e58509073619bc2c180b71cc61252149c3130b790a265e98fd70a9e18ba13fcbd31fae153c3f682c484e710d40f8427188aa15ac24140b597a619bc5e7839b138a330c5e585f315461cec7248dc30b2e144451a810b016a061402f41a59c9e0694366814884df2a8c4da89b70de61b9c1bf84db14d60b2c14c87071649061633783cf0e0e061465e424b979a2a8c3908b2915c61a741258269172a2e643738a3b107e0a0c4c38bcb0b0a0d3462d88cd0c16143c02e886b10ce22145f04269913a2e244ae8dc884cb2a2412fcdc3133d09365ba8e43131108b621885a284230cac5c842079a4a12d20f3cbd3073617f42bf41db979a227439c87db0e8e23a4461871f093e2622093c25f04960ada079c4e10636251201ac035179d02065e6874b11d210f2036cf6b0b720d8201ac0f300da281c040803517a6258a079c06d01e6049c63580811cda2f2c6c48cdb0c420cdc2888bd31c660842093c0f301022fc43038bca81e701b404080f30102049a079c1fd01e62f4a093cbd312c503ce5e589d5066e29ec224843303e22aa471b4081824e020435b8bcc81032f34093889d00da2ab439f80f315062e6c577831f0d2e02043db824d17ce2ea41a487810dc611d415b897f147d03ce03680f30d2a2f4c7058d8919a103ce0368bd303ce01b45038bd312e20e6c33187810efa03cc1a9811503b618a42498d1d08b1079e4f586970529076e5e982948393362c74b8d6b0eda362c74c888a81f335ac1128e2b1af6365c6ca8b6d0fce1aba079c98516521a8c3be8b92815739742b2406d97a601b434a829480df1ccc134406d83b6072473f8fef024e3c140f38f93040e01b418f8dbf1be635ac375832910021eec1f28f1b085e199c0578fc90b723dac7ab8bd31fae1fe471985990a9e330c7028a8d00de24bc10b83af1aea142c2d58e8d01563c3472780f880db35ac37581e7063e36fc6f98329100239c40ed8f1b040e04540e48e7f1e0a049c5e686d71ca61da41f2863d1f923e4c2dc842f1ed63fbc7ab8bd31fae198c1cd82950a42153c342868d02962f2c2878cc715d6126c309806d125e01bc646814901e5052e5e68aa31476150439d89551bba315c5b4880f1c8101b66c08bcb0d9a2db41ff814b02ea01b2103cae31bdd079e34b829517a5))) (q (q (ReplayFast.packedGroup 6 0x1260c080490a1e14ac551802b187208f411f88f9172e1c1c05b8132809300ac01a8109037a0bc416f818103762f4c28f850f049626ec0e7802b046e04240c08bcd17a6147c01a81b5037606f416f82f10be6175c5518605049617244dd80bf0736143c15c804900ae0d4c2528a7d0396093205fc2f505a23604287852b017e0e6c2878aa30de224dc59880e10fde20ac02f840d0cee07bc37d8d2f193502fe6f98a8b017e13d40ee858d033e07220ebc07518ad073e03a8cb30459072e3298c6e837b060401a81b517a6147c2eb8bcd0a5627341e786b71ac106ee01a8bd30be6147c1cd81d68303204c5e9839b0a3e17cc0848bcb03ae00d205bc777016d02d61e780b50e0d05a67b585b904a104ce71b8a8a816f00ac61c8e37006a02dc02b813312de1f8c4c341099c162f4a078c33b065e0cc439e40b5818a32f201acbcf17a6001403b802b046208cc01a852b18c501de5718dee806b00d4002802b045208c4119870717961ddc5518237165239a46e180770be62f4a03bc0770a02150203bcbcb179a2554206805f080601744c181bb059e20342528491165e124a01ac005005608dc11a8229179a2e6c509803480df01bc5b7403595c62dba015c035005601dc05a892911462a8c3c180fb107a1adc5248bd31a362f340788bcb067619bc5558df1005e392c6e381eb100a0ad207dc78315461c84451892914262a4455e8ab50df220f468d894309f903c65e98bcf149200bc21c40b580ee00145718dee81372f340de862480ef00ac03b80050d6e2f344098bce80ef2f3c0158035013602d46fe8bd3073617cc3c180770a1e22b418981b51546182435280f10056026c0f281cb021103c641b86d50866331c07882cb15da350433a87070e2214d41b5805f0c6e0ad2078c43307362a8c14f8cc900ba2cec629870710da05a44b283e7193209ba05acbcf179a01dc07880b5013600d40158aa31426159c52a806f175903c66618bd2816b00ac3c18077179a2a8c04d860910f228b45e9409b979e00ac01a809b1bfa01dc07883cb036a2f4c2f9839b167619dc5ea83230a0a03dc34c829d1a1217341a0811d08cd026e03b870f179901de01a802b01361e0c5518bcb107602d445680770c1203ec40c8cf5106e24940acca590b0a316c5a185171c5a2f7a07dcbcb107607946ee4077979e00ac5e5883b016a22b43c1895106260f2c07d88190a0210ac0da8aa317a617cc1cd8ddb00be10344c18159143625ec64f888900ee0b3c0b7818082b300ac05a8bcb107614043c1895117a60e6c1e58ddb130617cc20680fb15460a7c0e78b2919ee05620c0ccf707cd03ee28083cb179625443c189d317a6376c4d487a3182502d65e68813179d026e5c08b370b7501be6548b7280572f3c01580fb1cda2f2c04d81b5016a01bc01a80fb0056284c094800503da1a6c5288b48816b2f343b184aa805701bc189809b0056143c0028bd30be60e6c0ba851f0c9e01e46028b511672342c31b89651c363542015cbcb01f607f404d8bcd03022f4c1cd83a917a619bc2a0802b016907f6037809b000a03ec5e58bd315461ddc30480790de21f1439789a08303170405a40fb979e026c7058bd2813701bc265800480df2f3c0c080fb00de284c5518bd30c0e2a1c5e5850903fa026c16488a7067e02e4447805704e5026e01a8aa300de060407d86071796284c54380f7027e026a0fecaa30c0e2f2c5098a870a120ae4373883f069a017444780b104e50606037877d0f0200d450980fb0eee1de409f83531292026c52a8b4881f72f3c07d803500de06040e9cbcd1736227421d8a1315461c844ef8c8b15de04fc2878a9101ee0d243738abd156a0d34371805d03a61edc47381fc83a702045e682b705062c8c0e941fd8f9210f20e9c8d914ae10f20c0c03500de2f3421d8781027f0d4c4ef40fb80de181c5e5406f80de2f3a055cd251c9e3a6474b888b1cf101be0378e7f006a2f4c07d818117a601bc0558e7719c902ae03783f90a0239fc7828d6b0dd61fe411288010f760f9401a80fb1aca368c4f68e551026132c7e481271be62f4c6cc8bcb1afe27fc51d80ab1e363c3467087d11e462ec409f8a07096e074c4538435042210ac1388cee83a714045e9866f073636645038d4d05920cfc05c8e5f1956264c0d98292827f14043fc8e0510263fbc5e9839b0a9e3f5c73f8f570b720a8c108813f0551060666180fd90261cbc7c98f051ad61bac3fc822510021eec1f28d651b4627b42658fc9024e37cc7f78bd30cde0e6c5518bcb13fe1ddc39d8a3b03fa02ac3048f1b0b2e0d4c7ab8f0d098e33842dc85ab040d03ee5e9839b102606045e9821103a603f407d827283a719bc1cd850111560a5c5308489088615b20c0c1611796330a0b0c72f17a619bc55187770a821cec51d860908660d4c26384890536055a037cbcf006a092c0378bcd113a2a8c5e9839b0a3e17cc705848503ae2f2c6c0850f03c609fc2958bcb0a1e147c2eb81b502c20cf402d819d0bf22e5c1848c730be21c1c5458689061e17a463e8bbf084e06040e986d31c1d09fe4dd81c9051e37cc645827f01c10a3e5e9851f179a227470581e3049626ec295839b0be6075c5e5850f1b022a8c0e48df301c22ee4157837f086610c442c8de518c509fe21982ae839316e47b58f571cfe3c147298d6b0dd6) (ReplayFast.packedGroup 6 0x20f43528783178e268c192803306fa193c2f1817510ca158c0d48a810b1a23cc48f8daa8093330c35b8bcc806b2f4c01a802b0e8100d603b80250a1e2f4c1cd802b077e17cc1dc86a5147219dc2098bf900be318c4798bd502ca116c25280ad012e315c334865901160c1c34482c101ae17aa012cbcf004a00d45e58a49000a1dd40248035179629240028025021a2b8c41e8775115a2dfc492815880932f344098048804b2f4c5e5803501f2140401583b70856137c524800515c620f41cd8d0505ea0bac16c82fb013600d45e5883d0eea2dfc01583b709be10ac68282fb05ea0df432780251a2e1b1204dc09b00be105c3c989050816165401840f980560edc21584df1c0100d60158bd3006a1d0202dc3b7077a175428f85f30d3217340e18ba2806b01dc5e7803510262f32025c69917a60efc1cd85f307a62e8a01ac07717a6012c01583bf01f600ac01a8bcf0772016c5e9839b01f103ee2ed80790f4e23ca07cc7c5165620ac5e5877712aa2b8c347850709b62cfc5a187eb16920a146508b7b170214445ef85531bb624d43ef85f71182152a02dcbd3179e01dc01585f3077e1a645d180130a6e36e2025cbcb15c628ec1344035806a2f4c3a0802a806b01dc5e9802b0e82016c015803517a62f340c3866f0bea06ac189822913f6012c2e0813c806b2f2c02d8bd300560bcc0d584a5179e0e6c01a895515c61ddc5c48269113a321c72186ff0a31016e07c8bd30bea00ac5e7839b0772104c44b80fb1796016c3e280fd179625543e28b2b15c620ac3bb8c9507ae2c7c347886f10c62cfc34f84db19422dec5c082850d562f7c45f89350a9503f65e980fd0b822cac571802b0a0e1a3c26d888916922aec0fd8b4481fb07045e9802b02862f3a07dcbcd0cde061c19a87050afe17043368bcd030e19bc11489fb054a012c18b83a681f300ac3a08bd280b72f4c4f4802a80932b8c67f8b291546071c4218e0c806b178c3d381a70e5a0c4c41782f30da2059c1be864f197e11bc40183d510ca048a015cbcf009200ac01a86b704522f32024c02b045200d45e6802b00b6012411a8bb681ef02b46da405b97a600ac11a805a813b017c066810a81232d5c4df405b805608dc01a804900ce016c0488bcb1c16360473f8f051ca635ac3758035179a1b5c3b483e5044a20047388da313da38147f7802b046e012403b81270966281c6f983f701f205247868afb0fa22ec4156405b81222f2c07b802b046e00d40248bcd0a022e2c1cd81a70bfa067419e805b0856082c737809d0d161a4c0a388951d06103c03489f9023e056c4c48b7313c2283c579835312da249a04ec0911796069c4ba4091806a01240fc8bcc80cf09542594049813a00ac17a809d005630ec024819f00560274178806700922f4c11f827305be181c71b4067813a00ac61d803500922f3407d813317950126033809d005630ec73f8049006a2f4c661839b179602440b080fc81232f4c1cd866f047e08f417682f10d1610ac2808acd04e623fc5f289dd0c3226fc24d828d04f6180c32a857f02e22e7436f406797a6012404e802b1876153c0488d8102123f247eb80671cfe3fbc7ab8035024e37cc1074109809201da048cbd30092153c03b8fc91fae2f4c6b58067044a381404e802b187639fc0248fef1eae00d409382bb1be635fc10740678ff22f3404e802b187600d403380fb02662f2a033ce7f1e0a394c6b586eb006a2f3436b876907ca02740158c3b05da0b4417882df00923fbc7ab8bd301222f4c21a806681233e4c5518077024e18147e48df3065220047388da313da16ac1448e4f0292042402d850f04b2093c12b81a3033601dc5518a3b1b860d4c66381150121066e5c78a7d00c202445238af3022903ee51d8571054d019e5e9802b00b223ca030c06700c1027601580fb0482027401a86b7179903ee0cd809d009200d45e981a501f6330a0d2c09d006a1adc5e6419b813a20f401a802b046e2f2c4a88ce2813b00ac11a809c824b38ec32a8b331806053204ec09d024a066c0cf802b013a08fc092819b17a6181c61c80f71c6e09ca0cfc03514262d246458a551291066e6618bd2824b2f2c3038bcb013a39fc0248035033600ac04e812517a5066e5e980fd07360582092c0f30a0210ac11e823f11fe30e421a82730cde2b341cd8b5316ae26fc62b89970d060f0c30c8655051a09ec24d817100e608540cd409d813a0494099cbcd006a277c21d8c5503a5049604e86071795027673f8f051ca635ac3758035179a1b5c3b483e500923fbc7ab809d1f2601dc0938fc917a63f5c6f9839b065220047388da313da16ac1448e4f029204242878133154618147c985b91ed62f3401a8f051476255439d8dc303b63c6c50d8ce10ffa0492099cd81034904266b58329075e1d5204ec1091cfe00d40248fef1eae00ac03b81271f922f4c7eb8df30a9e02747ab8e7f1ad600d402481271be60ca45e981090a9e3f5c15d8c111c0902766c0820f17a603dc07981a7067a016c04e85fd11ea031444a852709f104266bf8e7f006a01247f78f57005601dc0938fc917a63f5c6f9854f086a083c02c88f2817f02e45f14049805608d401580bf047a08fc61c81090092067c1788e6d0265067e05f802b047a08fc3838bd30303175c28f89ce817f04240248035179a02de5098c8b13bd)) (q (ReplayFast.packedGroup 6 0x24bc01e810d0eca1fb478d893f1d1205a45e18831024a045417b81231fce24745318f7303223d5c22a845f021d033608f8671179a255444e8c5701722a8c3908777147608ec3028a590c12377456283530692350462d88d904cd02d65e6889d00f2016c28780dd0ba602d40a3805b019a19c408f40cd8a3e0e6c2f984850ba6143c06e857d18ae03dc0ab8513016604842ec8589151603142278311019a23920a3c1450ce206d45518605028e10cc6458c42828f2a8c2eb80db0a3e26ec44e867117b219a42f9850f198e051c41f86e7199203f44dc805d136a0dfc59d8b0b0b920ba447a8bbb0821051e28f889d0a1e0d4c6498e0918f604dc02880d8828b147c1cd85f3090a174c28780dd01ee055c289813700a21624098832f019a240a08fcbcd12aa28ec11d8ddd0f961f72066c3311362051a05ac5f30a56147c21786631ba21a540668db50bb20eb203cc05b0a1e2f344ae8077113a2b8c5c48e691c862f4c2f98c870a26315c24980b30936125c03c8dc9057205940ab89c514d21e1402885c90b9602d46298307084a239203ccbd30be6143c06e86951cb214cc0668a690bb2071202dce7f179a2f2c5e9805b12ba01dc44e8ae302722e240b38a3b1b91016e1cd8f05011238145e686d71ca6002c1f28d7f013a1b2c7388da313da2f2c2dc8f6b1f263f242a781391eae107c3b280791fae016c5e58bcd113a0e6c4aa85f30a3e2a8c3908777147608ec2a086051bba370c52c8ac506a620e40db405b800a2f0c0b48e4f1982026408f8bcd113a255478288290a3636fc3c98f1b15e60d4c0a28ce103b2016a08fcdf31a4e358c70b8e1919d230fc10d8221094a2a8c3bb811f0cd2099203ccbcd179604e4331807902cf18f42908663085e0e6c34a8e590be614ac31989c5075a092473580b501ce14a44df84a882cb2bcc5ea8c8703ae2be207bcbd30a3e143c1cd85f3138a03dc62b415b89d6240a05fcbe1017e04c20acca39060104f6111820103ea255409e415797a617cc363414b846a1d820a4cbcd12aa0d2a0a3c421027505165e98bcd11421c6c33885910e29050e24e848c8273281c6c2411f954639246e1899f0aaa19644d8411b9ab21b52050c0ad1611027608d839e804b14bc2238c82800b20c43eb8004800f091c12483a4800b047c092813880072f4c0128005179a34d400380a1004a18a45e98005179a19945e780af17a6001c012800317961a5c5e7839b0eee189c3148005179a1994015831f0ade28ec551872f0c12226c6ee8419098e1e4c04e4141979e17b420a840c81432f4c0128005179a08bc14a40078006181c5e54005804a2f4c66c8025000a2f4c11a8294800b001400186071795001601286210282000c5e58007000a01e65e98bcf073605840a54007804a1a1431486270c4205040018bcb17a62b8c5e7839b12aa01e444e8b890c02257433f8b27164202842888ac5157228d44cf88d90936125c003867b0536221a050cbcb0eee050c5d3407995c601e4595867e80f32f3c03c814100062f2c3bb8b0480f300ac5e9802506de18a4315861d014201e2003cae30cfe2c8459387930dbe329c003883f0a2e2a6a0a1ca891436136c1a48592828300940158bd30d2e2f3c1b781410a762e8a0a0c0250d2e33345e9413d919a0adc40688e2826705a45e1412982ae2f4a093c017035e1d6a08dc6cb0236380a092cfe9072d048e7f78d6c823f3fbc3fb41159fde1002086cda10fa5042e3298b031d49015619d81ff00a904261bc812481fb0abc5e740fb85422f4a020c68d008103e60c28bd281e7175c08a40e98d1603ca06bc23d1b3102de453833e814b12740d04003804a2f4c00182350529026e01985e308e20a6204bc31f1b7d01061a08140800700ac5e7802517a6000c314862706de2f34651809a800700ac5e980250c52188431586850d1a000c04b83ab0e81000e5e7803306de39142248aeb0a1e0e6c5ab8299093a125c24d8ad308960ad410e80510082000c20281450dbd026e019822b0531025e0128695000a2b8c04b882b1b9d025e012861d0c5218ac5e9802b179e0dbc0198097004a2f4c0158bcf06de01e204bc313014a224c5a8400996860022045c37d0c7a178c2388033089901e6320837d1006178c6908b5707b1013e551804e80e31b8437a834c809727f42024035889200cc1d24025804a012c6b78034809701c400284cb179e01e45e6804b005501e60388005006a00945098dfa80e3009401a8e9317a61d04015405b90fa3492024cb8b113a03a201ac03500561d045e9403595c637bc02d8025006a01240da87630955016e01a80251cda2f2a024c025006a2f3402480b7000901265e98bcf004a2e6c509804900de2b8c4f9823715fa19fc03c8bd3005600945cd8a1315c627cc57e867f0be60ee45a48abf1796284c5e7802b02522ce43788aa3196e143c430897b073a01c44de4035805600d43a08bd2806b00d403b4049973622740374035806a00ac1a84035804a181c5e54025804a00ac5e98740804b01dc01a802b17a600941a88049000a078c44e8bcd19862f3a024cbd3004a00d46008bcd19862f3a01acbd3009200145e5802500b600d45e6405b913a00ac0f1805b179d01260128c01179e204c5e64035804a00ac3bb8bcf00962c12012cbcf17a600946618bcd005600d4456894d0092) (ReplayFast.packedGroup 6 0x10ac44e86d71ca603ac70282c9011e01c46df88891e3637cc4ee861506aa01d46bf8891013a349c58987b30252368c0c4838d10fa12cc00540a796ae25e204dcbcb198e019c5ab840911fe219418188f5018a0d04480803501030cc45ee813b0842106c1f5881080cf2f2c1cd8b41099603a42158501063203ac1648af9045a185424d86710cd22224328885515de0d4c1a4809b0db2019a01acbd30bda1624272400b81d63214782800b07ca27b47e485b90856138c7b58f571272155424c82170ffe358c6608e85127e107c0b483df032200d2038ca3b06a50026003842b00da001c5e78a13179a22744c589df15de2bc45e98e0b01162f2c296800906921d4405b4009979a277c5788aef001222745cd808113162e14551843b1ab22a4409f807114ae2ad437382b7087a38e4141409b811e2f2c28484e3021e2a8c66486e7007a0174454810881172f340048b85113a25544ca80ef1bea236445c8b3f1646285458e406d979e010c003403580da2d0401a4055913a239c167800701d61edc0198b9b06762f2c21e85090259010e1fc821e807f2d7c7318af3163500d67eb8bd31f92153c41883c480672e6c44e87530279009634c88751039001e00380050e16333a003c00509de02ec06e8bcf17a600fc00280431666022c22486630736143c18c8033106a001c05d803f179e2f4c0458449000a00cc0218b2b07e1001e01a8025000e0fc45fa81af02d6281456989911056212c0c486310c3a01542cf8ac10809022e00280bb179e2f4c01f808b1652010a045c08b0a420374120833719b618a430e83691322029c05883790a1e3192045cbcd01160104541408b86de18f404540438136010c020867e8137001401f842f06fa1dc2045c37d0136022c23440bb8176281c62e8bca8177333c002404397a6336401fc005199e281c6458005007e010c5e58bcf199e281c5c58bd30fd62f3466140438086281c62e40af831204a2021cccf000901060b68a9d0c0900fe01f8bcd040a2bbc5788040807f00145e784ef1426010c05d803f019a284c5e78005007e0c6411b88a7015e2f2c06e8337061221046458a1312922c544d78a55151d033664580cd17960cdc01984cb0bc62f4c06b837d1426252438e87290cfe32d433589af1356112c0bb8a8f07d2293c1da83bb03d223e4164845106921c4c02040cd957e2934057ca130e7607cc574403f800a13bc18c80430176178c1be8bd314260ee42f985d30302147c0da803f0d2202bc03d8b890ce227ca05dc1cd18bd02d657c8158815f0df468a844b02e2078410980e51d1e27ba055c74f053d001e0198006812f2f2c19b850f08e602ea039c0d100e5016e6df851b15e6161a027cdd7184a2312002c0051ade02ac02d800517a6013c7368096815700145098c8b16922954649409780ee18f429083191796037419b824517d62644346868506e605340a78bcf0a1e02ea027c00500b62f340048b9b113a284c390831f009e1e845a4879b0cfe2de455a8b230d8623644a387230362217442b8b1280f72d7c6da405b800a39b402d87571795019e09b81351c75016e5e680051426019c59e8abf03ee1e443c4805b027d019e0028bcd14262f2c06e805b1916277a02dc695029501066ac804e800b2f3c020807b01122f4c782805b000a2f4c03d808900ee153c0208cc3179604e47ab8fc91e0a381402d8dbb1afe027436589f10f8e19bc7eb85b91ed63e4c217863d1c6602bc452892f042e025c7458067149239fa033c9ed1cf2107c727876502d21fb403340058a9e330c5e581391eae35fc7eb8f1b000a292473f400580ee3f247028dbb013a1b2c4f887c70b723dac7c98da313da338420f8765000a2f0c0b480ab012f381469381131be501ee5e788130081016e5e7805b00822f4c661839b02c22f2a03cc31917a62d7c0b88af3021a2192033cbc31062049408a82f702463f9c48e8a631ee6064449f8f1a80b72f3c4098041979e2f3435b8bd300f2153c1cd8bcd113a3f2402d850f1e0a022470286d71ca6002c73f83e50b723dac7c98fd7016a03346c086cb013a39c46d189ed00820c64033867117b23d5c20f8765000a2f0c0b48e4f19822a8c352817500f6331c0508c8b1a2501ee03d8af310ca36fc086407b8d96193c702807b0de23c6c0848ce11d2a349203dcdf31a4e358c6748c3f18dd019e0448f051ca62f3436b8e7f00b601e47e4889d0a9e3f5c05a850f073603346c08e05013a1b2c7388da300820c6400583e513da16e47b58f9318ae02b4059806715e6148c4328dbf1cfa12cc5ab80371e363d5c53b8ce1083e24bc3b28d25012d019e02d850f0736315c05980ad01123c147298bcd0dae39fc03c8fc9113a153c7eb80b5019a3604702809d0d9639c46d1804100160f944f685b91ed63e4c0338f57083e1d940028bc302d2393c660864f01fa10cc2168c8b16ae36fc73e807a81fb315c05686cb1c0a266c10b8d631a4e37cc28d8dbf01c21e4c6fc80fc821b39f4130409782660012020cf05011238145e686d71ca6002c73f83e500b6143c03c839b016a03346c0809d0d9639c46d189ed1fae153c44e8fc901ba16e47b58f93085e198c7228041089237445758217012e37cc18c8d271ac63304475810d0c7a1484331842f01ba185c2c781710bba17845388e0701e22642086ca2908e6)))) (q (q (q (ReplayFast.packedGroup 6 0x1ce036879300f22f3c5e9800700121a642718435007e0c64349868b00e600f4018808116ae0b245424073979e2f4c03685ed0f2601e4003842b09c600242808939007e0c641cd86930d1619540448af30ae615dc4e18e7d132e1c5c25280a502e201ca044c00700121a5c34c84e3179e140421584cb12722f4c0368793086a00fc18c839b01362f3444e8089000e2f3c004869909c610ac265893900da026c5e68bd30f26185c5998b1d0e66274a044cc6f144612941048653011e26241f983eb16e62d5c4c68097143a35e2040c50100c221fc550821900d62f9416986590dbd00c601e84e3063203ac73e8b13108201845228031021e05ac0478b1880eb03240bc867910fd01b60448007179e00fc271806d15e639f40488bcd113a01e45e9808b000e2f3c01f80090d32138c280842b099601b45798e7d0cfe2f4c630807912720c641cd817104c2325c0478a03010211e40b88319091215fc03a80cb04ed022e6f584a505d22f92040c17106321a4c34580eb0e320bb46eb8213042a15a2036c079000e10ac27180090d322f3c28084cb12722f4c21a803f06320e6c349868b01d6016c5e6889d0116001c5e780090a022f4c1cd8081000e2f3c004869909c610ac265893900b62f344aa889d00da19c45e980790caa13940c481490e4a02e45f484a50c2e01c473e408b97962eac0458051026e04c406c82e505be0a6404b8d1f0bba0624078408b97962eac21584e31272016c5e68bd30736121421a83190a0203ac32a84e50312022c51184a5011e1cf45ab8299067625340628308811706245e5839b0c2e05e42ee8a6f01e228ca044c00700122f3c2808bd307360206268805e80db001c5e7803f0012138c280842b1272016c5e6807906322f4c1cd86930d1630f438a8997110e36d42c4814f06622a84476803d00da0d6a03cc0070856138c00486970d322f3c28084cb12722f4c21a86930d1603ac04485ed010202243c980070856138c00486970d322f3c49c8bd3086a00fc0758af30ae636b44e1883f1072140c5e6808503e201e456f808a8103026c04e8089000e10ac27180090d2e1a645e789390136020204ecbcd179622745d5809d17962f3409b8051026204ac09780d905ca0b7c05c82991ad212ea04ec09d0cb211ec24385790aaa1dec04782e505be347c14c409d979a2f4c3c9865512420274329898e813b31bc71d8179166605ec14c409b97a610d41cd80eb0cde02140f8835d15be2d5c045c98d137e0aaa044c00700121a5c5e7808901f62f340458af30409022e0038009179e1a6427185010856132c04480fb179a2e6c01f8bcb175624e45e9843506320e6c349868b01d61214045847b090e15540478b570532025c2ee8a6f0ef604bc16f832f00a2058c68c8ea30411025e14c816b148a326a044c00700121a5c34c8bcf007e02245798e7d01220202044c0070856138c0048697179e24e402d8bcd037e0222048cbd3086a138c18c839b01d619bc04281f11cc62b7c5ab8261137e276202dcbd3086a03ac33780d7010a07c403d88ff012100fe00380090d3220ac598803f0f262c5a01fc009000e1a5c34c809b007e2f344ad8bd3179e0e6c579850110562cc45c5889d009213342688a07162e017c48a8da90b0d00fe04d800700121a644158b31179e2f4c1cd866f007e256c578866f0d3220ac59882630a020e6c07584cd09a22c5c02d87930b1a1e143f980968137001c271842b0de22a8c54f408b9796001c5e7850117a60e6c00486930d1603ac61e857d0e2a36d40c4814f00a202fa021c4350085022651d85710a0502065098bcd037e22744ef898f15de022a021cbab008501b6172887e80cf28ec48b4055800e002434b8bd8808725840f8403396662cc41304009806608d400440358dbe0cbc60e403380120a545e94009808600cc5e68bcf00122f4c1cd8c81113a25344508671000e0d5c05c89dc80670154004803300862f345db880d113a001c5e78a0717a62f2c033803480ab00240198043179a2edc44e8007179e1404075808912aa2f4c4508357073619c405c874d14c2122422184090966353457982b9107e1bfc1c08279018a2aea019c00900862f34406889d000e2f3c167831901d6138c5e9839b00662f2c0368007179e138c0218bcd0012284c5da80550ca621da036c035011e303c511403597a60e6c074821f078e0f342158501063203ac47f886516ae1024062806d060600d40d680f080672f3444e8955006622841ab86711d39010e0038bcf008501b65e9839b0632102418188f5018a0d04005400980da002435b8bcc8017240401a8bdc801339fc04d8433000e2f3c280831901d6281c271821f079a0f1c5e9839b127203a4040809d013610cc0038a0709c6023c2aa800908f21bba004c06d0112381404d84330012001c50384e3179e286c50e8349043e334c49c808f0aaa126410b8b4100e236fc6f983550ffe0e7c3d98da31e36131c5e6895517a60e6c44e86d71ca618540948d7f0312349c1c6887d001502763528bca810323fc4328b5708120b2c18180c509b6240401a8a3b179623d41a08080813701b45e686b7000e2f3c004850100da2f3444e831901d6138c215821f079a0f1c5e980e90736026c5e78007043e0f1c1e68e7f01d6029c0368bcd011225545e78009000e2d045e9839b0996) (ReplayFast.packedGroup 6 0x170c60640498ce22f3c0168059009201345e7802d0ce22f4c1cd85c515c901261e48bd30736012402a87070006172450540598b8a055a026c189004619c45cd8bcf17a60e6c01680550e0e01645e580030132018c1e483cf11e601c402481c1197e050c02d867117362f3c5e9839b001200c401680550e0e01645e5804d0fd6286c1648c95105a179441484da80b7016c7248de7133e1ac424b849b0b5e064c196830a80e3000c0038bd302fa079c06980ed04e9018e18a800280b3143c74f404d8046000c04c8b9b179e00b41e7867117a60e6c02a8cbf0e0e2d64048804d07920f3c26284770f221d7a026cc5701662f2c551873a805b00246f740238006001c01182330856002464a800d1b9602245038d22804700b40018315085601645e78b9b0a0200245e9839b0ce2018c3388b9b085601340168003000e0c545e98bcf0736140403f848900460a6c05e80c1031a062c05182311a89018e0948b13105621040ba806318c229a409388ff171900b600183150ce22f4c5cd8bcf0736140402c80090b1e05cc038806302f223fc01680c9105621040798d8e805b2c4c3c985870806148c432802d1b7e01d2031c003062a2f4c1cd857f124204a42f685fb10ca2c4c15c882b1072098401b85e10a7e018c0404071800e05cc18a82331a8901365e98bcf1832060c0be85fd0a020e6c02688ff0f09019618a8b5704b901665cd8671179e14045e985f30a3e12f41e5839b0e2a1e14215402397362f4c0118bcf0a02000c338831901be023a011c67117a62e6c5e7839b004601645e78bab000501665e9858f179e19c4432892102f20a6421a404d97a62f3c1cd80591b79008e22186148013000c04c800317a62f3c57986710012001c2c78921019605cc18a826b0c9d0026004802316c6000c0038099062a011c5e78aa30e7623fc16480708047000c0038bd30f52008c001800905720d4c5e78b63135a1a1c397825b009a2632011c8f30e8500260018007062a00240118b6317a62e6c5e7839b0ce22f2c2878c5701321a9402380ad00ca23fc6454065856a2f3c287839b00a5017647f899880a72f3c028805f08161e4c032806b0a3621fc0ba884114820752004c0090ce22e6c5e78003179605145e94009979e2d8c0048dff0f1a1e241a940098ce2000c0038315179e2bcc0ab8bd30be62d8c5788aef132a02745888b0f17362f3c5798671138e06240118b6300ba025c0298008812f000c0038315179e2bcc0ab84bd17a60e6c15a8a690126025c07180e7008e2a2a04bcb11161e2f3c57989c70312055c25e8097191502760a88377072627ac1e784bf11e61f942a88d44812f000c18a8bd3179e0e6c34c88750f1621c402a80968137030c016838080472f4c5e7809b15e619c40ab84cb0042008c00e864f18dd026e2c68bd2812f2f3c1cd8d9102a102465ac8bd3186a12e44c4408f8132138c2158c0f1975022e0018bd31962021e00380868113001c70a80878e860dcc479408181d6001c18a809909c610ac327826b021e040c501407b800e08c4558407991e6021a039c5ad0b521392036c16f036a193c6cf806981aa09aa02dc689064d01565e985f50a6e2b1a024cbd30bea000c07180e70c8e2f5456340478462340a021c0df16a900fe2eb89c0806b193c4854031800602640018007064208d448840298052077a004c95510e1001e01a803f0632001c5e78bd30736002434b86930d161a6407584e3086a010c01e80470f2600c4579806d179a17fc024845908ca2f94087857902a605540054047808600f45e78bd3000e138c2808319073603ac02a852500be23fc047810f008e01a42024055808600f400c800700121a5c2718bcf0a0210ac01a8b8b06322f4c1cd86930d1603ac02d8bcd113a01545e9867113121c5422f814f021d01565038b728087001c00486970d322f3c280842b099600d45c5803f17a60e6c02a87930086015400380090d322f3c21584cb006a2f4c03d8af30ae639f40398079132d01ee02a8793000e002434b8699179e00d45c5803f17a601b45e685ff113a012422c8be5190e24545778a0f14761472021cbcb1756010c5e685ff113a01246238459198e02245f28e3b122a2ccc5078b1c80db2f4c566809a80ab001c0048697179e10ac01a8b8b17a60e6c02a8bcb01f62eac5e6889d009201b457986b910c901b600380090d2e2f3c280842b17a601545e5803501f62f340248cc70caa22741cd87150ce22f6202ac00700121a645e785010856132c01a8b8b17a60e6c02a8af31cfa01cc0368bd3073619bc73182fc80db2f3444e8e7b00f2262202ac00700121a5c5e7842b006a2e2c5e9806d179a227402480551ba6321c48a8af11476289a02ac007179e01b45e6889d17a60e6c01a86550e2a19c402a407988ba116465a84a480e72f3c5e9800700121a5c21a803514022edc25b8c93179a296c04281f103a20ae4055406d97a619bc566807a806b00fc18c8007179e14045e9839b00121a4c34580eb09c610ac03c806d00e62f2c5d58089006a00f4028813701020b941b34035800e0024345869317a62f3c0368073006a01cc5e78bd31796001c01f8bab00da1e4c0048699099610d418c861716662c7458b82c9108201d40938298806b2f2c2f6842b09c624e407582b5041237ac20d83f30c8600d2044c5731bc5)) (q (ReplayFast.packedGroup 6 0x43c1bf837b013e26cc5dc8c2500c2002202ec00302ea00cc15c867f15e22bbc26d811a80ab1d0c04c8321046e30a4038806e806b10ac00180bf0e8608a45e68005046e10cc6458c42805f03140148bcc804f13b460f40078006001c5e780bf01d6193c3a1807b017a0bd402e402388662ff4001400980120ad2003caab0006008c00382290e85008e0118bd3179e0e6c2198a1d006a000c41e89eb19fe1dbc18c8bcd000a00a405f8743005e0bbc04c81750c9e08c41198de9056a06640138af106a60ae40268087020a2bd45688a890a22015405c8479015e1b2202ac79d014d00d600189eb06322f4c00c801f012a2aac5098433094a24e45528a890a2202fc3a4807d02ea193c1354023955627ac0118003012a006400f84a50866286c50e82cd179e00d40018321012a001c6144035979a0014456894d0c9e01ec5e98a7515a208e42f9839b0a220dfc0508b09179602e4054809704fa1c1c040840d165218e4426402380462f3c0018b3d006a204c5e7403597962f3406d8dfd0bae022a011c003006a00f401b8003179e2f4c0118bcd018a02140c782b501f22f5441240358bae000c02f895680472f3c01182b50c9e00d402a837b1b81017e0018bcf17a60c841cd85f300be2f4c2f9816f0046033c5e6405f81a2000c1908bd3179e017c2e485cb07920f3c5558a1d143601a441e802f11e624b431a405f979e2f4c2f9839b01a6017c2888a7481a70ad40698c2d01c1034e5e78bd3073618ec53a4069916622b40348bcd19862f2a068cbcf07722f3c2258bf90c7639245e540cf873619bc0bf84bd0afe171c07281e0809f2d84027802a805b0c540164091940e02fc04840598232016202ec50100b9013605f804c80f3191c03c406d817e01b2059c01b0165033618a8bae8103020400140298052000a031c68b00c5011e05f804681970c5413040c9817e200a063c23315fd001e0038002818b02fc32f40c394761a1c14f40c18bc634aa05fc007000502f600180070466372a05dc64f148d02de05980f4816b000c05682350e8502ce00c801d0cf902c6001831500062104415825c815b001c00140a7814e2f2a055c37f145e207a053c13715910296282899881472f4c7058bce80ab2b8c02a409d811a220204bcbcd00d222b42f34075800e01d45bb8653155d024603a82d716ed023e372826b0ca608dc5b9407f846a01fa040c099000e0c4c32d864f008e200c0dc407f846e08a4038806e80eb08dc114868100e300145e64069917a0832031c4e9063901665e78117026a31da02ac0051b8900ce18a80328093281c62e4029800e0c5404c8ded059e00140318bcb00ee05cc3278d4504d600246d98031046e08a4161843d0172012457980590abe156c7038c4517a61d14599837f11e6143c02b84e515b621343c982db1396146c014404996de080c0138bd300aa0122031c07712aa001c18a80991bda007c00d800502e6193c6a28db304d608dc114823305861cac21e8bd3101e1d3402c8b6f0cfe136c59982b9192d01663278af306a6381c3d840238046001c0014023915a253441e80590046026400140238c9e008c00f801b00622f4c2f9896a80b30c9468d40318196031c13540238006001c5e9800301320c5441e864f003e006c6d9802315e62b8c6658173166609ac58b80cb0f261392011c003062a0024539883d162a05cc1778dd68013033c03440058006001c004800517a61ea4479874280132f4c00180310202008c0028009179e0e6c5cc8b95192a19c402c8011001a000c0188bc700c9016603880591796253c3c78a5900aa241c59888330bb2147c58f8383097a248c252829104ca2134552837f0fc90156008800f001a06e403140318006015401880091b7e018a038ca0718ba01645e54063806e06cc33f805b9666270202cc9d1179d01565e98003000a001c3d488f30e8501364798ac305310126003831501321a940238e9a806300c45e98bcf000a0602018cbcf004600145cd86710d221a2461785c1097a055c5e98003179e17cc003831507360264023852b0c8e00c402f81990bb213ec1198e2f0092233a018cbd3073603dc25280311795012607f86e480632a8c12f823a805b037405a4005800600140038742800b00140048bcf046608c4383802780060c5452f8dbf02ea09840454005979e00b41e783c9004e23cc0024027800e000a002cbcf005a19c400285c5138d0016002802300922f3c01683b907920f3c026818900060c545e98b9b0012008c0188099129a2f3c2f9839b192a19c42878cc30d4a144c62b8a3917aa318c05c8157014613fc636826d04ea0afc126864d0662065c0c98027115a2822026cbcb00b201342888e48809b008c00480310fd6286c5e5878f192a287467a8837152a2e6c0c48003062a2f4c4a68bcf073619c462b80b9053613fc14088df009a05dc41d83f4809b062404c827511f60acc55187ab048500165e7802d07920f3c1dc8bd30be60024011803117360e6c0018c950ce2001404c831511e6013402d802300b20024018802d0fd617245e7800300aa0b2c0e184db105216cc40d8b4c80b72f2c28786a50a26037462b8bd518c6113c05a815701460474197868918da09b4629824d032a057a02ccb5915461cea02ac3c9079e23cc2e58c0c809b0f241e788f3000632f44e380130b7e) (ReplayFast.packedGroup 6 0x6c0118bcd000a0ce40348653170e242c5e94007801600342688006801b003c00b800d00062f34011807b02ea2f4c18a8005153a01044fb80750076021c03880f3011a22bc28a82b50caa194c000855714322d5c1bf8bb900b5003600180170046001c0ba8bd3179e037418a8137007a014454e80410a1e1cec079836705ca07844e0806b0069002e001800d002211cc0098003179e014400c800f002e008c003817517a6037418a800b009213541b3804112ca01ac1728dbf009d004e001800d00220ad40118bcd002e05d418a8005010e2bc4577811a8023000c00b8bcd004601ec5e98bcf13a200440ba801d004202ea006c003179e2f4c4e8800d11e610d2008c00300462f340028af310ca023403a400d800602fc3a140078006001c0ba803316662ca4045400b8a2214246344007800e003c00b80150016000c5e78509001e2f4c006801701ba008c05f8315179a001442088910b3a08dc118832f06822eac0ba801100d223fc4328395087e194c5c38053166a0db415a88470126157c4ac85dd0f0d002e0018bcf0a12003c5e9800d0016005c01180bf062a2f340028b170f26004c579817500220f1c1ca843f00a6103459a896d06da0ad427484dd06fe11cc049884d010625645b286a3146e01f415e8bdd0682289200ac0410cfd004e0078b148023000c06e8bab050d00360068013002a00b4001808d0056005a005c003002e03740118bcd000a001c5e9800b001a00541648233011a2b5c05880110016194c05e4011806e01c44578aef06a605b40018341179e142427383b7005e016400880cd09aa356446e400b97a6005c5e68023000a002c11b823110aa01a43298025007e0112005c003179e03745e9850f000e0c541828301065e0d0401c80b300b2011c296802f0022002c02184d48017000c2738bd3179e0e6c0a0801109aa026c480800b1462009c02a404780062f3c06e8bd30072001c18a830506820e6c00b8bcd00ee011c1b88523007e17fc6aa801117f1011e00180dd000e0c545ab8300808b000c03283710181010e02b8864805f00bc001403f801e008c6458dbe8073000c5e7800701ba0c5418083b516ad00d65e7839b0a1e0144020804a805f192c2ef8062804b000c5e783bb0a1214b421f82991922000c27383150126010c01c804c8023000c05f831500bd003e0038003005e1a64008800f004a23cc21f852d179d009600180110782139c0128c08805f2f4c0018bcd00222f3c1dc8017004600142f98c690a2202dc04983db00e900b600188f3013a0a62008c0a3002100ae0018023179a001464580748023005c00189eb0f3e1cbc01189f7179a00140088023179a00140428b3102221452008cc8b12ae041c03a400f8022003c0068bd318c5005e0018315017e005c11b81751a89005e0118017179a0014004803b0d32322a00bc00900462f34002803f002e00d4037865a802f000c352801700120374003802b147235dc01682b9046e00ba01fc03f0f522f4a01fc6a5002e00245e98c62806b000c00380dd062a08dc2e58300805f2f3401180050e5e0212015c00300120f440524017800600240038017046200b2011c023140e00242198bcf0a56000c01a8045013200bc0018009036a00ac01f40458006002404c831500d900d60108003062a00d2015c003005600f403c82b48047000c01180e701c603745e58a07001220a463d8bce804701740018a070132002418a8bcd008a281c0114045808a1f1426d82b9008e2f3a022c003140e193c352809900120c540308045179e000c5e6880f115e281c3278433114a11cc04c8009062a0014287804700ae176409582b50e560b1c633406189b60ae432d804c80bb2f345e5895514362874465805d10522f3c0018a07001214ac5e68005143a286c28a80bf0c9e026418a84db101e1cac2038bd306a6147c6a081771a8a205452385d911e501160018a07017e193c50d8a1d119602640048315179a00142038a73046e011421e84db0172203c395833b18fe2f3c2878061008d01764148088808b2f340028045007600dc03782b900ba000c15c8007013200bc65f8bd30ca62bcc0408b0b0ba620a45e580dd018e0a641b987a9152e17242d985cb0b0216742b0815b015501760048a2b00ba022c59986e713650116001808f140e0024414899d008a255a047c003140e00245e7809905720c540238bca800f1e0c0034047808e0a2a044c7c509b5017605a805c800f02d40034087816a024203ac0b500e9021605a8bbc810702d40474067816a019a037c0b500dd01ee05a87c280ef02d46004071816a1faa034c0b516e500ee05a8b6e806f02d45b9402b806e00ec01540619796015c56d405f88960b04678405b80120d1c2ae80030f2e1e7c083805b14d901765108a2f16e5015625182b4806b000c04c8bd30012255c036803d1aa100be18a8046801300240568003046a1d0a004c009005e2f3a004c003017e05d43278009006a022404c80c9064201340438ad118522f340028055103e13c4275800104d6020c15a807700ba0324001808708e60374397834917a6022c4328c4d0ab62bc45e789030f3a143c55b405d979626b450e834901163134578879c80ab1d0c6f4815d00aa215470340099546193c0ba8003006a2ff401b8321013202fc0738033036601742718e151406))) (q (q (ReplayFast.packedGroup 3 0x2f3400688b10016008c003807717a608dc457800f0022194c02080708023000c05f8173062a163c5398c31011a2bcc29285230a3e0a6403280b105723084261829f0f26155c1bf81e9073a2f3c1dd8676801f000c006823717a6001c05f8bcd02e6008c18a800f15e61494291851f00e2194c539808d053200cc33f400f801e194c0058bcd00460104038400f8006002c0038a9913d62f3403b8bd30b1e33ec48d837f0f3e26ca006c007179a002c03b8bd30b1e05cc011800500d200ec3298af3188a31d40858b3313d62a644d98227010a094c21e8003017e0c54203809880172f34003800b179e00a2005c007003e) (ReplayFast.packedGroup 2 0x28c0054001979a22bc0518009000e2f2c00080c2801b000c0518bcd0012008c0038bcb017e08dc6e5865300cd002e0018bcd004601c43298009062a00144ad867f16662d5c0ba83d9010e032c32a8cac800f000c0038023017e0c545e680050016002404c8bd30c9e29cc6d9803100fe21540398c748017)) (q (ReplayFast.packedGroup 1 0x1c5e5802315461cea000c0a3179a0014011800100762bc40038bcb00122bbc0614001979a028c00480071796008c0008b5d00cd00065e98001001a) (ReplayFast.packedGroup 0 0x2000c18a80bf013208a467c40018002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40808400800640000008000200000000000002000a000000820200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40808400800640000008000200000000000002000a000000820200000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40808400800640000008000200000000000002000a000000820200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 59, 85, 87, 101, 157, 175, 202, 205, 206, 219, 230, 235, 243, 250] 0x40808400800640000008000200000000000002000a000000820200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j8.mp hpred)
