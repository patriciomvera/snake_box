import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x19a324628c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0xd259d338))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x2023c4748d1)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x15623c45883) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1762d459833) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1de33c6588f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xeadce252))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1141fb)) (.fork (leaf 0x1131ab) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1378be))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xb2d5e2ba)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b6334658c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x15a2a452825) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1be36c6985b)) (.fork (leaf 0x16228448889) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x1ba3544e895)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021e43a869) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x14620c11803)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x17627c4d81b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xce19431843) (leaf 0xc357f2fc)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 5 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ce33c63847)) (.fork (leaf 0xf21a432849) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e638c69873)) (.fork (leaf 0x14227448821) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f23646b8c9)) (.fork (leaf 0x15e2444788b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x20238440861)) (.fork (leaf 0x1ea2e45a835) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c234467891)) (.fork (leaf 0xea1942a835) (leaf 0xf15db256))) (.fork (.fork (leaf 0xd212422809) (leaf 0x87)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1de39c718a7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xbbd702de)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1da3446688d)) (.fork (leaf 0x1de1bc3582f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1d22a453889) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ba3546689d)) (.fork (leaf 0x1aa2744a893) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1f22e45b839) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x14622c41803) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1422741081d)) (.fork (leaf 0x1e22c457831) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x10f1ed)) (.fork (leaf 0x14227c4d897) (leaf 0x13d84a))) (.fork (.fork (leaf 0xd219431845) (leaf 0xcad8e240)) (leaf 0x17e2bc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 3 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1c22844f899) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19a2b44688b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xbe16c2784b)) (.fork (leaf 0x1e62dc59893) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1a233c668c9)) (.fork (leaf 0x1ea1d439865) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x2023f478881)) (.fork (leaf 0x17a2c45688d) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239c718c7)) (.fork (leaf 0x1722644b889) (leaf 0x11de34270))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xb6d66234)) (leaf 0x1f62ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1ba3346584d)) (.fork (leaf 0xda1942682d) (leaf 0x12781e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x16626c49883) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1722dc5a839) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e636c698c3)) (.fork (leaf 0x1021fc3783f) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x7a0d40e815)) (.fork (leaf 0x1622bc56831) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1d239c64869)) (.fork (leaf 0x17a2844e81d) (leaf 0x12a64d498))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xc758723e)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 1 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 6 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1b234464889)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1c629c51883) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1f23646a8c9)) (.fork (leaf 0x19e27c4780f) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x2023fc4087f)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1a233448851)) (.fork (leaf 0xee1cc33837) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2102202402803004)) (.fork (leaf 0x1de2fc588af) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ee39c63867)) (.fork (leaf 0x1762744d88b) (leaf 0x125643484))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xbfd782ee)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1021c434851) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x15e2b4558a3) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1c237c6789f)) (.fork (leaf 0x10e195) (leaf 0x1368bc))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1101b9) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ea35462895)) (.fork (leaf 0x15224444809) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1622bc1882f)) (.fork (leaf 0x1e22c456831) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1de39c5786f)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xd219422825) (leaf 0xced96242)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 4 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(bitC h 27 1 1 (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 8 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ce1bc34867) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1822844f89d) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1b235c4b857)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x105e04262))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xbe15c27847)) (.fork (leaf 0x1762dc59893) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1d439865) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1da2f4568ab) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1e639c718c3)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xb4d62234)) (.fork (leaf 0x1f62ec5983b) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1da334658c5)) (.fork (leaf 0xfa1b43582d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f636c6585b)) (.fork (leaf 0x12e25449883) (leaf 0x110619268))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x104a07) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x15222414809)) (.fork (leaf 0x1622bc568a9) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1e23a473869)) (.fork (leaf 0x1ba2744d895) (leaf 0x12964b494))) (.fork (.fork (leaf 0xd619431823) (leaf 0x11f80e)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 1 3 (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 34 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d232463889)) (.fork (leaf 0xde1ac3184b) (leaf 0x12589a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15629451883) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1b235c4c859)) (.fork (leaf 0x15e27c4788b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xde1ac33863)) (.fork (leaf 0x16a2944a835) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e2344668c9)) (.fork (leaf 0xf21dc39857) (leaf 0x12c828))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x5d03a)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ce38c53867)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13a844))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xbdd742e6)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1021c43786d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x10613f) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1722c454889) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1be35c678c7)) (.fork (leaf 0x1722d454839) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ea3646a855)) (.fork (leaf 0x18628c41803) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xea1941a825)) (.fork (leaf 0x1822c456891) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e23bc678af)) (.fork (leaf 0x17e2844f88f) (leaf 0x13065927a))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x121892)) (leaf 0x2023045c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 3 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x1ae33c638c3)) (.fork (leaf 0xd219c32849) (leaf 0x124818))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1c22844e899) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b235c6a859)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xba16c2a853)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1a233c66851)) (.fork (leaf 0xf21d42a835) (leaf 0x12b826))) (.fork (.fork (leaf 0x109147) (leaf 0x2023c460881)) (.fork (leaf 0x1da2c45682d) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1b22644a889) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xb8d6a236)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a23346288d)) (.fork (leaf 0xde1ac3382f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ba36c6685d)) (.fork (leaf 0x13a2644a893) (leaf 0x13583a))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1622bc568ab)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1aa34c62895)) (.fork (leaf 0x2022043c861) (leaf 0x12f82e))) (.fork (.fork (leaf 0xc214427811) (leaf 0xee15c1b817)) (.fork (leaf 0x1822c457891) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x120810)) (leaf 0x17e2dc5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 2 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x19e334658c3)) (.fork (leaf 0xe21b435865) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13e6754e8)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1b23544c859)) (.fork (leaf 0x1a224447889) (leaf 0x10d613424))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x16e29c4b837) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ae35469893)) (.fork (leaf 0xee19c2b837) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1de2bc4782f) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1b627c4d893) (leaf 0x126645488))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x11e80c)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1de3446788f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1298a2))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1762b45588b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1be36c6789f)) (.fork (leaf 0x16e27c4c897) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1f62f45d83b) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1922a444809) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x2023c4778d1)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x133e604be))) (.fork (.fork (leaf 0xea19422825) (leaf 0xd0d9a244)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 33 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 9 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1aa334628c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x123816))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14227c4e899) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x15626c45883) (leaf 0x1318b2))) (.fork (.fork (leaf 0xb215429815) (leaf 0xba15426845)) (.fork (leaf 0x1e62d459893) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf21d439865) (leaf 0x12a824))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x2023f4768dd)) (.fork (leaf 0x1da2c4568ab) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x2023846f8a1)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x11a804)) (.fork (leaf 0x1762cc5583b) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b633c658c3)) (.fork (leaf 0x1da1b435865) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1171a5) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f636c6985b)) (.fork (leaf 0x1a22c448889) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x17e2dc4f897)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1e635469853)) (.fork (leaf 0x1021e42c839) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x12222408809)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1422744d895) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xc4581300)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 5 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a232463889)) (.fork (leaf 0x1d21a432849) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e634c59873)) (.fork (leaf 0x1c22844e821) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23646b899)) (.fork (leaf 0x19e27c4888f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xda1ac32863)) (.fork (leaf 0x1ea2f45a835) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1a233c48851)) (.fork (leaf 0x1ea1d432835) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0xd216424809) (leaf 0x5702e)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ce38c638a7)) (.fork (leaf 0x13e2744d88b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xbcd722e2)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x19a3144684d)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1722a452889) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1fa3746689d)) (.fork (leaf 0x16a2744c895) (leaf 0x114621440))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1822e45a899) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1b235462855)) (.fork (leaf 0x14624c41803) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xda19416825)) (.fork (leaf 0x1e22c4568a9) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e23bc738cf)) (.fork (leaf 0x17e2844f897) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xea19431845) (leaf 0xcbd9031e)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 3 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(prev h 7 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1ce1bc33827) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1c22844f891) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19a2744888d) (leaf 0x107607262))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1e2344678cd)) (.fork (leaf 0xf21d432855) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023e478881)) (.fork (leaf 0x1da2c45688d) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1422644a889) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xb7d68236)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ba344668c5)) (.fork (leaf 0xe21bc3582f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1a62cc49883) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1de39c578a7)) (.fork (leaf 0x1822e45b899) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e634c49853)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xc214427849) (leaf 0x13a2540e815)) (.fork (leaf 0x1e22c4578a9) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xc7d8830e)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 2 2 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [121, 73, 41] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 6 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1d236464889)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1c62ac51883) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1f23646a899)) (.fork (leaf 0x14224447889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1722dc53897) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ee1dc39857) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2402803004003004)) (.fork (leaf 0x15e29c4782f) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ce31c53867)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x125e44486))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xc0d7a2f2)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1a233c6388f)) (.fork (leaf 0x1e61cc31833) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fe3ec798db)) (.fork (leaf 0x15e2b45588b) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16e2644b893) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1f63cc6d8d3)) (.fork (leaf 0x1f62f45d8ab) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1aa3144a855)) (.fork (leaf 0x15226444809) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x7a0ec1a833)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1de33c5786f)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xea1b432825) (leaf 0x122814)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [57, 43, 123] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 4 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,⟨(up h 93 [94, 85, 125] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1aa33462845)) (.fork (leaf 0x1ce1bc33863) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f63d4798d3)) (.fork (leaf 0x14227c4e821) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ae31c4b857)) (.fork (leaf 0x15a2744688b) (leaf 0x106605262))) (.fork (.fork (leaf 0xba15422815) (leaf 0xba16c2684b)) (.fork (leaf 0x1762dc59833) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xea1cc32855) (leaf 0xed5d33a4))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x2023fc78881)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e639c71863)) (.fork (leaf 0x13225c4a889) (leaf 0x138840))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xb5d64234)) (.fork (leaf 0x1762ac4d83b) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x19a32c6284d)) (.fork (leaf 0xfa1b43284d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1a625449883) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1722dc5a899) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e635c698c3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622bc56891) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1ba2844e895) (leaf 0x129e4c496))) (.fork (.fork (leaf 0xe619431843) (leaf 0xc658523e)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 1 5 (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 34 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 6 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1b232462889)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15629c51883) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1c23646a899)) (.fork (leaf 0x19e2bc4788b) (leaf 0x133836))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x2023e440879)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1c234466891)) (.fork (leaf 0xfe1dc39857) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd613425843) (leaf 0x7506a)) (.fork (leaf 0x1622bc5582f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1de39c53867)) (.fork (leaf 0x1762744d893) (leaf 0x124e42274))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x11d88a)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1021c437831) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1d22e454889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1aa2744a815) (leaf 0x115623444))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1722d44c839) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ea3746a855)) (.fork (leaf 0x110a1f) (leaf 0x130830))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xde19c17827)) (.fork (leaf 0x1e22c456891) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1de39c678af)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xcdd94242)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(conC h 7 (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 8 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10aa13) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d21a433865) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1f63cc69873)) (.fork (leaf 0x1822844e891) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c23646b899)) (.fork (leaf 0x19a2b44680d) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xbe16c2b853)) (.fork (leaf 0x1ea2e45a895) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e2344678c9)) (.fork (leaf 0xfa1d432835) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xa212422809) (leaf 0x85)) (.fork (leaf 0x1da2b45282d) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1d239c638a7)) (.fork (leaf 0x1b22844c889) (leaf 0x1398c2))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xb9d6c236)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1da374688cd)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1622a453889) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1c23746689d)) (.fork (leaf 0x1aa2644a893) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1f22e45b899) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ba3646a895)) (.fork (leaf 0x102181) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xba16c0e81b)) (.fork (leaf 0x1e22c457891) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1da3345686d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xc9d8c240)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 4 (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 2 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(bitC h 63 0 0 (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x19e3346588b)) (.fork (leaf 0xe21b43582d) (leaf 0x12681c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13ee764ea)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1f63746d85b)) (.fork (leaf 0x16224446889) (leaf 0x10de14426))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x1de33c5788f)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1b635469893)) (.fork (leaf 0x106a0b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x11620c05803)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1b627c4d88b) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xc2d7e23c)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1be33c658c7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3f43f87e0fb1d43685d07a)) (.fork (leaf 0x1762bc5588b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xb1d5c2b6)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x13623445883) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1722d41c835)) (.fork (leaf 0x1762d459893) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x2023c4768e9)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd1d9c244)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 5 3 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 103 [101, 99, 111] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 125 [126, 127, 117, 109, 93, 61] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 9 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1aa324628c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x2023c4748b1)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19623c45883) (leaf 0x131832))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x20230440841)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023f47d8f5)) (.fork (leaf 0x17a2c4568ab) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xb355f2bc)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b63346588b)) (.fork (leaf 0xda1ac3282d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x10f1f5)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1a228448889) (leaf 0x134838))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1ea3545a895)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1e635469893)) (.fork (leaf 0x1021e434839) (leaf 0x12e82c))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x18620c21803)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x128649276))) (.fork (.fork (leaf 0xce19431823) (leaf 0xc3d802fe)) (leaf 0x1822fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 5 5 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x19231c62889)) (.fork (leaf 0x1d21e434865) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e638c59873)) (.fork (leaf 0x1822844e821) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b235c64859)) (.fork (leaf 0x15e27c4888f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xd219c32863)) (.fork (leaf 0x17a2d452835) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e234467891)) (.fork (leaf 0x1ea1d432855) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xd214424809) (leaf 0x5602c)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1de39c71867)) (.fork (leaf 0x13e2744d893) (leaf 0x12263d272))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xbc5712e0)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1a23344684d)) (.fork (leaf 0xfe1bc3382f) (leaf 0x128820))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1622a452889) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ba3546685d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1822e45a8a9) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1b235462895)) (.fork (leaf 0x18622c41803) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xae15429843) (leaf 0x7a0d416825)) (.fork (leaf 0x1822c4568a9) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1181ed)) (.fork (leaf 0x14227c4b88f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xd219431825) (leaf 0xcb58f240)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 3 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 7 6 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ce1bc33847) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1f63dc79873)) (.fork (leaf 0x1822844f891) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x15a2744888d) (leaf 0x106e0640a))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xde1ac2784b)) (.fork (leaf 0x1e62dc59833) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1c2344678cd)) (.fork (leaf 0xea1cc2a835) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x2023f460881)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239c718a7)) (.fork (leaf 0x1b22644b889) (leaf 0x11e635270))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x11b806)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x19a32c4684d)) (.fork (leaf 0xe21bc3584f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1a626c49883) (leaf 0x11161b434))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1822e45b8a9) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e636c69893)) (.fork (leaf 0x1021fc2f83f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xba1540e815)) (.fork (leaf 0x1822c4578a9) (leaf 0x15aeae55a)))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1d239c54869)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13c848))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xc758730c)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 6 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1d234464889)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1662ac51883) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1b235464859)) (.fork (leaf 0x12223c46889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xee1cc2b837) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x610a212422843084)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ee39c53867)) (.fork (leaf 0x1b62744d88b) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1be17c2d857) (leaf 0xc05792f0)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1be344678c7)) (.fork (leaf 0xee1cc31833) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1762bc568ab) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13e2644b893) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x17a2ec5983b) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ea35462855)) (.fork (leaf 0x19224444809) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe615429813) (leaf 0x720dc1a833)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fe3bc678af)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xea1b432845) (leaf 0xcf597242)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 111] (by decide)),(prev h 4 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 8 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x19a32462845)) (.fork (leaf 0x1ce1dc34867) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1c22844f89d) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ae34c4b857)) (.fork (leaf 0x19a2444688b) (leaf 0x105e04406))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xee19c2b847)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfa1d439855) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1da2b45582d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e639c718a3)) (.fork (leaf 0x10d197) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xb5563234)) (.fork (leaf 0x1f62ec5589b) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x19a32c6288d)) (.fork (leaf 0xda1ac2682d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f636c4d85b)) (.fork (leaf 0x16625449883) (leaf 0x110619430))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x14227c4e89b)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b635c69893)) (.fork (leaf 0x1021f42e83d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x19222424809)) (.fork (leaf 0x1822c4578ad) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1f23a4738c9)) (.fork (leaf 0x17a2844e895) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x11f88e)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 1 4 (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1a232462889)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1c629451883) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19e27c4788b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x2023c440871)) (.fork (leaf 0x1ea2d44a835) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1a233464851)) (.fork (leaf 0xf21dc2b837) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb613425843) (leaf 0x6a054)) (.fork (leaf 0x1622bc558a7) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ee3bc73867)) (.fork (leaf 0x13e2744d81b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x11d80a)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1021c437869) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2023e4748b9)) (.fork (leaf 0x1d22c454889) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11562326a))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1de39c678c7)) (.fork (leaf 0x1f22e45a899) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1b23544a855)) (.fork (leaf 0x10ea1b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xb615429843) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822c456831) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1be2fc5089f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xcd593242)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(conC h 6 (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 8 3 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1ce33c638c3)) (.fork (leaf 0xd219c32829) (leaf 0x124898))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1f63cc71873)) (.fork (leaf 0x1422744c821) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19a2744680d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xea1cc2a853)) (.fork (leaf 0x17a2e45a835) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1c2344678c9)) (.fork (leaf 0xfa1d432855) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xd212423809) (leaf 0x5)) (.fork (leaf 0x1da2f4568a5) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1722844c889) (leaf 0x139842))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xb956b236)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1a23346284d)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x15229c52889) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1c23746a8cd)) (.fork (leaf 0x16a2644a893) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1722dc54839) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1aa34c4a855)) (.fork (leaf 0x3002043f07c0f01c030040) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1822c457831) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x120890)) (leaf 0x1fe2fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 2 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 64 [63, 62, 60, 56, 48, 32] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1b633c668cb)) (.fork (leaf 0xe21b43584d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1be3746d85b)) (.fork (leaf 0x14224446889) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x17627c4d88b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x11e88c)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1de3446784f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1762bc558a3) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xb155b2b4)) (.fork (leaf 0x17e2ec5983b) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x11e23445883) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xee1cc1b833)) (.fork (leaf 0x1762d4598a3) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x2023c4778b1)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd159b244)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 9 4 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x19a31461845)) (.fork (leaf 0xde1a433827) (leaf 0x123896))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x14227c4e891) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1b235c69857)) (.fork (leaf 0x1962ac45883) (leaf 0x105603262))) (.fork (.fork (leaf 0xba15429815) (leaf 0xea1942a845)) (.fork (leaf 0x1762dc598a3) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf21d439855) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xae12423843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622b45582d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16e27c4b817) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xb4561234)) (.fork (leaf 0x1762cc4d83b) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b633c6588b)) (.fork (leaf 0xfa1b43584d) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1b634c4d85b)) (.fork (leaf 0x340580a012223846010) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1be35c4f897)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1b635c698c3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1322240c809)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1e23a4738a9)) (.fork (leaf 0x17a2744d895) (leaf 0x12964b276))) (.fork (.fork (leaf 0xd619431843) (leaf 0xc4d82302)) (leaf 0x1822fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 1 2 (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 5 7 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b232463889)) (.fork (leaf 0x1d21a432829) (leaf 0x12581a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14e29451883) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f23646b859)) (.fork (leaf 0x19e2bc4888f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xea1cc32863)) (.fork (leaf 0x1ea2d452895) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c2344668c9)) (.fork (leaf 0x1ea1d42a835) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x5b036)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1ce38c63867)) (.fork (leaf 0x17627c4e89b) (leaf 0x12363f272))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xbd5732e4)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x108a0f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x10413f) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1d22a452889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1aa2744c895) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1ba354668c5)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ea3646a895)) (.fork (leaf 0x18624c41803) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xae15429813) (leaf 0x15a29416825)) (.fork (leaf 0x1622b454831) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e23bc738af)) (.fork (leaf 0x1be2844f897) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x121812)) (leaf 0x2023045c8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 3 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1822844e899) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b235c6a899)) (.fork (leaf 0x19a2b44888d) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb215c2a853)) (.fork (leaf 0x1e62ec59893) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1a233c66891)) (.fork (leaf 0xf21d432835) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x2023e460881)) (.fork (leaf 0x1622b44682d) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1de3a473867)) (.fork (leaf 0x1722644a889) (leaf 0x11f637270))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xb8569236)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1da344668c5)) (.fork (leaf 0xde1ac3384f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ce2bc53827) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1822e45b839) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1b235469895)) (.fork (leaf 0x2022043f879) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xea1541a815)) (.fork (leaf 0x1622bc54831) (leaf 0x15b6af55c)))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1101e9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xc8589310)) (leaf 0x1fe2fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 2 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 6 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1f23d4798b5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1f23646a859)) (.fork (leaf 0x16224447889) (leaf 0x10d613266))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0x1da3345688d)) (.fork (leaf 0x1ee2e45b897) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x640a813024043084)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x17627c4d893) (leaf 0x126645274))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xc157b2f4)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1de37c688cf)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x129822))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1762b4558a3) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1ae2644b893) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1ee3cc738e3)) (.fork (leaf 0x17a2ec5583b) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3544a855)) (.fork (leaf 0x19226444809) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xea1cc1a833)) (.fork (leaf 0x16e2d459893) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x114a27)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xda19422825) (leaf 0x122894)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 4 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x19e324638c3)) (.fork (leaf 0x1ce19c31827) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f63d479873)) (.fork (leaf 0x1822844f899) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19a2744688b) (leaf 0x106605408))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xda1ac2684b)) (.fork (leaf 0x1e62dc598a3) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xea1cc32835) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023fc60881)) (.fork (leaf 0x1622b45282d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1422644b889) (leaf 0x1388c0))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xb6565234)) (.fork (leaf 0x1f62ec5583b) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1da374668cb)) (.fork (leaf 0xfa1b43282d) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1a625c49883) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e635c69893)) (.fork (leaf 0x1021fc3785f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xda1341680d)) (.fork (leaf 0x1e22c4578ad) (leaf 0x15a6ad558)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f23a473869)) (.fork (leaf 0x1422744a81d) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe619431823) (leaf 0xc6d8623e)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 1 6 (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 6 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d232462889)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16629c51883) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1c23646a859)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1338b6))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x2023f44087d)) (.fork (leaf 0x1722dc598a7) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e234466891)) (.fork (leaf 0xee1cc33857) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x79072)) (.fork (leaf 0x17e2c4578a7) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1b62744d893) (leaf 0x125643274))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xbf57723a)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1021c436831) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fa3ec798db)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x13683c))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1a233c668cb)) (.fork (leaf 0x3703e0600b91682a04c038) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ba3544a855)) (.fork (leaf 0x13224444809) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1622b41882d)) (.fork (leaf 0x1622b448831) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1de39c6786f)) (.fork (leaf 0x1be27c4d897) (leaf 0x13e84c))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xce595242)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 4 3 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(low h 92 [90, 96, 84, 76, 124, 28] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 8 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d21c434865) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f63cc59873)) (.fork (leaf 0x1c22844e891) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1c23646b859)) (.fork (leaf 0x13e2444788b) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xee1cc2b853)) (.fork (leaf 0x1722d44a835) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1a233c64851)) (.fork (leaf 0xfa1d42a835) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb212422809) (leaf 0x7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1d239c63867)) (.fork (leaf 0x1b22e44c889) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xba56d236)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ba3446684d)) (.fork (leaf 0xde1ac2782f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1722a453889) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x16a2744a893) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1722dc4c839) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ba3646a855)) (.fork (leaf 0x12622c41803) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1622bc48831) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12de54278))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xca58d240)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 2 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x19e3346584b)) (.fork (leaf 0xfa1b435865) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1a224446889) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x17a2d44e895)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1b635469853)) (.fork (leaf 0x1021e43b859) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x12620c09803)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13b846))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xc357f23c)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x19e32c6388f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xca15422843) (leaf 0x110a1f)) (.fork (leaf 0x3543a85d0ae1582ac5102a) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x16e27c4b893) (leaf 0x13783e))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xb255d2b8)) (.fork (leaf 0x17e2ec5583b) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x15623445883) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1722dc1c837)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x2023c4768b1)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd1d9c336)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 5 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 117, 21] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 9 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11b64428b6f110510c63d5843088d70894554446987a60b72110c22115511196553870b08c7294c39d446191a20982226c70b155d111e14784c688770f141e582dd155d10c64ab85b50ba9105e5538a550e75104613787030c7a18da207ca3d14510fde329826087eb194435d422982ea08a21f4c3e90fd90fce1ac835504c90fc61ab84ab06910fbe5378a3b13b62a1a1f6c00914ea27ac5258a8a87d72abc51b8a4507ad0fa63b2876307710f764438b6b11150f5e5578a2f16ea28aa1e9c989131609821dcc8971122099a1dbca51155d0ed61df84828767244c1d9430187360e0c17f830104b90ece48b8266875319444c5863687471b145aa86be874312cc23b4201955623ec10088fe873f0bbc175825c86fb0abc16d43759efe3e3a152c2a51b4d0dbe1528da486c30a946d14343854a36821a0c2a51b3d0a5614a8cb4867f0a54659433d852a32c219dc295195d0ce614a8cac85330a6465343378532328a19ac29919410cce14c8c9e86630a6464e429b8536320a197c29b19010cb614d8c7e864f0a6c63e4323853631ea188c00b18e50c3e1618c2286130b0c61043078586307a182c2c318390bf60868bfc855b0ab45f642f3855a2faa15ac2b517bd0b1615a8bdc853b2f3c162829d17810bc61628bbc810f2a6c04342df947a15ac39642dd94a2207c4db42db87260e0a16cc6c5167a1b0a16bc2f904b90b5632586c2857736fc4108dc0854b366c0008d9c85471d243a5874d0e9e099c45688af15750a7e5fa8bf7010b15b40428aaa812b161c04a8aa6853731dc1378c788533326464d8656852f32145738c86852b32a413a8caa821f31946318ae11879002e0058c5118c1002e16a810f058630941508c170576300c1568bf305320a5c14d829f05460a540058f8d1f162e0a005c00b17210a5614a8b9e85470a8c5d4429f853e2eda14dc29b178d0a5e14b8bd685330a945f2410f85860a8408682ad056a30e461d8c291846304c60a8c0717fe2fb45ef82d7053a0a645df8bc117762ebc0878bac85af2f3c2f68bca85ab0b0c150810d189a313c61e82cd186a308c60a8bfd17ea2b545fb42cd987a309c56f8c28858b0b145d5826b17590b1614c8bae858730641398c1a8543043415d8c00821b0b0c16282a1053a0a645e88bd317962efc5e08bbb175e04345d642c5856a2f82161c2ad17dd0aee15d82b5054a2f8a15dc2ad17e10ad65ec800317b50ab65f3826d17d10a9614b82a117a90a5e14d829717890a6e14f829b17690a7e151829f174d0a8e15182a51f163e245c042a580162e3a151c29517390a8614b829d17850a5e14d829717650a6e14f829b17490a7e14f82a11f123e1c5bf42a180162e3214fc29517350a7614b829917610a5e14d829717450a6e14d829d1f0e3e145be429d80162e2a14dc29517310a6614b8ba105320a6c7c18f8116f10a6e0058b8685330a545ca4297852e0a647c28f8316f50a660058b88852f2e5c14aca9f1725002e54d8b8480130024598800a85270024597800a851f0024596800a85170024595800a850f0024590800a800f0024581800a800b0014565800684eb0014564800684e70014563800680070014562800680030004561800284df0004560800284db000455f800284d7000455e800284cf2a8454e8ab684cb2a7c54d8ab484c32a745508ab284bb2a6c54f8ab08497002c54a8008847f002c5478008846f2a14005421d9406002a10ac9fb0015081e41a8006840b20cc0034203905e001a100c82d000d07fe414800683fb209c00341ef904a001a0f4c7fd0005079e3fd800283cb1fdc00141e18fea000a0edc7ef0005074e3f5800a83a31fa400541cf8cda001a0e6c66b000d072e33480068393198c00341c78cc2001a0d5c65f000d06a632e8006834b196c00341a18c66000a0cec62f0005066e31680028333167c00341678b3a001a0b2c59b000d058e2cc800682c3165c003415f8b22001a0aec58f000d056e2c6800682b31554001414d8aa6000a0a5c551000505262a78002828f151400341458a86001a098c541000d04ae29e8006823b14e4003411b8a6e001a08cc535000d045e2838002822b141400141138a06000a088c5010005043e27e8002821b13ec001410b800e13e40024109800e13dc0024107800e13d40024103800e13cc00240ff800e13c400240fd800e13bc00240f5800613a400040f18006139c00040db8006139400040d98006138c00040d78006138400040d58006137c00040d389a2002205ec4c3001102ee2608008815311c400440a788da0022052c46b0011028e152800481430a8c002409f8542001204ec29f0009026e14e8004813309d4000409784e60002044c26f001101b608d800480d704640024069822e0012033c11300090196088800480c7043400240618216001202fc0db0001017606c800080b7035c000405781aa0002027c0a9000901160538004807f0294002403b8146001201cc0a1000900d604f800480630274002402f80d60002016c067000100ae0318004805300c40004027805e0002012c02d0001008e0028029000d00860028027000d007e0028025000d00760028023000d006e0028021000d0066002801f000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2aa43ca8b5d0f310ade15b82bd04b91d165578a530e16190a39dc7a70ad61762399c51909d51cc653d8380810f0214043472f99da1b44677472b87920972284c26b107a14b428442d58d920b52394c3a30cb61b341334727925a24d455d471f88662ab2358c6b117990ad615a8c588947128c7a9471989463d4214fc29f17f11a6e34d8c088e2702dc0c086948e1f06dc57481ba80db03ac03681b885a7385c1698e188d2b09b417786948e0f350c3a88d448deb2ab422189ef077a10ca378ce6d123239ba377cd430eae3512376c6df02e2099c00282648dd7360412c8d7e8dd335446a98d431a8a34dc57f8d2e8dcf385c44c8e188dcb24bc55d46e3812a024c362c73b154d1ad61c08add07111a0e2df87928bc32aac1708393063d17161dc868304cd13b651d8a37157513461708386882f0a0c1d6c4a107f90d4e1c683ad07110cbe5548231044d0c465538585082d0c2622f843684b31f4c55482590fba2a9a17ecaa90472088a166c197032a0972161c5850bed0a862768aae8537195435d429984d6142204cc05f0132097214bcaa70c9a1d2c39f429589a22a9a086c35706a62ae2005c297065e0a5414c82ad192e0a6c18482fd0016043415082c318e631d41668311185231942e28bf686232ff460a8311185231942f08c068623308c6078c21186e31246288c5c85fb0bf46188311021e3112184c311021e0c246248c5f001631d2197ccb719810a5e66b8cd5065e0a5c662432f855a324c19b833f060f32dc65f42ad865e0c1c15a8c5f055a0c24625430798e20ad46288c58856b0ab46238c45059a0a7461642ad853a0bf4619429d860e1ad436282ad056a1ac414e46c5853e2fea35ac69b18151ac65e4853117951abe6c680071b1d1aa66e980051ba91a9e6f0883f1bc51a9675389831d511a8e79184451e49128e2518f4f09223d32251c4a3155d1a867b782931ee10c3e7bb80091ef10c2617e8c37061e1a6c1508c1285fb0c24350829f05f91a8634d8c0e8d3f2a9c32a87c90e851a766a182131a891a6e6028095180d013628d8a9b00991a5e55386550f92119234ac07b00dd1a2613982648d0b0a3415b82768d072024438468192be256c55d467f8e9a1d2c1dc466980020aac334466d91462aea335c883111a14943328267113a2aea332c89b0cc919a613e82768ccf27444e0441f9e02107c78146659142099a331c5a50a1a1422330c8c30ac2155a2d1c5a30b4a098232fcaa70af217e40b287408cbb159c13688c30ae6138a0a3c6bf0cb6051c133465b8d7606a435f464f8faa193c35d465981220992322ce6d1cde14d449b8aaa8c872abc5138b71145d0b5e17a82d683db07b4553447d88fa2aba320c5bf0f9e17da0d2c1a503921af231fc5fb0c3618d630382668c6705dc0bc825c8c632ab4225842c8c5f2b5c0dc462d81ce053c092462b83e6039c0dd462982f201ba313c443078e0ff220cc41908360992312c0ad01620972311c3db07b20972310c43d08922ae230dc5fb02ba17da30ac8fb1555184e24683c5090518460fa82648c1f24cc49c8266888b111455645f581d211ba2f9caad08662c4c21644db8966136a2f8c3cb085917963118625157517362b085d48b97018c132446191a611822e4c84104c1171e55385510caa294c1e989b68b5f3d5425d8f568b372aa43d5859a89473d347a784a3147e2aaa2d0c3b904ce2004437459f95521f2c38587988b3b1eac3ca459b955219cc2d387cf09891666403859789420c5a2cac75d1575164e40a84e50b2327144e58aba8a8725ec2a1458f99e634222c6cd4303f235122c5c67107e91626304860b09dd161e4bc894c88c72a9c32684628aeb15e43a045498ca615222b8cb3b0c0115be55486730f3915b64818aaa8ad327c42154555903e27b42364553955a0f4422c853e8aa32a9c3ea857f0e221322111c2231551153e24b81b88a9b108c55c454b954e294c326873b0e8615fc0e7854994a60f4c2a2c9bb16d626fa2a1c7df09e110ae2158aac8a83178c2f685d68a43229c290442b88562c9421744e9955a115c274453f88562ab229ecf3705163ce2114c7ab0f7a08a4554853b95f2088a29cc81d136d14de1e284808a6b39b41ad8e6e8a673c0478189d113a6099a290c60b130d14765158b651461141e1c28b190701141671f8e548a073ad41438eb689ef3d6427b450192f213fe17b838089fb1d1455344fb878a11e227cc81504cd0a3e1478f6289ef0a3c7b044df89be2aaa27ac5a90bad10463388651082113ce4e68aba89e329d454544ef9496291455d44ed89022bdc23b42259552089457a822089d71eac2d385d689d30ef421544e794ee292c3e88a8a89cb26e45bb89bc8993132455344e38b46155a270c96712ae0e0a263ca5d098d137e18d8b070639137636586cf15751076780841d1e05128e7a684a31e9d136e0bd848289b321a45b78866851f3d741478f5e89af210446888010ffd134e32a89b689a31f5426444cf8e2e1c5413044cb87a6289a264ca53098f195439d44a7919e129a262c79716ca1e72261c89513b221aa260c5f7169617e225fc7110e1e098225acb1d070512c62d785d4894f233413044998306088a245c6bb16b21af2243c893112a2aea23dc80910cd11ce2ea8b4b0ba508a655487bd045111c65238a4d157511be2008b070805) (ReplayFast.packedGroup 6 0x22ae01e80b30065228e3e58aa691432abc2598477113b064c0c8825c913709fc13b48818f821e843cc487f829e054c1f940f781ee1e5a43dc45101da047a43cc14f02a6099243bc083062d21d6246848290e7095411c822a8beb024c03b85f490c3091c118859e90bb11042f847538b6e1d8a0f4c2bf058209720f3c4870ea60ee20f0c1e103ce26da0f2c1e903ca26da42dce7b1cfa14d473088599c8639323dccaa90ce61e943b543ef955219f42e184d48527255414987b907dd215e76e8ef086873b2474e834290ab39cc743484f9c92398a3f8ce491cb91fa670e8e328fcf0aec70347e59be6381a357cdf31c191a9e35786a68fc735246af47e19a9235923efc5491a651bb668e8d328dd7347469c433986723422191c32319c91ac66648ce48d530c8c66f43419992337a199c2f30dd6387a179c2bb0d52382215dc2bb05e60ccc1a08db085770aec6fa42f38d620bcc3f48d768d631a8c3f38d608d471a843f28d4a8d4315243f18d348a9315243f08d1e8a930ce43ef8d0a86730cc43588cf486630c8c19c8ce086470cc41918cca8a43257414385208a7b1b5c0b486ec89c72aa433e87cf0b761e4a25ec8cf0abe09b4382858109c5119e06d80d70a9101462338050820b12f4082429d853a1fc2162c29d18aa0b143518c6a86630a7419886a118ad128e29e84a28fdb14f43f646a58d4a1fb2424ceff1e21210677e8f10906f3bfc78748359dfa3c3a419ced51dd520c676a8ee8905f3a4c1b7482d9cd63a02415ce691d0120a67358e7e904f39a473f48259c7e395a411ce131c51202e70a8e28900f385471547ff867a37fa152cd6b05491ff66b682a48ff735046aa47f99a7e35523fbcd411aad1fd668a8d288017002c68047f3801633fa3f8cc5506610a763f8829d185d1fc66158c42861f3d9c187433f9eca0c3a19bcf671ed50c1e7b28f6a855b0ab467442f1855a339a005c2ad001633aa15ac2f119990ab63f88307067e0cdc15a82ad19291fc61788cd28fdf0bc4667430f9ed20c3a147cf5b051d128e7a584a28fdb3d2425147199e8e1c623f5cf450e3114f6790853c8d4b3c7c29e469b9e361a6a336cf170cd90dbe752836e86c33a8c1b045039d42140c3528eae8a07140c75e46eb9c0a1aa615d8df0867b36ec19e433b9b6e0cea19acdb306691a9e6d7833285770d0435386a91b5a0aec6e146a98d52375a353c6a71bc90a966be82a4864f35ec19343059af20c12357cd7505e50d063f483410d5e35cc3758d828d5f1abc6c847e99aba1f9e6a387e59a621f8e68d87e19a0e1f7e67886b199ba0ce61918cc6866331a416243238d461ac419c83311912319c19146b1996e32e2351cc530d4330ac61f429f97760a7a1bacbb9053d0c3e1ba830f0d423dd2187c30f1ef90dd61ba86a30d423dca351c30f1ef514f629e8f350d463caa29ec53d1e7d1a6e34d8f330d463ca234dc53d1e7919b63368f310d463c9a336c53d1e750dbe1b786a51d650dbe2818ec086c30d843528eb086c3140c75f434386861a9475643438a063aea19ec33d06860aec6e743438d52377a19ec6a71bd90cee19d833d0576372a19ec6a91bb90cee3538dea866b0cd419d82bb1b8d0cee3548dda866b1a9c6f4433386660cd415d8dc4866b1aa46ec43338d4e379a152c2a506661bac6c543338d5e3662193c36f064e1bac6c443278d5e365a182c361060a1bac6c343058d5e3652179c34305e61bac6c242f38d5e364a178c2f1067a0ad4647833485e332dc65e42c5858a0cec199832719150b1665b8cba853f0c1434d829f05e60b1417886b08cd73cb44f78f2e8ccb1d243a6874f0e9619ac40a82670a4a221c332866c87d3001c1f441d38f8e17ec0e986bc81bb09bc07b80dc8fbb08c407681b88dcb39b473786450dc9199e40a86668abb0004422881b0ffd155e136855d0aad01be136807700dd1a0e55487cf0d051f6e4c1893b070d1a1600086848fb309bc1e180e301b9198613686608c5f07cc073862f0c5514de557848d0a6d198e13586628c5309b4049806e8beb09b4314441b883617d22e6c26f01f203722a1c5ad0b99002600485428a03260c28044d78002135a3e9c26d09c510ee1de843a89cf002427344f1801213c2131c25904c50ea613783a88f8b31943068c628143175c5a085dc8137026c05084008f87048457181228f7b1f7c00489f313022a2a208c98b082113162628aa8815709cc055447f88fe2aba23bc477155d12062408aae8e871d0c553473f8e7e2a9a3a0c741154d1cf639e8aa68f77001c3f64317862e2aaa3d9c0010ffd0a2e1458a048f5f001441b44cd852613323ccc79915511ea647e8aaa87db25dc1f641018cae2a7c0804277800209da3cec8ff1555151e00185468f370a1c4c3479784de037218ac31515550c6618c8aaa86370c6c555431f863e2aaa1ddc28707750c7618e8aaa8cdf09d4337479584da01ba019c26b006510ce2198aac885b10b4556442f885e2ab231bc26f0c6d09c6003827083d707ac5534435886a2ab23c0c293150d1dfe5158aae8ee328bc557476f80122a2a3b6ca27155d1dae3cd8aa88ed328c45574767945a2aba3b2ca29155d11e623c8aae844f089c554476384da155a3abc79d15511d463cb8aa889ab1e4c554432d8012135215ac32d056a31b4631860d18c90ad662882b4857b))) (q (ReplayFast.packedGroup 6 0xc8e14f837506450ab61ba82ac85e70dd44ee829f05e51f9e14f837513ba1f9a3efc375053e1f7a350c375053e1a82199c29f06ea27741998e328d530a7c1ba86a8960f0a7c1ba86a31abd0ce61ba829f06710cc61ba829f0661043e1ba829f021d15261ba829f0a9234e23fac00b0fe91a9633586a4894719ac25147ed8cd61fb234dc66b0d3520ce4ef88329063277c418436195460d821b7caa31d2a0dba581c9df1d992c064ef8ed095fb16b42d88260901b25943c04285901a0a145554af981f61e5a015c11f0056049257bcaab05060e4c170831695eb2aa45568441055e088c21680b701721caa576caab04c22b7440286148097114408f8047009611ca575c58d1aa12b9e08185230c7d2b861d7838095bf08e408f49f9903627e23d4c7a916ce1e7256ec8c11186098243dc047048621ea56dcaab05c20fcc26f4ad58a5e27b444143659a8608446a2435d86ba0d9455c43159556020c250831495a32abc3858a550ed913461cb84d095972aa4119822295932a9c52986550e852b1e555839709bd2b16632860d18c52b0e61385ab185115d65558e450a6a15d23c9caa90e162aa42cf87cb16b61e4a560c42d165210ba55fc97312992af603e81f503752ade0768ab6940712845014ab7808e1144094475195521d443b585bb099d2ad66f78df695671cf45af86c4853b1f2c384829c956320e441e8260842b085410e89be954b02d411982228fe70abc1cd84b5896a0e12005c3750fe6002c66c8a2280170bc400549df955a3b0c1e58ec486eb32140778c86853f0a7c28d837493bb27744ef8aaa95473a644b38e9695433db41874a9f88ae10da54ec72f19892a6e01e8443153303b408f414d944228544db4149816a266202ac14d029217da01bc055006e00ca54bc3ab07150fde55385790cbe1b1429583f6952b01fc47d82649527222432d83b89003200440887b294cb29944df4a91872e0e2a2dec5b90b7a09824b4c969154d2a3e01e8032951b181c28a892715172cfc2eb4977954e15e44bb4a898c12182c55d4a87955620342b58614950b02142b584de9507099c292863e950318142bc85fc80a700dc029803294ff0ebc4c183b913aa235a53ec86f10e2146c222811e94e715fc3e94a6d8f6e14642394a6b8a4a1302534c041006513062c284c094cf206c13046c98d92192c35e41ab83561af2038c08f00e129960ff89b6890b12a4242848294c72aa411c846a94c32ab452dc4430859296615c8a4d875e1ad2524c06b04c9272e1dc89ca932f38dc7298e65132d291e5538a53135926ce4d98870948716143a34a419552095411045f982be05942fc4a3f8d92099a518c6cb0d7d28be77d8849132628b67858f0d083a3bb477a480390061eca501c083140528ae6a1875b1a8928a624d84cc8aeb39347308e76858b2a9c1dc867f0ae90a762bf86c4821f0a7408782c4944f37dc705407f955601fc1ac84de944733b40ab8cee86d339b41b48e6e9433099443c804311f9283632589bf039a1b0a505cee11de92826183833e93af0a6c32a89d6940f33b436f8cee940b34646904a0381da06ca500c48f090527fe6a1875f1a89183e736860f1cdd06660cc81610f3927f6076840293f71d040d586c482c715b40b1861493f320143d949f78316063412e49f382fe060412e49e9910e2da444449e38a4a221a4f0cced0dae33ba4efcda9050a36aa4eecda9101a36aa31cc6390c6d275e08d86c293ab260c29283dc932f20b442d882f1d1e20c41b08996934b1d244d249cb84ce171440489b3966e21ba4d8c9830a5e221a4d6caa70e96240a4d5c63704c126a613383b3134f204c48749a58e9e2aea4d1ce651cf501c6038879492332ab415c8918933f029455c499d8772099c409888c93330e5c1c14997906a3b444c989959dca3be478549938d4a1a6c14787eb060e13dc19f411d823a05142fc49918e9a099a4c7c25b157126361c38b11070519c6338867504c1261e6908d36930b21ac5b3886c92f72ab422c853e8aab14bc2aa49778e9a1d024b6c51104c125a63a6857d0e8125162af8762927702d41cb83868a17142c14c4937839e071c3a149298c022d1c2fd49278a2a181c2ed4925955a110c2f949238c0a15ec2fe430988860c2248cc9191559247e2c08762923b258428c856b0f6e175248cc45f0a7d24063d58900922b18142b285d8918b231455349118f4a15ba486c47709662a9a485c0af01660972484c7a511ca1e7a483c9ef085d241613088ed053106460c9819103d1240e3268742920319cc3cf48ff93de10ba47ec12115ca049a47dcaab05020d5418f48f993de115c44148f7879610b23accaaf09660a820f3c3b90eb2079a47ac4d516b61e62479c189030e07a2478c50f053123be12382310f3123b633e867b04c116662cc8aaa91d702542fb48e993d21b3c35f41ef84aa08aa0a3c883110e07bc0a348e58cf219dc13048e38a220a622fac2f9015e17d2470c0e10f2d237e2df87a70c0a15944ab85d891bb057c0b285fc91b7159c30285d891af099c1dc881511192356220842c918b15e43a688bd89fa2d5c3a04873816a21ca45ac4b309761db22abc233016a05d411541ed8ae6155a0f5caa703d62b640f6472b878e1caa458ca53154d22be555887f10f201fc26f48ad81da1144141841716460fea13dc27b04ed) (q (ReplayFast.packedGroup 6 0x3544374870714092cc6235853b1661145e1dc85c50a2e26125ebc48f095e0bdc0c1848297ab12840d94bd3888a0ff41e5c3cb15592f4629481a0979f2ab4225842c9703211c5c04bcd8a5e1f3c32d48a59c2e229470c4b518b1a3532488caad089610b23dcc6f315521f243dc8b5112212f2e3ea86550e8d215e7848ed910ad2f067808f0313a62f025e4c5270d9a1afa5e3c00504cd2f162c085f683e307dc0f88ab88e071c0c38282609667194c31b48db85f61db230ec7fb1666236a30bc6170c3a14ca4eecd71048e35ba156c9dd055a2bc467142ad855a33ea578cced19de2bc466c4bc39c5e0bec7164bc19e022cf478141a18b6223c20a5c14b034209821eac17707aa2be25dfc083048606cc579caf30361228e12c822b044a05d44514bbd8b6e16ec130415582aa054455c403f929220fc1c1403984ca07cc0408031807200fc01880aa977739447858e651df239ec5c18b5a97430b841d78ba0977333641a04bb7955202d411c853b955214ec2354ba1854e2e825dacaa9046227cc1114bb394be12bc4db4bb1954e294c37c89ad13221d0a5d7c52f173d07be0ba81ee975b096412a87409757169c3cf4ba99cee39e43788e590fe12e9e55482330c4a088a5d2c39915712e8e5548233016a088a5d0c39307112e7e3ea829a95ff02d43f947fb8ace18142ed44c192fa1302316c2310c590c7e6a1820d1a890c76555831d15ae0c7a23fcaaf091e11fa3fbc7fb0fee350c6a28d3b1a5e2bfc6964b9d92a222ec4a64b01830608aa419c9ed0b150a36008801705ae0a341d78344906329ec11145cd81ca17321b7c36f10650cd61b78830860b0c1419a42f185e233ea4eec2ad19f920ce5808832867b2c04773433b8676277419e8e0097370cec6fe4b99867637ea1b0ce9106c12dfe05b8b7e8db314d4555860f0dba1b643724b67856e09743958b6690ef08cc05a81ee80b72aac250887680af016c02b499395521f3c4c94ae781fe2b9a55bc243156d27e641c89f893630ebc4d849d5875e2752486c5a70f8218242fd4599900a166246ac91115511c0637f8aaf0e021bcc486488191022aa21e0c6fd0ac61d4a148c3c10522226a331caad055e2352288c5290cc514262888508967b109c59e4685878e0b8c13f86848f531ea455540b181622a3a47ac18d016e0be4314429d853a2a9a2b9c8f51551156e37e85730ab61d4a248c491141e11f2358c3750d612ace5598aa68ed329443b44b978e5624925caca3d0ecd2e4e37f8764845b114c22d822c97232abc3118478971f02e41c14b8d8a2a21ba5c5c1b101d92e262da8b878f921c2c4804b85888210b25c1ce8f06c108d629786ba80b30164019422d846a08b455c4b818a5a051a5bfc0b904b92df645b8aae96f7299413347d38ac21f4a581c233036d0f361e683cf04b91a9e05b87948a071a9c418403586620ce42c78a2319b100c60188035036d013e73b804596063a2c281403f807e013c0db4039807201140db4b1f8bb22ccc2ed4a3f8d9a28fa58ac7cb0f3d215670b88991c31210e70b8b151c310d0e42a83428b93210c2e4447f955e11e458f847e96f325e45bac52f110d2d364bc85f6959f25e44a9894c824f049c56781248ed72aa426a8b4d0ed500ee0d9803b03712dce5538d2d0e0e2dc669b8d4c954302dc0f449958ffe359c41183270a0a0cec4138dfb0d4e383c4188e25106a38ec3528e51051e39945508e7b09ee3a3c3f583610d362c044ca4027804e27ca308ca9b13e507ce0f9861096bb0bb42498482918f192c4f686bd16ba1b02263c4c7154d1d8646388cb04c11bbe6a18d450dde1d8455d46e99aa61ba46968d3696d30b94259861296cf0a34171889a96c71edc5af46758a5a19d4286c50d053128ae51589ff04cd142633a850896bf255c28c85d68cc719d4331454d9e023c0c20f854c965f08e4090416f87a62cba0b5c16b02de2ae259ec42504ca274459e4b5b96023b92582cb0506352d66555828115a52d5e36883a296130d2c58483488b97049401585ca95a72aac18f8ad306312d5614082648b3b2aa4472859c96a71f2c36249bb93822d544dd4b4f8f4e15ac2ea4b4388962d0a5a4c00306c609925a1c047023d2d0607281b2967f1e5c2038402967b000c1334b39848606ca59bc9ed05b91ee63dc8aa880af015c06e88b0966309643a144318a3210c2597ca5114652cb61238b2c8f731f243dc4b2d81c200aa2e1c5c308c12cae3738e2094c7294c3b64a31955202d453147c78f8e28c2591caaf031e0e82590c96112ce2aac170838882e30b8405a83af152105a66768cef02d205c413246358c0a18d2032c11f00ca048258dc5fb168a17fa58cc1b300ce06da589c52f0bf513ee557848d09f52c462208416961f03b4020811e89972abc52984ca961b31440874b0b873e2662551c5bb0cf214ac4714a6793da0fd4533846c862b2aac041831509422c5c18b4a8784ea099a517c95d12ca2aea4efcaab147a2a1a3d9c28515621eca4cbcaa90b6a29ec15e466b8cd628ba4c9c5a70ead20be3358aa313be389c71d8e21132d1fbe33589928d4f2a8c417434393be2a8c1a1466d8cd619b2281caa30a050dd61ba87ee85772774353429f86ea277414f82bb1c190cd64ee83348d470dd414f86a31ac90cee4ee833a8fff27743ff42f186ea0bc215ac3750569) (ReplayFast.packedGroup 6 0x2dee0ba849703ee1f724cac7a7132928365068b7a997f10942138264992320841a24bc3877232425d4ce4f1cc22ea45e18e7685332ef4130852b053132f655387cb07ee16dc0f64cbb8c9a274c4dc4cb98b020f0265bc1ed04c132d65de861a817b02f455c4cb3873a13323f4c39d15711f963f287e89953164449887ae980f0eac6034b93955e28f45c94b1d955e0bb460d475999522c743ac4cb192fa16142fe48338a5e20ca657c0e50f2d204628986070141200e40888028e530b5413385230e510e8617b83a0995b199c1334b6d8c96274c5b6497f99b225fa655c17d0e16088c1188aa89953259c4a98382994f254c2ea4ca593062a02651c24704621d5a4bfc6a912fd1d664b389530709030617b8758817f030405f4ca1817227ca504c4a30e32282264fc36904ca327673683631cdd326e0c38c9492ff163c54e80348edf25fc3b74a8195022a0a64cc103150502fe05f811e969339b473783691692183a539c56114e51b5e36b88c683ff07fc63e46018dae1b7c13343d581c20f52134c7cf0665098e08481070c6a180459d8a80820b350c1068d448203098c080810504d12b9e31a8ae70a462d1e5a38600992f19341334c9581c21e5a649c11902621afa648c9850a2a1712647c0ed13b93236170837c8357072c0d54c8b85ae0e02570c2fb11762b82644c97115750666100819904cd2bb64b08aec990f2c7c2ed851b023d31a6634826684ef09bc328827716fd1f9e3f387e8990b038c56f4c839cda0d7c7374c819392273c55d49bd8a5e193a0fec20703fa26f263fc9ad058931f64448b3b111931ee7278e6084ef26dc410827698f314ac47846f78dee29ca63bc9d104cd227e44f8266988b09442354bc38a6a390a39bc7370e6a26da504c28f09ee282242bceed1dea215a3f5c7eb09ed2b0e2c8863493bb12941fe49958ad62474635811e8b5f2f0c2d789948cd716bc3354035988a2b0c01a42a5978616bc152482f978616bc41747ef8b5e1fba3f4cbc30fd10a7e6228ac313ba0a7a351cac3188a1a8a412cbc3104914165e1850486472b0c19147e7958631143f347df958631143ef46a19586311435046a995861aa2583cac3188a2c1a19ccac3188a0ce2087cac3021d163e622858e8a93311456185488feb31143fa400b988a002c68a8d2a851f16bc14744f78b5e13da63acbc31c6d31ce6228d1098e331146864c6f978638ea047cba515720eac1c44073811e01cc3534c6d847a05440924c6b92c2146c2ea4c69902a235c59d888898cf1f2c31a85718ae217f2630c97d0a4a267262fc97d0a56220a57dc81f13811206557848115f611e262ec5a70c6a177a62dc17d031e0af24c8c74b1321267e0718796924703b424783fc81e703cc3cb43338b4e25f44918a82817710044cf83fd01761002179cc4517862b0c17987e910860cca439c9f710e531662c68d2c8dfb1bf446a4c579a9e346437648db85ca236a28fc52f0c36051a104c2091571142e28f850a8fc31f841824bd581ca2f5262ac9791625314e2bf8c3097df186c5f74b95955e22ec5ca4c4f81da2f52421c8431c0516be2d78f5514be3d5a2d7c5af154d1ba669e86e8989b23b43e7879e9897176459a85dc841b084410682649893060c23f4c4781c603da622cd0302fa3412575caad089610b2386caa71a5e34ec5754185955e1234176847882fb0614554870d02fa2a9a621c3cb0be5310605a839b070513ee55782f7096611da23ecaaf05da13ea23bcaaf08fa11da574c40515d210020f5c65703d530fe0f9870e98771f3c3a84c3989662c9a61bc509099d30d6395842c980714bc6014c3396b63be2618c845108e09823daca890f6a2d7a33ac7e3057516ce2d988470ce930be395842c985b1fc41a14c2b902a222256cc34d15b20d3a614c0ed1849309e1e2848f13f930961218abc9807260c1d789ed102a26ec1028884874b0e946014c23888a10ba610caad078a198a06ec0e501b90cc65618c51158a0cc2586cac31619307e6918d3716a130765cc8e0e983712341e284fb15f612024fec44313f9306612e809306892c9e1e282f7140111f6593847c8dfb1bec37e8260982f0f1423f4c15955a0f144924c1384da0982608c4a1088603b45ee872b0805303e2c2890e981b2dfc1d78bea9817112c2174c098ac209825b6c9bd16da26fa603c3910709301655482311552060c1114c0395560a0c18a4ba5871e2e92600c03d023d011e024804710dd2ffe55487a705792ff61828d4d1ac52fee171825c962f0d1458b834697f303bc08f4bf782ea089a5ddc0e307f91f6636b86bc864f2aac2b58bf081f703ec3ec430593ba0c12152c9dd0fee34f41528d510ffe359c41183270a0a2e644138e0f0a06389441a8e3b17761fba15dc9dd05752fd64ee83268ffb27743fe4bf393ba0a92179c9dd05e51f9e4ee87e6866727741994bf1955628f430a4acf8b522b3a031c5a912ae2532030c06300c20492335c33d0cd63b647704bef92f2051a45fcaa70faa19542bc8ab285d30ba445f8aaa97db2aa433d8682932b277469387f71a760a94502899497d70e4c170838a97d308c40f74be794a6194c5324be592c214642ea4be3955e28f445b877e97c30ae45efc45f0855103e55788bb081d2f76076823113e601ec0d94bdb955e29ec464876c97b3169c3d3879e940b)))) (q (q (ReplayFast.packedGroup 6 0x267c6c1832e9b0b2aa41188aa7155e294c32a8225176a2cc412c82c1099217c40af89bf14ca18040e786bd0a46099a6c1c06101a602240804d75955a35e45578d83154e27bc2a88baf176635d261ac7f3055e02bc0598c34991f2abc3858a530e8a1d9c1e58c8e9b072ab455480b5088635fc6c0caa904722a6c5da4d7f857e0f1c2164ba793e62e9a6bec52f169932ce5568b2908861024574432792c20c9a27ec2af1221127624e8cb2861f15e427e428f851e0c3a6bdca7b0b0d2e7e15f8b9e9af30f142218922952f0e4454b4d778dbe1af25bcc7cf107616fc4bc8b790a5e160a6bac8ed07a627e26b9c83f085935962d58247189523866b288e0973f2aa41668d0c87b30f6c1ec8b9e9ae315fc2fb4b5d82f62d722aac97d0aa935be40f897d15a92f16297861a8a5b1f3c33d88ed177a2f120d0c52d034135ae1dc8c68973f2aa45bf8c048e3314bc41c8d6a84ef06ac3a141e18a2a1c62089caa70caa294c0f0883f1552301413b855104c2044c08b8b9e9adb03fc3514d6b956223b43274d6992f21f2c4628d668b0f16fc2c34d678772235c29283dc86c339dc1b04d6581c204b40924aeb855e2baa699caa904aa2fda632c7e306c12fbe3e7897917dd318e3e78d3297f32e6c7074bb38f9219f4294829a935723b44d5463797f218da2f2cc650bca318a26dc49305ca136a1a6caa709762ecc41086c5012a0d326b1c8ed04c214b43e4829a9ac31f3c55386970caa275c52985791419357e32a8a6495f70abc05b80b90c462f3a19fca5115f50c1e183833e9abb2aa437f87a7132d355e32589b899e32aa437987c90ead314e6298b4c823b25f42c287cb121e0ecc08e8cf09927158430a4b739926099a36acb7319851b4e36986d5157535564b0850f169d354e3d389929a57043c1a04d059c1e34067128c1e99a720fc25a44c18a5e1f54260466d9dc63bd4786869b09460a3c1878cd30cda10747834cfd9bde2c1a67dcc2f1cc933e668c8d210dd6341264dce671cf531e6676816d19dd2c1e35786e719e91a7668c86a10cea316458342099a86351434e820898e733f46764c7199da180467744ff875e13fa637caa90462326c67d4bdd802a00345ee4b2192ae2c8261cc83d0b4a31e23fecaa903062e8a2e6c3c302fe173219dc7fd06752fce5f9833a8fff1ff43ff433797e61ffa147c28f066d0c1e1478306904b31bc4124c2f98de394a60fcc6f1ca10bc61788c72855b0ab46394bf59ad22fd252fccf918e112ee52f84bb154d16be00585ae86cf20ec1b34c0d854e303260dcc2f15592f866808aa897af306c5574bd182f630e25d4cc0b15590efe1df8bd695cf19f45e84aa397c22ab23d9c0f101ea1eca43bc17510ed1ee66958aa88def157c37b42e38f722aa202ec83d1545015e02e805685230b8c148465995ce19623f1cba90ae9052e60f8658822b04540a542bb8fc60aea384c1530d11160e30d83b8898f2a9c38485830f92131a6a5c65316a532066408f0296a72a9c2c28b529a93123c23c4b07960e0aea6a3c081015533966728f009a8327247814d3f8f9234e6379879e9a2b35343f04ae79a2a307a351c10315cd0c16351830497ef2aa41188bf6822304441304b47955208c40c182268c7f18d45a3863e9a6b163c37547e38fbe16343f14d338a521aea66fcb8319bd282634d866d1411101634d840495672a9c52e85850faa19545594d31824a2b340914c7f98fe31f2695c5a70f96340268acd151a992b9612e89f715f11c6631a85a30bb513de1dc8b78880b128c336828f0e320cdc27b830e87ff101457283fe9a5305ac1324489889e12241ce824d0999347e2bf83c09a3b2024448886e9a3723144d68266998f28f45574297968a0a5a098ca5f14a604c223bc6e7198d04c655782f708ed046609881190d79345e5448c4a9a2b1c1c69746698cd20aea344cf011e0614cc21384250d1122862998cc683ff20540ff89c0832730f46628c51158a00d204ccaaf05ee13ec45081930131344e557818f08ed2d465a88aa69a23109420248a5867a3be2332c9a512e21992334ccd70fc50f361e68668913f385c70c88a5113d343e40d8ad498eb271c5444b1790422c5a59ec9d316792cae5958c749a1b2aa405a82fc9a17382c67a4d0993e608aa683c0ed089e12741fe4d058cb216346a6436792f216f45ce435f9cda39bc1af8367157120be70186e7105d31266248aae840b050466c41ff840a07fa681cd6717e9340637987a70f3133de67b8c7098330b5c60c4cff93e6325267ec53d19dd33ee5bf822299eb388463a4cf3955e294c25f864299e314944424ceb830e062412e4ce992722f025e1c9611785339e3848a7299cb32fc7814ae3836a2b8c0db4ce18b1e348a66fc36f008a19aa66ec7cf0469336e0ba87dc99af163c376434f87e60d3a651cca3024d335632689d30a89098e2bc826299a71c6427b4cd181261c4a667ce2118ea39321a2c1c103860d12666c4510592047a665c5230d792e964eb8a0c9457034c0538089174904160828005145533266768cef02d209cc3004cc79cb234ec5028d6717ea2e6469b8d4d1016383c6b18e25060a31bc6fb8825105f382c41746599a461962587c231161d315e020811e8cb334b45b98d3718ad0d3e1a7834b05121962661cd63060906f60f981bc998330f46288ac50fbd) (q (ReplayFast.packedGroup 6 0x6bc0928138829734646928d3b0fee069c21483c902a6356408e8b0d0d6233dc5028d030676208c0a585a70f96328a0a5cdef1732383c7128825050e380c66282b5055a349469d8a051a0637bc5cc8e0f1cb23bb44e481931e02052c66187e2850f1cc40c989830f96052c37683f7198637dc3f182a110923c020d3ccc5056a0ab40058d250fee34b469d845f0dce3b6422180ed18da35fc78a8e831c06117422c8a230cc6341c1fe8401017610b46f784a1050e320c4708e431ab20cdc4118b0d0a0a1ac44138cf70a061bba0a9c2fb154e1c2c4f781e504621e443c18b7f02661cc411589f304d62b742a58be71949047622180ed0486242c08f80c90969044e76c844301da31b46bf8f151d06117c70184591dda11745118cc5056a0ab400583cb142e17c43318d0707fa100405d88e11bde128442a8c831ab2390c3dc8d191a4a34ec3fb8337161a208c358850519ee209c2d78d21140a140c7818d371a062e647078e25183e399473d8b830cd6011473b8e611c9a33d47058df7198635344ff87ee817b022422c8aa7155e294c4f7847708be02f440f81130112116422f80bd103e2a9c5578a5313de11dc22180ed0796100465d811c82270b74326811c817b331415a82ad0016022422c8aa7155e294c4f784770e16110c6478a7b1afe33040d38d191a4a1fdc6968d3b08be1b9c6f78e8314e229dc0768c6d1db23c54701845d08aa3d045118e59017a331415a82ad0016022422c8aa7155e11dc2218c8f14f635fc66081a71a3234943fb8d2d1a76117c3738def1d0629c453b80ed18da3b6478a8e0308ba3d0451183cb0be2341c1fe8401017612841438c831c8623846ac83371046141441385030dde33dc58686b0817b1dfc4fc84a513ba0fec21483c90cce054c6ac8337104602f44b08b0d0d6233dc6908a051a062e647078e25104a27240898aa7130632f43e585a7150203fc59e41138a0e0e0472182d7183e09ac0298e65105a140c089842713a632fc64f82730dde099c1dc85a70c6a25c449388e70f35044e5538aaf14a63bb43858f411e0626fc233811304c22bf46a287350cc12cf63268d8893931b9c7018cc5056a0ab40058d250fee37bc19b88231a7628146818b991c1e38944128e591dda17040c987cb0dda052c1318cc31bee1f8c15088499e0619d43f7c365167902f61e480ed04862a6c4858c070e5612d403b839d017a06c20a9c44301da2a9c22c8a530e16079411887790f221e0c5bf8153026604dc08f822b13e609ac4558c6b010a15840d8826108ce194c212820d0e851bbe7768d2d154e34845028d371a062e647078e25183e399473d8b830cd62d6c0228ef91cee212473087ef1c9a3c2c67a8f031c1627246fb86ef17f92386160844303ca08c44f9813311c22a8411541a7955e11dc553808914a61c2c2218c8f14f603b4636845d147a36143bf824315360f2c0928d0707fa02ec09681a707560e4464a890b05ae0e1a660c089155e11dc33183cb154e1c2c4fc80ed0b4e1f2c6738ca3827223b46514c5393e608aa5f7caaf14f62e5200dc01b17dd2e7e1608b9e97df006400e8a1895f704cc0f249f19c4a209223bc477011120be61e8c5119822b1433a87070d391f8e6f786e71bee3894412882e88ef2aa41188aad088611946bf813308d6328419742a19cb237bc1508b0719f620aa232c44303c90a866f78b070fca30bc3f18e6510b6337a0f2c23117dd05661e48b7e8227380c6968aa71bde11da044caa7011227c45d74089954e044c044846502b205f415089f10caa23b409881e481132ab4554811302fa0a842218231065e03b411180d3024a02e405b80890e56360c03081008227044c4f88baf154d044e55681130cfa119433d8add155e110c1e2892291b30f1449247fd84862d0a089c11313e22ebc5534303954e19544eb82958d8a0a543a1411382262ab208bc9e1140e35aa089c1171552301457d8aa9022e0a845a3825913e211941ec8c49154e30143fe85ab04c625841ec83030caa288450a81131b12225c28a892711b221ba3f2ce030dce1f925cbcaa714a619542648ac913ae0a560af8d88822f119415089ef154e2abc55488c3155a08c43ea8ac9052a15e45298655022e0ae457080b9016e2e5a08bc52f0d7a06ac1dc8c5302062994634811707a5314e300844317df03b409249f593fe1c661b28c72880f1f242df852f0c9e314c5f742a1880e11946c58303095e0a845948aac880f2a9c23289f5080e230c460871911da14bc3278ae715b9362e553846513ea101c55788c3118223b45d7471991861c6256fc44301da2b7a6c3c863110d11e6247818308f1101e5548aad1652110c6bf8d87016e2dfc0718401080e360a6c3caad1652298416084431afe2ed229cc67d11da0f4c29c46a38d46099a6c1caad085a0afc1608cff03d135d6385877e9967090c54c4465955a35e46c18cb31aea27bc5538655155e294c3e4870b0d3e11940af8443191e25846c38d89154e26244c585511ac536264df8a65126e099a6c3c7c90caa145408c89d70f161dd42eb4d85955e28f43bf83cb1312262c1fe8afd035e26526c1caad08862ab45548cb31af22abc5538d7f1b0a05f465580b701722dfc11880ed065e1cac4cf8d83024936165568cb3155235e44f78d7f046203b40928d85016e02e45bf872b13e6) (ReplayFast.packedGroup 6 0x302c5564327864e2aaa320cd7f155914765758aac880b19b4202444f8a3a2aba1d4c67b07510936126844e8bb3276c3c040dd87920372106c75f0419100646084008b3322e465c455d92ce1f6a1bdc769155d0d9e00e801902d1007e011801f02d10a862ec8247190d02661bf883f155a0afc160809913ee0a841b38a7b0a5e25e42df8641173a2aac1bb826f0d2a07a21bbca7b15ce36721b9c3f315b10d9e55682c1057e0dfc5da42a1955a0b0404c82b906ee0dec41f8aaf164612cc311809312f215546488ad481332ab416082bf01322aa441f855d1312262c1b388d3054211821b3cd9f155215744c48599155a0b0415f837306f60d9a341c403149204921b3caa914f60af45bb898b13120f2c3198bd10ece1c941b3824715522aac25088fb088603b44fe806d1a7200e22ccc7171b41157655682c106e60dec34188d10aba166456b4683955229ec6d188d31b421a0a6d1caa9107e29ec4ab858695af110c4688401155601ec076872b15ad368641f82a1099d367e2df8aa89a0b13b43b34ad791a2036407880f50802206c6828aab0f66166456b83fc928b1c0c4a2855f0bce312a6cec46100c52b8e016802f15c515de0768d9c8ab315642bb4d9d88a2105a21ac4410869366e55683c70cc52dc6556844118352c7e3028b1e91532dc4557403180622aaa2cec5610b390fde1fb8aae851722a41454b198c0a056c2ff4031892605ec5558083062e0c6c58c809d006130ee61d8aa89237246c4b785209b33128413f862686130f141844d9780f605e40d94d91912e151a0cdc1091b2104460cd81109b2b0e541c6815487ff0a041ff4af381da12845798c4e9b2705a434e4d918c6a099c2bd85fe949300ac5244d8f954202dc05c8b7f0e56226a54fc3bd05722a7a6c6c0810369362e546826690db2cd44364c538466314a6c4c08106b20c6a6c2caad08820f142164d75955e294c6ba4d8394f62e82689caaf05ee344a6b4caa7134a1bcc0a9462f82ea08c43174bff9552169c5ff44f7907613da6aac95715190d26410881f06910f5e55786f914a60f5a1d4c715075135361828cc29a97021404184309a8339e40224d3d93ca2aea69cc2470f5600aa683c657053934161e9826108c21572642ccc905752c162218bba949b195c0a64a058f9a0fb2341caa911da1a0a313c0ed0c4d10167768ee31dea215c7868404914f20ec5ce448194f61202227c3a7089d21e62218c848a2f20ec28b42a3949a229c151431995562c1418c46599a421c3469e8a048a93110c07688791a61082e24b820a860b2c341ba8ce319ee348c2a4865906092f6e785869b17b5226644c888899f72ab42218d7e99f32abc53d88bb0ec9190604a864099cf17d41ea81e899bf2ab422a843d887a10ba5c6c89717192cf659e826682bb05740a94cc192622a2262ec1030a2a317265ec5f50fdd32066408f00997725f42bd890e99470f2c1e2877e939301dc4e4497b92c2150a2e6caad077a17340f4897a991f16dc2b947ef8e561fba3aac75503cd320e55683bd08b210ca3f2cdef0fc931662b385d297b71fb43f583068aef15dc3b14bc780f61e525c5c7a7094202041238b8a94c72abc3858a629757091c076811e96e31c2c3b6438392160e5c170838296732abc5288bda95972aa40c08aca95fb05f45654a9b8696260c4414a2984862a6a227c44f14511a862218aac8b1f294c2bc8746860b2c341ba8ce319ee0d042c78cf91a321a841828c590fc12a7e2218a9e94af170405a84c493ab0ae44ea4a4d934a22a4151498f8b7e263a2e9c9610a32174a4fcc23d0251275648c845f164a10ba480c5670bbd12763e78900849310fc124849c939303b459c482d955e0f4c416499587a62cca4c7c7cb1a711f8e3e5870b0fc51eb628288268edf295c3b747818f5a1e024afc90b0705239e128898e91c328fc36348bd99d63522450c585154d103e55786ff14f6103a42acaaf0dfe212651e83f6806307cc0188264905b294432140dd82ee0372055c07d01551fbe12e863301b913664b0851909b11f8e3d58baa8f7330c4567478192be29c451c87808417082c0d8479b8f56169c262473d8ad610c2105c20f0416099239aca2319ed1bbe78a869a806301f401841cf838e073c39e44ad895a2ae2323cd2116e2330a161c7cb058518e632386388cc335047804611875e0e2a2d8c8bb05f629322d7c89713a910064c489f887ef1d9c5bb876485bb35345fa420d8eb62f1c10642a191da0682044c08915590a1e5538a5d1a9506be5cc8d04834f145430385d6832716c46aa40cd8c1a03320a9c8bd154d052e0248904811335e4044411d8f962a02089c39107560e1a05ec83b154e1bcc6b44089955a2abc23b8aa7011211646968f41017a22ec45b8e5902261d145388a771db2110c6bf80ed1e2a3a0c46088c305f6294c22f8e031dda1c2c5118cc5056a0ab400586e70296022422f86e713de11dc55384591a5a2abc7a080bd117622dc72c81130e8a3b642218d7f1e2a3a0c7018eed0e16288c66282b5055a002c38387f902a610a41e4811d088603b40f282310f222dfc09989950c2208aa08ecd59023a258458686b119ee349c69d8d511a060cec0c98961154e1c2c2d38b4f1aaa2a343e588c510a6218c2a58c68832737bc0c987cb118a169c5468d231141054e22180ed07fa))) (q (q (ReplayFast.packedGroup 6 0x19c0dc497f92fe1bb269dc3551555342e3d187b11575202e1cb895e900f201c40588431c1d2ebe29789ed0cf623b4441c979103630c4441464f93da2eba301c98312f20bdc5dd4341961a0d022cac58512fa180a11fc67b0c9d079e44a8893047e16540f34c99857e0b046754761850e1d825a8c1570d8d068e5a88cc2833f067c0d1811e977707a435a4bb9821e2ee2596cce319ed0f865de8d7104c10a6e1f08f0083d7122c14d81ea86f30de411141a9835207342a24ae785722ab227ac63509e92b6e127825715712a6641d8d7a913b2aa43e7856e87432abc44e83a0949334ec6a846e19c061b9c68546db99da33bc36d86e11575238633988e09487205408e49fb91ca1f8a1b9c2e106e525be07e896e93c720fc1548ad492df03fc64c477b8ef62ab239cc7390bed22c629a8aaa8fc318d439b47df857236323bdc45f055219b2206c3cb13de10344e04777945e069a0f1c4bb0cae078c14e43bb87560eea3a3c52513c501a64ba87cf1ade35f42978847108a160429680a304c1019e033806902491cde3d38da08bfb2ab422b82b90a7d15f613389910afa1d1a2e5c03b0b9511fe55387cb0b0a27ea18cc7cb14850c4e0428c4a8433182c4b785fc825f1f3c6b640f78fbe16343f0408b8a6217ea02bc0ed0055014655583f3063101360268aad078e0f245bf404d94c2087c02687890f1e1e0c61c808b155a2a8407287970cae09bc55684431a0e1c7c20a823501ee015c4588051154d022e5308379043e2922028c6c50e860f4c39b8260809b29841bc821f149201343bd849c809b298402680e31b4901363508d07043e2984045804d016a0dc42e08219005604946d2883f04de267c32b80610f9e2b9c297812f15ba1aec36b86bd15b61ddc36f8085189618146b5404d80a20132045c2b91559021e4c4881b0f65014605a87a714c20de438083710b8208646d480510ad62a62028c7551a22368a026c0b5016e2984014821f0b82086423f877b009a014410f84a114c208645568aa10d42313c1898bba80a3128410f847f14c20dc41bc87551a2212843bd82191b4501365558da9009a03946d3404d836600ec04280871532022c3d58051155a0abc55086a1165a01343af4da9894a123c1fb4a9997ca31ac3508a989b4f07a45564da5816e07a45564da3893a1a8407686828ef702dc5308029043e1dec3c2870b155a2a9c15f8aa10fde32bc32b89ed046936862b28c4a9a0f27bc2194c47891a0ed239bc81b0e6d22c64cf8c471162341a6cfc48d05ca12cc24143ff989e1284076808100560ffa458cc471161367614185e09b1b0ebc5904d1195560b8447d457b87a615ea481caa70eb6240a5c2cc6b17ca047a51ac03b0d05058e5c28aac81e728d40b140df81be03ca488c2a912212be60728af896e72f345b94cbf8f9e16fc6be41c98392072c39644db84c22ac40d0446f89b62a9a074c48d197e344423780e904c934461408d1097b7123454a46279df220dc5ed427d84fa189a62bc44b0e5603b462b4d89930625e41c34d7f81ca005c675848f00750e961d28aaa858725f41614871808e21c4222811e82c7058c2b6893104cd0ed625783b485670acc5344d578e86057c3624d538462047a6a6c83f085935264f98ba296971cac33145d3923a1edc2b58b4b0ba5351e25284a1091e2aac45d83f681ab03542e488e29a73148c36683a29a13274c6ab4cb9918a26b41628c6899232a9c05e87cb13592a960c18aa4962b1c2c58a4c87859a120a62ec8c90af508ee11d84cc80c725e441d806298a72aac1cb8ada989309643e4846a94cf06544cf496992d20ee22dbc9830b7616dc2978a6698831cac530499d87a62e5a20dc969133903e616082bf01f207a21ffc41b07fd03e607c88a0986b0abc6204b61846234224f1c89707b923e65c9843313de26da27fc2b909fd228612e872b133d223e44b89e28bff2084236425584b2095445085f68b7b2aac170875488eb05f423a457b94a20dec5b0876c89e70f2c4924167908e25cc4648aad0b7a29d4537894b13da14ac0b341d385c22a420b3c81f11060ae44478891112e22544498a5102ce074c215416784ce32ec2bd81670bfd074e441845f11f2192c0e984f309c916f6464897312ae211c06c80d70b7a253223ac4750ed9238e33c88e2883302446a343ff84ca10641ff42c78a360b1c4374c19955e0f146244c0b8c2e3202580c23116012eae3e4856e97272ab422c83d108652c8e142892295df12e460c40a38a5e27b41fa409d813a028c1fd4aeb8c822dfa273c9eb09cd229e4bc88a694070abc33648b58abe312a273c98109cd21b62af8260884321b443841f783ee1082223c4b3116a1184557432d87620cb2210c421088d12b61218a02895312a4256414f81d2053c6984ad7955e2b745c94abd82ea08cc55e4a7d89423632524cd49155d23c641e88f093ff16344ff8aa68f2b169c2b389610c0a177e28c87ab0bbd1b8e1dc83dc8c531e543148aa70ca61f2c371490584c214a448242cf93060b3c2364995848e1e9c11142f185e233b415682b5198a2bbc67748bd816a314a45ccc3515590ce64d98a7c860b0ce418247db81ae26523cdc3391a991e0607f8c5c8ed322f455747559b122aaa11fc23f0ea91d7e3d58baa893b169c24e47258f362aa20d0c67d03411a566a98aa88cdb) (ReplayFast.packedGroup 6 0xf1c1e48b7f0452146423941b78572114c21541b5851202741a840eb8b121a140ed8cd1094205d40b882e108860ebc15c83c90e562dfc01b8507071608a42d48967072a0e3428c8b5f0baa18340428419085e116c22981f1036a06dc075822d07e607da2c4c4430be507de13284ab03ed076e0b882e10d0a344c1d782b90f6e37241e583bd07922dfc60685070716259c28c8dc70e5609ac2d4894d16be157c28c8293082215a423085c904c2200431a864b0b1227644e3886903b613926e4c443057210b22c4c64b0b1226fc00489cd15110a2e5228a4b0a3216a427a8b5f0c12182c2c484dd0b2227641454dc791ea02142394dc58572117c21b4dc38f9e19cc3944dc184b21f3c1104d13955e12cc6894dbf831e2da221ac3bd08ae0aa421a4d0999c22a743584ca1955a07a45304c77955e05ec5014af19552089c650822495d3110c0768ae907f60f2c252837a94bf110c3af49b99372342463b45b78b6e33dc52f8af1068136f611981ee9b7719d40b48cd69b7334d45fe8bd91b6f16346da405b872e016a536cc51158a1aa24b5ccf7144500761d7801d05120dca4a6c39712ce29b23b8c96b129e2532277c4ed09de1dc25dfc4a1177d2a5655582e1152931fe298848a98c71eac2b74b458cfa318a51fcaa7168a31fa393c727147d243e586870c919725cc465890e9b6b34b466b4db3955a112c2164db1955216fc2cf454f957207c42a74d7d954e34bc2c68d4f9a6e0b72576caed1555349e6758a02821f043c67b8a5f15e234aa692cb9319c6297c6a88d23998a34aa661c6b119c233143974cbb8fea32ea5f9c6eb161a1fdc3868bf286472e4c1914c1f9c4e307a617ce27185d209671388249737389461748079736201a623cb9b1c212e665cc880697eb353c5fa4bd99a9e330a178c2f11a492d3e1788d2680170bc400542ad855a3492586c2ad1a4d1bae156800a806b00d437546ed806a1bb2358c0351a4516de58686b086eb2c341ba410f821e1ac2182c3af0b6d03de18280f690bb2174556443b879610ea59bcb3715591bee37d8bd88af715ec557498d969e2ab2441c98d155103d607a88828dfb1bf45544905977a24125c4ca7b171128364c58a0c982f35f45564171857205c221ec43d15590ba646482e891b323645564bdf97be2ab257cc17715f1299e1728c4683ef125c0fb43cf879e299a501cc17155d035e5018aac81ab035c06a4c5d98ba2aba6d7c53104b217ea388c8c30e2111d61e584749aff003c6bf42cf93de0b3a0d0c83d03412dce30d8b72957f20ec55f4cbb8fee32ea6d6c2390a752fce6818bf2997732ec5f94d0b954e34bc2c687f89727043c1ba4b3d954e34bc2c68a4896472a9c696870714911f6e2c28a5d179518f637980db0cee18f43ed4ad1894e2b42311c4a5091e113a23bcbd1154d0ce623b833915ba19f461c4339943a289450a84770c462a9c3e586531aae2ab406b85a70146110c5c9854b10c22ab461080ed078a35cc4b083b916460ce2510c59f11e325c4685462397a22ab2051c67b0f9e028a287c297197111de23b8aad180a2aa413780b701722a84311850e8a2327b411a450f888610b223bc477155912665548231093111de6d688f115ba144450a8a21144a230423b8aa915ba09ac45d84ff016e188c22185f288ef1a841ec847704b22d1a23bcd07154e10b441f82af173e07fc4b0850f0b461fec2198477050a1bd459e4dad877e2aa2478cbd1155914462888bd11559144650e88c311822a9c28889fb180a36b4554451195ba23c441f851091e3230c46088f111ca2ab422183d9085923c656e88c10a56168c4784dad84de2dfc556864108852d664f7845908d110ee1de8abb08752cde225842e9577071c19f4a0d8ca22cda361c48715762794446411b87ea1944361811b141926ce4f78d7c86030abc180468f802a003467589c881df03bc0ab868f088634c21aac355155524fe4b3893f070d05860ad81610e810d561aa8b5890e326cc43848f9903623e2046c08d0d05358e4f68d62928b100413046a78c262aaa046c09f07f901d64a28260804301d404682ef031a1a9a00cc021003208cc0f9807d02ea1c3a6d5caa911da1a526d3c5bf14f6229a6d2c3af09a1368e08180fd0f9219544704d8d85ee0ed26bec4430e3d35ee247892301da09fc675803b0d0535c655386f30f96231220cc1f506b2106216dc013001a0e7c16d4bd98cf62f62539ca2f151916e62dc857f1af91c463888a72981f297460746f592c22e32101c20308cd165e555807b0b2d133637a883f0572359a24fc3b907ba27b429388d6848b127c122839509993256026861097df260c4bc838896ef0f6c64a462b848618aa5a7c72b12492a2e2da8b4e881f2abc2078b7717dd29e61e98aae85230afc148492f93ee03ec12e45db9516176a3adc83f057235ba0fcc75b03f22a9a3b7ce6d125e39ba0dcc4430371189e22180ed03660214150462593d61f4453c876e8c2b2d6c313443d88a610f215bc6151af101660c0817f0c4a097415b803d00b12a965528aa880df27cc0374615850a18526b5c4430be134ee04484368ea71c5c3a945218a421642174c2e9117634ec56c4d5199b21cbc5964cbb8cb2340a053c621157210cc0538d30931b08c41114917922e32ea163c967131906e61e28b2281cf0a14163406781ce)) (q (ReplayFast.packedGroup 6 0x25c4914473955a0f1452d445392ae118454c434591920d12223ca2904b9102e6938aae879f336404e86a91a110e6e04e838a8723190c19c8a32871733646288c3d158a1aa40da437b987a2b141914371954e34bc2c6866886d7185c299861f19010d8e2c6864686a334dc1a7c58d17f90d2e73288291cf6140c5c18614868f34646dc42cb85060b2a193c3cb16710c5e009800f1319053e221814e859b2c8c68c8658851701342e0856e838f0b9430941659556110c0a78bda829b110c56040f994f636c202dc05b1555021e04384011556123417683c51312206c000844313660d2c6758483029a100455582ed078a12340008839103626cc63e8897112205941a58ceb090612ec22180f917a22a9c37c867f1a3628fc39f82e90cae0d3a0a6c923184e1ecc2058a1d029a195c6cf88a1154e2f7414540f989761004555898910362aa464188f91382071c1dc8d9f1ae1021e2008aab10720f140b2898910360004221834b010e0c5c1a583c51366110c200881b085a2aac24682ed00020dc447d80f90b56287422183c5009a0d1c2cf8bd1154d03e65548aa1016e0b341e780f91499021e0438ceb144a28541e289b318fa225c2468a671b3e05344e08aa70cae071c17488a1077232e45ee83271551021e0438922869f0f3c5bf4347848e0d1a18bc34b08861004555848d05da0f140008087160a0974016831706e210b21a5c3c508860b0421643478f4e35ea1a2c957157d0c9e2bc8109020e169c633430d8f9a2f82174c2590f960882145caa90b4e1e4a0b2c28b02ca2c9a0e6c2af0736257a0b2c2e91552169c0be817b154e27b429787cf1312206c52986550d7a270c0e6883918fa0ee42bc858f02ca15c2174c00105160c340ca819716fe07a428082e8861b0bdc20086a6851712bc14542e98a5e27b440d846c85cf110c49142c994a6134a145c9ed01b2206c5e885c685132aa437f88d4845b0b9c5fd4217955a0f1465041f7958a1bb20f9c90b0fe507ae2978b731625076e6318aa8836f110c01541b598a21f14684411b93e2019441240cb955605546ca836b0635031e0578b0a818b16dc6a88cc4813b336469240939a02307c032c8431c15015e1188056807308c4115403781260b9c5e3402185720ebc68984430196031c54f84f30236013404e82e11b7e05c428385a70e6232544b38395071a08c401c8231013a05c415c811b05c232541d78d13009a1cc406385071b7e13cc06584430f4e317401b838d072a259c17083af012623d40108dc70616146c56c834b00ca048414484ab1a5100de0da809d1b7e0ae41d78d13023601341708731018e13cc2838c5d02e21e9c37f8231192a259c2d3844304d600dc6aa89150f9e1bec0db84470abe0d3c06285d4836f1e9c37f87cf0df6313423084470b922004543834e836b1cac492403996f618bc579817503ca12840b58039010a0c343138005003a0a2417489270ad218141338b6d15d1031628d8064813b344c08d804d05722aac57080c709e6110c0768759036e05d45e882310456047c01585a70a3606d417a82f9013a076c51480c5114206fc38741db83b6344c08d804d05722aac57081b717a2031c279809d089e294425d844302ea08c411580ed00562fa43ac83af038207cc144834706c61e742b68561100a028c26d41db8e1e02142ea87790ee61d9204ec2b90886031c08d8bd102ea0134118822b1a2603b408f802b036a0be417a851b0b4e1d6457083af094a1f740d981bf0382070c0f98085018a2284144809d0baa09ac1a387790ee6247c41641b58a3608c40ba804d0eb2344c0768ae109e60ebc3988c95070203240ed84a50fba07040e181b503e5076e0ba8cf906f61dcc23980850e1e30fc1448344836f0ae408d804d15561d646898ae109e60ebc37f8a3d13be06dc22180c71a26046c0268aab05722b843d3856b01da0bdc17c8855131a1e441188a29170906de3988d790ec9046e08d82310a75046e05c80b7131903ae55588c31925031e22180c70be5032e25b825708b60cb2063c3c707922dfc15c80c701d62aac08d89d5019615a44b38d1315c20f140ed8175036e03ac55583c707922dfc06388f50e56046c4ea82b91a260f1457080370ad2032c3e7867303b605d40028c3f03e6085c29781ea836f370c0fb839d0722155c11982570e1e06dc0f841f78b4e18720edcaab147a21543c887cf0ce60b544b38aab0ad6080431a85de819703ac08d83c707922dfc06388f512ce0ae439589d50ad2076c12c8d13045a07dc555853b0196091c135851908e615841458aab059234744198ab0851700cc298858b08020982116c52f0d9107de29d80cb048e2aac31a81f70c6a1b342918513112e151a0fbcc5904cd076e1e383c916fe089208dcaa31a2603ac1e383c916fe2aac15c8ae1018e23d43958037096a15a41e583bd023608a40fb8aab000a202419381da83ef07dc33982330a7507de28c85a9155625440fb82590aad07de16a87290c6a24020edc175046630fa08dcaab12a209ac11485a902ea2f9430e8dc10ac2046c200867082370b5439481db02360a2c51c8a6f13b620320edc5c910060982063c0eb15560ae41e383c916fe031c25a8953010a076c12382330a3211ca0edc0c702ea0f1c1e48b7f057212d429d85bf1a2620c407588a71555031e0638967010a) (ReplayFast.packedGroup 6 0x1e427d8aa70c7a1e942858aab0dfe01140268aad0886169c03f807909f62a9c31e8aad088620ec2f98a7b0b4e1bfc218855f0a5e238c2308261010e132a03fc73105c2341c6b985190a5e238c03f878302ba291c53f83b9070e22244b3881b10da175203fc519154e294c37f87cb0fc632e4343877680f32ab428580450a2e2aac0a782390036314c03c8397152a12541f982e100fe28641268443182e1174650887901c6030c092809b0776055228bcaad088601146e289b309f62a9c52987a70a162aac17085a70dfe01346b987cb0cd232e45238d670aba069a285c4fb0a160e94553450b955a0114221804d182e298467d82c115f62d821bdc441088a0dea27dc04518322ab2271c81508d912ee1708a9101321342196c7951785097e12f832c89031e9c240448d9a1e2ef2138caab072e0b842fa80dd062a07a413f880a808b2ab4022827119f6110c2fa80dd048603b465e81e9007a1dcc2158137025112062b589610f010c260058d0a851726442c741659556110c172848d06aa0e5c0b288af159a1f0a0d7cdef1c061b9c0d74271954e0c240228aad04e21e9407c828b0fe602cc0578b4a851701145568309154e09c41d28aab0f4a03e417083970dfe1f2c5238a53058a110c67d85c9107e2aac170805b01da090c1428871113a27b414589b1127d0e9631e87e100ba2512138c27106122ab42258045117229ec61083a484e309c45558045155a0b841cb807f00b60a042a4427186122a9c55687e10dfe1f2c0228aa3080209c455383090dfe1f2c5568aa314a6110c1e289b31ae632e46bc82850de909c613888ed0902285c3d387570b7614bc32a89ed097626aa240c40108862a9c3f08a3d0f96294c37f8ca31aea26cc6b9898b07a6120465c4271954e1bfc13884e2897703bc3634481977a142a1d2caa706120e94022440b93de117c64843a594a61bfc5ca83a486f7254428b434b9bee1b820c8caaf032213ea0b2c01b02c90c265568443155e0f1467d842d0582102a022c7a100890b8e448880f11110116240859b187a0dd41718aad008a0abc29b8309155631441bd8735161a2b1466286b10dd21bac3fb8d591a060cec1988a230a5e0b841c98389130624342d384811b0614d47228f1514ee3bb474187a71cb230847a08ed9101a0d2c1718aad008a0abc1848aab0b4e0b84240866d07260e244c1852f0dfe1f2c2fb857f059e206c6d5434b86a2162c1a543098ba612ec556848106122a9a25dcaad008a12042d386ff0a3a294c51e8ca3118212ea29bc4810dfe2ffa022c0450902166a186cab110d10a9632588e0808b0a945538def09020b8c7418c3d06ea35645568e59198a288c2db890f17e6340c5cc8f151546380c3738c1d13e20c245558e450a6a144c68088271e82399473d8b8306de19ac022857519ea382c6fb833106a10c2622186410b4e1bfc3d3856b080231ac6d587c304da04e43f782c108550a96240859b06123d0429b8aab0a6a391424087071bde3bb41718e83187a0dd437587a71ab2396466285b7161a169c562859f0f960c345388f15098a2a8c70186e718a21ac4356873d1db20a923bbc6071b211cf633485a70f4e162c1b5877686132ab424085a70f4e0c24043859f0f96287426286f711d90c3653b830c8a6f12045298aad0802169c25dca3d0ad61bfc3d3891d18d6110c67888ed0f86230c09c8ca3182d12065568aaf19f611cc160840a85c70b8c5578d5c85c712ec1718aa70b6a1e9c55684810e7a2aaa25dc85b155a110c1e28aa31aba10cc09c888d155a1bcc4f682e50a6e2f5c25d8c90911b2aac4a98a8b0a361f0a42dcaa7013211ca240c3c505ca12345b4848118b519a62d381070cd1019672c8064854f0ebc1538bea80cb216c0328e648edf396441588271cca14d4721861680cb2e6c0328c2e8da719143b786d28697201c3d98505069521a61dc8c2b04cd210e0228f011e0639dc4e9842716911b4e36986d88fcf380c37387e68f67380c5fc87b2904b02441ac8b08901b18142b28c4a900b0d2454d480387ba22244c18b1690031f2c1f0463784d600f431b8adc8fc3230c68f47cd9bf2382c59547c58dce1f9a202cc2d080907e66a281f91a851efe07e80ff113d1eee26880af17751ece3738d008f432ab422c83bd182d1d3666b874c8d5f37bc67e86af185d1e763f287f08e9b19d43f2441b88fe106a187c74d061d1e4e30b89a28ec318942df8aa70ec21f2c2c28a5d157e32444aa894f13ca35a23bbc7a10f7e1d243dd4773858222aa280caaf14a22f8a138c50109a507ee0fd82708ecb010439545a1956216841304731875e1cc239fcaa714a632e239bcaaf0c16182427747318572141a0aecaa70de61d340ae87368d9b34d41a742c792ae0b1a353cce312d519fe5538a5d135906160be86ff030919a608487e08c8f305c4d983d315762d62317c9ef08be223230fc6ff155d0d466978351154d0446553808714a604443a1442199c235f2184c2b906110d16142828308410aae2da8a7b068909ee155827a8c2f37dc049435199c20d4230acce11a69177e0868ac68127311c04945c9955a257c1e4842c8b832ab422088b88b173c0478186610a66273c3bb4513955a0f1428984728b132abc56e88548adf335465645138322367a280c8c310a9134e1e987448907110c55783c50816))))) (q (q (q (ReplayFast.packedGroup 6 0x3bc00d80071076369c5518c1719f610b44f782c10742057203fcaaf14f62152011c5030b75001e077801b000e2ab401183c50c3d001e03f8aab01de006c4b9881f155a110c41d862502de29ec46486ff0b0e1c7c126845508ba18bc4a78895000e0594556400787ee13b4041800705c2177a0b7caab155a2c7400d8aa714ba1bcc55680ef0816305a03fcaad1546006c03f8a5101de16fc37f88c914f62aac1cb881f02ce1d840b788811b7e15ec2c088cb05c20d2a0b7c01b01de01fc2df88c914f62afc4a782931076059c40f897515560e5c2738a510dfe1b0c1258a3706b605bc17685810696232a1adc8c905261dc42388d04859714d44148c9b051f0cd42ba427189fe0a3a0c8c829193614320c2ce610f7e333a05eca23059501fe5558aaf01de006c5568b1d078a2a9c6b8818514ba11fc55180bd00fe1ae2077c01b155a09c42cc87a1088603bc37f8a51116e28f46518aa3085a305c41f89ef103e317c0a789170c8e3182077caad01de2abc0c8847284e32ab413880ee8697020c1ad84de826f14940a740ef9546006c55386f3155a110c67d85c900362a9c52e86f3155a25f440f8b53050e1f2c41f80ef069604dc4d089b30a560f1428085c28b9311cc21683cb079214044858aab05c226622e1c97d103e2aac1cb82e10b92129c607835b0b8517265558aaf193211f22e1c08309bd16ee4d185748947128c2d0c84109f610747764595809e1a6c7708a2c89df3b84277458b9c061b9c41140d59bde03522bac835170610fc619828f1e1613fa29bc8270a2f268c286c5031706142e41a8c33087e3c2c18384ff8d3610d219ec33d1df513ee5ad883689df2d6c77d44d39cce39f225bce651055126e7328e7c892b1bac3fc44878fea1fe2224c6eb0fed002e00587f6887f3d0435244399e821fb221acf410fd510c67a186a488533d0c3f5441b810a1d8a053c0a715590b3e21482cf0a0d0fa64f4880287872c2440243bb801e33fa1d2c4d3155d0df65688aae818f004c063425f896e097a0d4c1a915510dae5d58aa8864f3674555430f861e2a9a0a6c14d1559008e1e28326803b008c00e427b8f9e1bea07ac0f101e903e607c8aa882f30bac13d403782f200da1aacac11559094e21a8aac806b054401a424588920912120c18716ed07ee1e18af882a316dc35840cf82a2090412980cf03f501e63e585a700f105764be8747154e1bcc52e815c8697223c20d43239a460d42165c32319ed0b1622882ca842b37bc1a541a994ee1f443cc414f92fa11b209bc97d111503be5538a5d0cfe25a206acdf70dc23932061c5bf0f9615ca03fc97310761b8a03cc5250c0e1652022caa71a5a1c1c6a74033981618641b5401b955a01e41de843100fe006c555804500660e941dd8aa680670114556807f00f20f1c59280b500662a8c2188aad008a01e400d8aab147a01fc2738239078e2c941e286ff0796294c3e587e10e8a35d43c78a7113da195429786370d8e21cc07782150d3e2ccc558866480672a9c439803d058200cc5978137085d01fe00d8aab0ba6006c55580ed0b4e01e45568b250ad61e9c0228c6b1aa5006e03f801b008a01346de401b955a011403f807907920f1c02684310dfe0f2c5538a53018610c400d8aa70c7a01e455683c50f4a0f2c53d8a6311a623442e188e51629030e038838309a220fc4c187470f96346c601407f955a01e41e483c7164a0114026801b08621bfc1e5852f00fe008406182e100ba03544a68967010a157c39988f503d20e04483898308da205440d863504c2239431c40d5896a0b040f489f7006d030e00d843100f22ab41e2852f008a01fc01089790b6a20ec06a80c307b901fe2978045009a006c21886ff155a2a9c529863d00fe01c464682e10a3235c42d387cb00ba291c162814f129a259c2af8a8d0b41053e25a8d89087101fe218801b0c7a01e455683c5079629ec03f8a62829301341be4071809a1cc200dc045003601345f4401b80360b84556804508621bfc5538d710f96291c038893b029229644c1883f077214bc1ee40718a5e10c437f8aa70f96291c6b8801b05c22ab402285a7009a1cc4038883f070210ac4c18a43059d01c61dc83dd0aba2a3463489ec803701140d4801b016a2fa200dc045035208e421886ff087e103c53d8aad00f20f2c55383d714a6129446d83c706aa0134592814f003628641f98ad307ce300439589f300e106a60d48aa7008a01345f441a9808a2ab42188a7b0dfe01e41e5843f14c61e9c3e58a5307ae28ec29783eb11be12540108a0512f220ec1ee8895090e0ee439b81a907d1125646f84310dfe14bc556840b148e10ac41f8aa312821b8a21fcaad078a01e221cc83f07b910c603c8aad078a2aba1ddc233016a07ba1d3c04d09fd08ee21c8455086505763e58cb8822322ec56740c389ce29ec37f829316c6224c44a84530c12262c2774079808a01e40268be8813710fc24d83a7047501fe4698a7b1862026a03cc50b15562a9c27d86ff008a013403f80c30b4e01e2061cda509a20b844c181490f9635c441f8a47077214bc1ee4079954e13ec0228aad00fe142c5558171140a20ec53d80790c7a294c3d286ff05261f2c02e8d71131e25e46488a4708c20ee44f2877107ba26946b4857f0222132a04dc5b50dfe234c468846112121adc33c850c80ff) (q (ReplayFast.packedGroup 6 0x2a9c2c68d2f1a3230f40fb86748607293c3de42d9905e1c6433a41c193fe19d20dfc57508e21b3454e803482f3380c3e240a58c0a312a03fc52f0b5225e41814027955a2aac013817d08fa009c05287170e2a01fc5568aab05060e4c15989ed0aee0e4c157872b008214bc55884db058a206c44c407f804e029438a81a108a6336461e8027014a2d9438b870b154e34640628d2106ea0ab432c8d7d1c8a112419d858b0a0a37bc38a84db15622ab47418d2f1a6e00040bc8aab037e16346ac8bfd042a39342cd8cc5068237dc7768e03183a3b646288ac51ade1bb472c876f00ca19d429a8e6100fe140c5c187e5114a210478a8404837f01340df4179955612841de89fd0886102438f40e789422f7465040a5955a0294554802702fa05e404740a5814a2ab201bc81b006d02965548027155602942d5806d0a12039c1e28087097e11ba073caab155230f41ba8d19055a031432c8d5b1a06391465d858b0a0a37bc7018c1d014a01b41a48e831a421cbc66c8c51158a1aa46dc82151c9a155478a8028814b009c0be808f955208c4111403787a627b416440299bee3b6472c876f00ca14d473085031706013c19e4027804e00dc5578aab05ca2ab455783c5088636643b48029085900de01b839f01ce2ab45558577094203b4228828307f609141c982af0bc20b841598357166e0684051845318ae02941c4823d011d039e5568d19187a03146908e45155612840138037009a0dd415686591ab2340c65d858b0a0a0e7c66c8cc50682155429a82d901ce3bb40d78e5913463b6425b833503423c545e88c51158a028c22980351d0611c40e0408f8762023a073c44301da356468c857501cd0e7e0138037009a16ac3d5889c806f009c5548037155a05e62978aab072602e405b8441055e1cac20b89ed01ca2dfc1cf817917de17fa01bcaad004e0d245558027155201b42348aa9004e2aac25080b701721cac23b8cd9187a314456286a91d060dd468c82ad018a19646ad8d031c0637bc60e8e451976162c2828ed9155634843978db9042a37dc7268f150aaa39643b780650a6a39842818b83009e00da23bc44301da366411883fd13e6228414085ca88e30d3c2ba4469861611da036c4a1088603b46cc823117ba015c08f80250e5630444f983fd00da00ec5aa434995520dfc05b80b90e56298219eced9006d0c0e58c8b1e806f3b8419e8a2d0d3610d42518306804f2aac0138037155a2abc1e2857685df11042508b0f17ba1caa01bc03715590ace55582ef0b2d00de0138aab094215dc4568d9913da0acc1818037155612846468d4b15ed00de2bb8c8d0b6a29ec01b8c570f9e23ba159c4a115520d841188bdd154e2ed462b8c490caa31fc159430393da0f2c2208aa714a61f2432a82c906060a5440d867311da131c13687650f850c2e32a89ed0a5e1f5424541c387a60a52013caad004e2abc1e28aab1b320b943b482c108e5009e5558027155a36641b081a1187a0dd468c82ad018a19642348eed0b1a39143738e031bde11243ff88230a0a3b640df8d591a0606bc2aa8e590a6a2f4425b89a3066a3144562859b014633142298f15006a3a0c5fe81c1970608546198e4d1082398421f804f060e3b8423841bf86c206844f684a102ea08c45ee8cdb189e00e40e181c1037e228429780a30582114c1708507096a260c185834908d911a6555803707aa07a40a64361955205d444143438cae32ba013caad1c8a1b9c7018def06ea34641568449018a19643ff88230a0a2aac2508d2119b2009c5548d590342340c22180ed05b227b42cc8cc5068215d429a80e79dda37bc7018c1d042a37dc55481a108d2019476c876f066a393472c8e6106c230cc42089ed0b322a9c52987c90caa355c5648f151ab234b41a18e83132e20ec4ab8a05048e1ec43af812503ce146c26380e710d62f4c14a43439dda3b6468c804f1dc228b477a8a0910ae3c1c1a1853317821fc450383650e9911a6553865513da11a22cccaa715521f243d5836b0ce616b44ce42d9955612841de89fd088610242194027954e2ab455584a10b321f2422180ed04622f74013878f14ee29c44f685bb172e19545298ac907960b640f38d7307fa0d144eb83ff0d3206da2ddc0ed08860ef4650843302fe2cfa013c0ed0462110c2d38aa7170e00ac23284a117ba1f244f680270caa294c56483ff098f149c6bb43ff954e0a5410683cb0b761f72013c0ed0462110c08f8d99077a0ffc0138a6088d3131c23445bb82fe32822cccaad155612845ee82311b322a9c4f68bb51892003c2cc83bd1941166632a8a530b32149424586bd0dbe11922ccc295079632822c3c535032115d66968d37154e2ff44fa8db8818b0dd4062455d969e1c32287ce43035d008e72c853500450e4651e86f914a60e4218ac281062913fe7018def183a08541d044df886a0c1a238ca2d09fd102e0d789a2845f08bc62243a19bee1dbc032850c8047209c011436d86c20cd4285428f9bde396410a8df702ba046c03284b7051d09c621f827086b715743a3434b800e2aa405a800709310a4e4c1897909a109364bc85a91501092e3a389ca82cb1d1c0b28d6682df27bc21541658a1e2a9a0aec6e7173503be37389f080ff3914555804f1a8239b473783690fe20db46dd87e4800f001c00d80ef116601fc5568443078a) (ReplayFast.packedGroup 6 0x1fc555895311762a6203fcaa7004e0e640138aad154e00846628c51158a3a0c556838f078a3c5403f8aab04d214bc4be84010a5909a655588b707960f14528844f1472169c3e78d6d098a0b643d18a7713da10ec4be833f04d20ecc2904399955208c429d80b70172263203fce431a3230f4553858d1a5e2aac556802700423564373807e871f009c55684430be50b6655582d90ed50cf61de8457057214fa093cc3d024d0bce61e8c5105e50c7e3c9850c85a730f4536429f894222b20dbc535036e2aaa147cd1906d232740db8dba84fb340428b42299a3203146908cd9198a0d042ba41c1998a34b40e08aa683f70da411441e593e2046c1698ab482db3b647768b8318660dbc420843f060e10d434d8a2d1dc205b4458804e836f07e418f8b4882bb24bc0098aee812705741fa407f86ea0ab406286591a0632ec6908d3717fa201c4bf86751bf2311c08d8eed1cb23b6466c8093096e06cc67a829f06ce007c50389e1169201fa0d9ceed1cb23b642024149880e16e45d7412798a22b144bf4027804e03be5568aaf140623cc239406785ba36dc5fa4061806e03ba013c06100ce009c3888127080223b2093c64f00cd03be0518d6280ff1a2428b4067954e2ab45e8855500c201fc5b28e031a3230f40628d2106ea0ab432c8d7d154e16346978d37158a31444bf8d1517f2019c224833b0b1603bc0138da71d0625840d085a71e2a3b64051840104c2158432e89270a6613fc77681fb024d01fe01380611e2a30f41ba8d19055a031432c84491a4235f419d858b154e16346978d37158a31444bf8d151c062fe4033807f03422ab41ea812680ff369c74189610342169c77680a305b210041308ed90ac2197403f828e824f2ab41de80a30802304c650407f924e14ca033c55500ce2ab41de82af1b65019e030802705b23b6403084e701463bb472c8aad004e0abc7018d19187a03146908375055a19646be8aa70b1a34bc69b8ac518a225fc68a8bf908920cec2c580ef0f9e14bc78a80670f9a19d46ac817514c201341188b7b175200e412b824f00fe29ec538878f1d06052425a83a31c860e641c786d30f66153429b407f809a1104157849d03ca315c515826d067a12d2033c06109ce3bb472c8e031a3230f40628d2106ea0ab432c8d7d154e16346978d37158a31444bf8d1517f2112419d858b01de1f3c2d38f15155a009c0ae806714f629c4741807f00da052442c407f9cb2380c68c8c3d018a34841ba82ad0cb235f4553858d1a5e34dc4bf8d1517f2112419d858b01de057425b8ed91dda009c66c8d5903b619d46628df9024e0194503807f02d9049e72c8eed1c06346461e80c51a420dd415686591afa34bc69b8aa70b1a2ff45fc84490676162c077802719b207dc6fc86e102ba01941fa84b702da3c0478186610d1239844e785e506ce0ffa033ce031a3230f40628d2106ea0ab432c8d7d154e16346978d37158a31444bf8d1517f20574013806101da3bb4224833b0b1603bc3e785a70a5e3c54556849d11de049c36b80670942351c7218e831c9a01b2033c441023e01040db827d0c66019c01d81b304ca0214002863512c20a82204c8ed073d10160328e4d1cc205b21ffc7e71c9d0fd672c8065096e143216cc7150e2e100426d41c183820b621cfc9ed07ea25121b6ce6106d90d864f686c8867b22ec3dc42ef955202e4112406180c22ab2114cc9d02d105b62818b8318662104286843f1e023c0c183842713a610d45a4859480c3110c554823102da01843208af104b20bbc1bf80b701723102036c4b71db23984269806d0a1a39b4737836919d105b603083bd14c20b0415f837f176904062d486450f6a1b92036cb831db220a402783350679018661e83751a320ab40628d5b19761964681858b00da390c2828aa9004e380c6908cd91d063c5411889ed08861904578825900c2110c5548641077a0d5421982c1176a27cc05b8415114101867768c510a5e2b1435481bf17f21ecc17780b70172086c450872b18362bd432b84330eb637bc10a848b0d7a034c6fb8e4d08ca01840b6822917a20402177caa913da08c4047853b176a05f4553855104d60c2c529865507a6101423242299db2396403284b71cc22e0c281850d10860cf20bcc64b0fb101b60368aac80ff05e463d406d955201b4157839f004e2aa44f6806d00fe0bbc297836113da14bc07a81750a3208a21f1cf0117820f8c0fa8a7c873f110405b80b9183508a62d485b304523704653883318110d8664682e1055e0e4c05b80b917de1cac58880e51b1e208423642ef86162a9a03fc2ef0aed01b61ff8c3d06ea346415680c50cb2356c6818e031bde307465d858b0dce27c40138961073e3bb429a8aa91a42336476c8dbf18a22b142aa86a91cb2209c036872f061636e41b882151bee1f94032833518ca0d84741883b12f201fc3a38f150a66142a1b0cc3d06ea346415680c50cb2356c6818e031bde307465d858b0dce27c42aa8d2119b2314456286a907fe2aa4036872f1b72085418583710fca393c6df8f15005101b6554806d06c10ffe554839f154e195452989ed09421f54185806d04622f740768cab08ca2cc40db84c707fd1016263829485b3336416c439f955212845ee85ba86ef25e441d83768693068453d84530e2a2fb20a4c2e102910bce56282f283ef))) (q (q (ReplayFast.packedGroup 6 0x3b64696854b07321bb42868bf5081507062d38cb10c12161410c8a5112fa139c2a582870666129c2c889a7124234f419f419195562aa40c881c083bb1a145bf873083232aac29a82e107c639146f78c3d06ea34640fb82ad005a2b1462880bd0cb21ffc6ad8d031732141455484a11a423bb476c8f151546380c0d78c1d1052079c5118d331b3209141188bdd154e2bc41f28a5304b609440bf821b01ce07a418e8475085608141698db91bee085472681dd11922aac7418507004606441958e6c83cf39146f78c3d06ea34640fb82ad005a2b1462880bd0cb21ffc6ad8d0317321414555853515522a8c0d788291c06307478a82e107c612846908eed1db2288c2218d331b3209141188bdd154e2bc4529825904b609441f2817d02fe27cc07381e904d60c7421589070a9608141698db91bee085472681dd032225f42c28a6b1d0613c45d6883b14de252c46e81e718d10f96554823115e2110c04780b90e56228409d871e87c72aa40c18aab078a00b41978d9918de04ec60b406391a6018a1d9c5251b210eb62d387ab00ba2f94267859c874f02141238af2868b1c4420089610e16139c28c805d11ca13ac2ec83d304c2182c30484670c722b0a155ce451c9a2abc155819114f63a0a196c83f10760e020b0c0ed0b4e1eac02e87250a961a2c196816115560d141d6416191220ee431a816118950e667808f030196274400182670c6a05842ee438f8766303a1b6c4cf10590c76555841f0a9a0a6c086838d06390d4e5e0851685573914726882915560aac0ee42cb9bee08540ee42ab85563a0c16541b992c20f1450d81b9184e26cc5c6856e8247146c28c85150e12048a138c5b70b363312107c1b717f9032e3448ce504e2069a040caab01da12841fe82810b4e21842cf81250d060204065820f1715099655582e109421d5468882648693128472142f3809a2fa2109c21311cd0ace73086e7199d09c64b089670b79019e68c8d3500cd08f655682a91b0908a65558283072615dc159872a84472a9c3858aa70f922e5a0fbc2ad089107c64b085670c0a0a820e7c2470f5604920dfced91936213c5c1804f18663b844208a2d04e100b60138aad005a0ef42fe412787260aca08fc2d9052901fe55387d50caa122c2918294805b01fc0168aad038201fc0168aad023e049c1e583c7079206fc55387d5004e2dfc3988b890caa294c15c82e10c22256428c85691abe26fc2458523052a05f4111824709ea15040e741c1955e060c23e41bf955a049c1e3807f07922dfc1e5811f154e19545298027057208c4655856908ca312416c8294824f009c492411f80fe2ab4010802680ff009c556833d004e01fc46c8aae80ff2ab403f83c5004e249203fcaad005a166c55487cf1dda0dd468c82ad018a19646ac8d031976009c2d38ed9057224941e5807f15520d2408f407f954e34b434b82290e1601fc2c28579100e2b2478a8e83024e2e841d78b21038237bc6fc8b07188e046c1d085331782069c1088b8a823f2ab4013802d155224941e48d9901da128408f82471b2e097452f80250e61047e61e8d19018a348466c859b198a0d046ac8ac5004e00b455682b91552169c49283c918a206fc77687cf023e35b45288e830796110c1ba82ad0cb2340c65d8ed9098a19ec33e88ff1e2a10bc2538ba11bde2e6411e8a7714e22d946fb8c47023607c42c085590fa614cc72286170b0e393467e81f70d3a357c63841f194a21f3c4768539103a192c359840d0c7e24a448d81f0847b0dd468c82ad018a356465d86591a06009c556802d1552166c2d382b9124a3bb456287cf0792047c2628ba11bde2e6433d867d094e3c5422188ff14a23a0c2c68cd9198a0d0476c8d210b3e0af423a8d2f0e2e34dc29c84710c961acc3558df719de311c08d837119fa1abc31f82f30212393c1f1858683e318242c8411f9d0600b45568245004e0ae461e8ba105c20074398835318a20dd468c82ad018a356465d86591a0637bc5cc8d2119b233141a081bf1bee311c08d844301da128476c8f15087a10bc22d81f115c62d9c012811f047a2ae42a684ab074220946c98cfc80ff2aa453d870b0f92298c1f784d50cf61182016caad004e00b403f428d81da28d20efc3c505ce309c04f844301da123c0c18231146901fe55783c5124900b60138aad005a0ef42fe402d805a0c2c03f41dd9cb23934032836c80ff009c556802d00fe07745538175155a009c22181de84d308c457a41df862e2bac04741dd8ce600845538a530caa1c2c3e48d57057215a45d285f1088501fe2cd802d955a009c0ee807f098200b20eec3bd08ae0ae429f402d804e2ab4555844300fe09a4279846501da08c408f81dd0b5200b4529870b14f60ae432183c5085900b601689530caa294c3ea892505720e3a0eec02709e6195452987110faa0ae42b481dd057219543858021009a0e9c5a28d6115c21e3c26541dd873208c40ba853b17ee009405b81d903ba077c14688a087330b6414a8cab004a02dc4c6438f888603b408f851b0ff615a42178a65137e0b640448601052a099c1f286bd02fa073c2f18626805b08c407681750a760cbc01281c5037600b44c642d98dbe332a134c027155a0ae403f8aa90caa2aac3888569168a018203fcaad088601fc554823101da047c553853b004a009c05b898c80ff) (ReplayFast.packedGroup 6 0x100404980ed009a08c417984b5154e0d1466640939ab232ec6818823012610044b08b650b4e14643d5805d0e6620444bd88ed04c21d5c31c85eb0bd2138c1334093998a0cc41a38bf913e2024c4b085a70eea23b42b088c30ea6150c29782a10bce214c6c3409380f202041b887cb098a04e40e740819bf21f3404940799e020f7c040406d88a203b4555822909420914020832710fe27e408640678a3a2ab41e480d71b362aa4033823116fe04fc2354067955a0abc554826916fe29a44f9403f8e2e233c3b64033805a00cc3d04023835e008a019c033155900d62d38f011e06198429989cf12de23c40d3403380da00cc01f80ed0b4e110c0f880351ab201e45e8806680db110c55783c5140623cc21640679bde30f41ba8d1903ee0ab40168ac518a202f432c87ff1a4201b45118cc50662019c5cc8db91bee311c08d8f151b4e3a0c5518555042a37bc6fb8c470b4e25847768ed90ede13fc0d985331782390c0d381f5171501e668c802d187a2b1462880bd1a4200cc01f806d1446331419880351ab236e46f7837503ee0ab432c87ff00ce2e646fb8c47023601e43b78aa71e2a03b42d3844303e2369c74184e71dda3b6455182150196294c221848f078a0b9c2398c271ae6027c47981b910c20a32065c4ff03660d240404079954e1c2c529847f00f102060768123010214cc0e7815702c101e64be881f116e01e41c740359e2a37bc61e83751a3207dc156802d158a314405e86590ffe3484019803f00da288c662833100ce2e6401a844301da369c7418eed0dce3b6417981df08ca015c6a98aa3154e34b40ab851b1c06294c38586ed02c23074344810513e2345427f897d103e22dc23f838e80db139c20089610a321eac02e87950bb21ccc2a184cf07a60984305860911ca18e41dc8635102a20242c884d90f5e2764660403f805a2aa4073802d1a66056c3738def187a0dd468c81f7055a00b45628c51017a19643ff8d5b1a062e645518e03183a27c478a8033080234845538d2d14a634dc01f8e43035e032c2d285ab0b52168c25f82251d06194c12c8d570622396403640cb987a0dd468c82ad005a2b1462880bd0cb2356c6818aa3007e390c0d78d211a5a34dc28c815b0dce37bc0fb87ff1732380c60e89f11e2a00cc4b08eed1db21874065803312c21874553802d155210044be881f116e1614607891319f608c4578825904aa2a0c29584bf08c5032e72c84b700da3a0c41d88a712f229bc53a80cb09861d1c08081f90a662ff416540e788ca110c67d823115e204cc60b842f0792039a0b0c6070765039e1608aa1176901b625b8eed1db201b4726821517fa06dc1b28352807f34640168c3d158a314405e8d211a5a34dc0198aa70e22294c0ad86e71bde0dd40fb82ad0cb21ffc6ad8d0317322aa45518e03183a27c478a84011dda3b6417080e70b4a16ac2d485a3097e0f4c1128e8304de119c3298cf304b2096c12889371aae1b1418883b9012a17bc2f6871307ba07a4196803f08560eac1ca84550a9a08240b040e7894200cc5538711005a2aa4551840112c218742218cfb04622f7457883e504b2086c0be817f13e6039c0f4826b0796241c130854b17ce032c652850682c32ff427f415b955200b40c18cfb180a02dc1f240cb907625e41254033955600cc557847d078a23cc216844281033c0478189d313a218d44e786610b4e032c2eb8c4b0006056c5174033888600b451180ed1c8a37bc61e83751a3207dc1568ac518a202f432c87ff006635646818b990a0a3c5455585350322139c2d38d211dda3b645518e03035e307441481bf15560914221802d01da00cc17081910b4e12841e28bd1184e0b9c23989b3182e08ec6b98aa7050223cc22e8a530f961c2c43a816118da0204146810d0952286c123838d0cce335418d8635062506fe0e0859b198a0cc46dc8df7042a39341558c9b1e023c0c3308123066a274c4e889cf0c6a070c55383710fca06fc741895709ea0e9c15041c38b4e288408e41c19c8a37bc61e83751a3207dc156802d158a314405e86590ffe35646818b990a0a2aac29a81af1052380c60e85a71a423bb476c8a7b1d06166c66283311b7237dc10a8e4d0556326c7808f0302da274c4e88e61109e39643f2897d023a0dc20adc7c10ae2056c29940339e2a06442d38aab09423914016804d1546110c6cc82f317ba2a9c529870b00660f145808217182e04ec1204033806600b41798aa70e16294c0268231114603b45518f150a6a169c2508a7b14e21de43c78e831872070c553870b14a6013411888a316a6070432b82d2838739640e18cc51aa6146c0f3403380662a9c1618b53050e14ac32b82d306f900ce019826b00ba1cac5b084650266305a019c1910b4e0134016823111460bcc55382630e16110c51180ed1556391461e83751a320ab45628c51017a1964690854b0772070c662862d08ca015c6a9833102ae099428d806712ce06bc0198e831076114c126820310dd00ce72c85a7154e098c3858a530dce37bc61e83751a3207dc156802d158a314405e86590ffe380c41185050a6a139c2508eed1db2079c01187b10a6600cc1d941c3954e1c2c529865513da15442978da303850b4e1e583bb01cd079e3738def187a0dd468c81f7055a00b45628c51017a19643ff8e031046141441380351dda)) (q (ReplayFast.packedGroup 6 0x7941d080a102da33f2001c08f0b4e31446978aa7057202f40198def1556391478a8bdf19b203141c583090aba34dc6be87ff173214140d380030572023c01980bd155e169c3d386ff0f9e069c22184bd14a200740388aaa803b1a540d487991b56249447f8c430a7229c4466881d0c961acc65189bb032224a451b81b28007008429a801d1ab2068c00141b7955e12f41e985008367271454441a788ae0ef429f415982a21b540ac879a83331f3c0d0852f0802102208dc31716cd023e047802c814b0ebc645408f814a046c04c8aa90d422ab4320842d07922dfc047416d99b22b146288c3d05761064639411b817a02940b6811b155905b605e80a5155a05965578aa714a619542d48d550faa2ec454f82b909e615a4532411b955e2a9c529844310761be42d48d55024625e408d88d70772099c4d989eb16d6241c4f283dd07960f2426b837f03d214ac1eb83eb05d2265413682611476345c329871d0e8504f655788bb147a13cc3bf41398aa22ac40ad40a5827215545568aa9088619040528d7307922dfc04740a5817a04e40b28c51027a0e6c66c816d0dce380c6ad8def06ea03145868449066e208c3748d03183a27c42978aad1552110c32089ed1e2a3a0c2c68231065e023c12c80b9016e2dfc60d88a10e56037c1bc865703b207540eb848b1a5e0f0c02b8d3707e62ff4052416d955a2aa422180fb06aa2a84047416582722a9c3ea80bd155e2ab455484430c8227b42a8815b156209bc5bf808e82b72a9c37c8ac90e9e1d2452388c50772294c264852f0e7e059428a86070a8e26042f786dd14e5019610a806482b30d9c00f837282732aa45568317124a0f1c5bf808e800739644138def1bee311c7768ac51db23a0c61e8617134614340b68f011e06398421389d313a239340018cc919fa1edc0ad40a59bde37dc623876f1556174c6628e431dda2b1476c8c3d014206cc7808f03027233f2050cdef0ede37dc62383a10a1a33f45628e591bde30f45558e430ba6185c66289a303f60aea036caad062e249415c81dd078e2aac5bf8a3d15c2328a032cdef0ede37dc6238eed1cb23b6403283a102da14cc73085150c0e39340508e448007029472c8e83010214d4170806d000614543038a8d07e617744b38a8481032aac721856b12c2249c040413d955a2aa42218641027a0564520410586c205e4232410182121be408040e78de61d2c3268318817b00b408280e7155a02f42aa8aad078a249208cc65513da1b1a05ec01b140629dc50d8a1317a20f1417b8701154e1f2405e82f7091e0ed205ec0bd0b4e1a7c32a89ed0a2a149c3a787490a8a046435e821d145e176a0c8c6690f9e1a8a0b0c6691b15056e66282ba827310944e88c84820b2ab45e8802d0272048c0824139827220fc2394139805a039c0828a1f14262aa45568aa714360bdc0b08965166a25743ef81390c0e1494221815b08e6190416081990e8e02dc4c088a10cae15140c887d50e8504e601680e7020a287c5098aad0272286c0d3826682c300b40db8161151906de01680e7020a287c5098aad0272286c13381a7878a110c0ad88d90e3e27bc0ff4199858e0d6a0c8c2a3134a08742a341618b5612620adc3bf155104e64bb8259168d02962b280a4820b280c55640e980ce1512073c105005a039c0748aad17a20502074c0e9020a00b40738c15155a021c09c41418dfe2a9c3e48a4682731bfc3d385a7097a3132074c105005a039c60a801b01d20bdc2578aad07a22802074caad17a22ab41e287a70886021c4f685a70dfe2a9c3e48d3f0caa294c4768d5704da157c6508c4b01c60464133848f102a26e420140e781ce12cc0748b5d07b22ab2074c105005a2ab4555856b12c20ce451e82b681cf04140168aa70df2039c3ea8a4681cf2a9c2608aad078a0bdc0828aa702b6294c32a8c1513da021c0a0802d0df21f5422180e7159235cc53f81390c2603a44c58aa70df22b243a787490caa27b429783030e7e058435e86dd145d058655386f90b462a3439f40e98a8a0a541a6800306b203a20adc3bf1551050655683c5027b2aa460b8cfb14c2050409e82c1044202dc4504139955615ac4b08339147a0e440cc820113160782093c891077218d46d04123954e1be45298297148d046e3028aa70aca231412c82e91aca089a086ca5d0caa1f242be410594062ab2080c6550faa0a2a073caa70faa355a072c55f0961032e4768222817b2a9c3e4865513da0a52054c8ed0d8d00b60168aaf184200ca033c635139a019a049c45d04bd0206307882700d901e61e3816280db3b64299889f04f9019e63a863480a301ec028403f81ca05fc3cb402d805a00cc033806d1b4e3a0c07685a708a22ab40f887a10802139c77682af18423c5451180930dce3b6461e83751a320ab421685f10ef6241c3a28e03154e34bc59e858d05e6356413883ad1976340c6908cc5104634dc5fe8bf913e200fc198807906e2020201fc401103e294401f814f0a560db2036c02d00662ab4114804101da2aac250845105060fec1578393058a02a406b845d00d9027e5558283024d024e0198451005a288c0768ac50dce3b6461e83751a320ab45568f150f42308428e877b01ae0abc6b58eed1c0627bc22a845d012600cc016877b0aa9024e03385a714f629dc7418c51017a348432c806d03e2) (ReplayFast.packedGroup 6 0xce3db851912ae0392012c907087610b2001c0250aaa000c0774029832e065410b40038052000c0bd8029006600b40128aad000605f45538bff143a1bdc0438daa806700a40c18002805300a401687a700062abc0198aad088600d40228aab003a146c28c819e808b2abc0168029003601146ae80250dce380c1ba80c5161a11246f78d59066e208c74185350066041c07f853313da05044f08cd91cb21e9c001817d0f9e166c29781ab034a3c5466282df0682391467085050dd2209c68181af005e017c55684430c820d54160863280bf3bb476c850c808b00b40148aaf006605040ba8002806b18ec1d44033805a00a400d8aaf00662ab401a8aab08020114221805f107e2dbc032405f8066017a032c0290b4e01b202fc0290b4e017a022caad08860ef4022883f0859011601485a70066017a01ac02d0052006c5578033155a00d4221804500ca20fc41c8b6f0b4e01b2032c0290b4e0192036c029005a1e9c001817d057a29c453b802513da2ab40d080a30a5e36ac47b855f189618d43058609102a164444289c1142201d2032c03300bf00944f6802d00521e9c001817d0cd2264c0938c7d18d2206c30388b511d901165568443077a011441f842c808b00a42d384b9005a00a401289ed0f4e19a43e7852f024e31a41f48607012a15c201acaaf005a00a400d81a1006a2ab422183bd008a20fc2164045805a00940148aaf154e1f244f6815a806b154455389ed07a600dc06540338006017c0168029003627b45568aaf034201143c7878d0cf61624555844305c200d45568443004a00a401680030f9227b401983bd052210b416089f702b500d601a8a5313da00a4001821f005a062c0c681e90be213846af816080bf05d455340458caa1f244f6823480672ab441f844306a900a60018aa903062aa400181750052130455340299552000c0ba80291ab63b645568443154e195401289ed0dce380c6f7802d0e0e0dd46968495066e208c78a8aaf000605f42e987d5061e048c662815b09ee16dc019883f1ae63a0c58682cd008a1b542158355183a022477689f1053613fa014caa9000605d40148aa7098100a672280250dce380c6ad8def187a0dd402f8cc50b6e2c34224833710461414554800318a20cc45628cc30dd2340c4f68f1502ea2aac0128e451bde380c60e8aaf1ab600b455386d50faa085472680291d0620ec0ad405f9552000c0ba89ed155e00b42088035954e1f5401281390059009601a85a7006a009401680030f4e24742b58c6b155a110c0cf403580062aa40ba8aa90006060c012802d000605f45548aa7155e294c09e806c804b00945564033987a16dc19881b4804b2364012402f9cb214d44d14025800600cc5558731005e00d40168aaf0b36110c08d8025033d00d655580330006077402f892480672abc01680330b6a29ec3d38d5d00422a9c69f867b0cfa1184032403380062aa40ba81650059000e556808f000602f45578033006901962218c4314c500d653d827b06ed008e38981e8803b10044bd84da8007000c05e8aaf011e00cc37f87a70b4e19a400e8023034214bc2218035017a00cc001801d011e1f2c0118aaf088613041de842d107e0b0415f80a313da056c38f80fb082607a4577826d1306343c6b1403580c2294c32a89ed0abe15fc6258bcb0c0e1d2c4c8886914ca0f2c6b940238b4e006c161852e803b00cc04786690b4e2b1462880030dce380c3d38e83017a37bc61e8aa71a5e1f3c2978f15003a20fc2aa801b19b203141c583090aba1ffc6be8823183a27c401a80030066023c05e8aaf0aaa006c00e82bf058220fc22187a70b4e1f3c5538669077a019401184c50e3e03ec0f4841304da2bbc47689831a1d01960018033011e02f455785550036007415f82c1107e1e9c2d387cf0a5e2a9c37f8bff13da24bc13688f5189a02141718c4b020a18d201ac06513da045c07b8cc50ce60d845e48868804714bc3e7878f13da03ec549851f1042260c577401d8886023c01980bd155e3c543d385a70f9e000c2978d2f0cd21b9c7018e831bde00744f68cd9018a0e2c184855d1a6e1ffc6be8823183a27c40388e59004610b41de8eed00ca068c6ac804d0f1e10ac32d808105c213841678a8d09f1008e05e8aaf011e00cc00187cf003a110c4f680710dce380c6f78cd9061203142ae87ff10460e2c6be8c1d13e23c540d086690dfe3b647418bff04f60d5402688f71dda12d456b84e712ce2aac7228035004501c629787cf0b4e12f44be814f1026206447681ea803b110c00d852f103e241c0a74003800602f4557808f00661bfc00e8a3d03261c4452983d3089e01b44608daa803b37bc61e8375017a023c019800315460314586844918a22b141e786e90ffe2abc78a8cd90b4e1e9c37f866905723b647418aab1c8a110c19e83171dda294c32a801d14ee29c40388e59075e07743ef85351ab20dac5468d0311fe310c6628533173226dc2828821104e056418f40718caa294c3e585a70dfe16146b687db01ce08640868749134a205c2c889e709c900762d387cb00e22f82001cd2f154e0ae405e8aaf011e00cc37f8ed91d0637bc61e837518a22b142d386690006258448e81930e762a34662860d0a6616dc0a88b0d121e34dc22487ff1afa3c545cc8aa3034e336477681b7004235640d18df7188e)))) (q (q (ReplayFast.packedGroup 6 0x122423983c5057e0b0468982f70966144c2428099190e2aac089809b014e0fe46bc40358a5e27b46b38d0f19690076556801d00422a9a00ec0751dda2ab40758aaf0dfe0154555840f00d2100403285551cb228f47218cd9154e02d462880a30886190476c809b198a34ac00e883f058200d446188ed0532012456f4035955a110c3208aa713ee27b41fb878f19ba195c2fa88a0803b314404e8aaf0802028c5de87cf1d0627b4216801d05f6230c1c08ab111da00d200ece030dce37bc66c83090aba1ffc4118aaf09ce14bc3e789ed155a0fdc651878f14e229145e68cdd0746266c4d786d91e0611b43d68971003a1b6c5c184210815026e22180650a5e1f3c11c89ed0ce6017424583a3073e195c368826d01da05d4094803d114101d65568aaf00aa2aac200855501d62a9c03287cf088601d41de864106aa353438f8ca10582104c1368aef11da260c05c406980aa2aac0758aaf0dfe2ab405a840f0fe501560758aaf0dfe2a9c55680b500ca0e5c03484bb05c2260c1d883ab0f9e14bc4f680a308da208440d8815177a07ac475861b0ce61e3c33e88ed07e2162402a83f7094a026c54a827516f2334c6b34069872e03ac55680b500ca01a43ad84b481d702d455382330a7501a62df806881d3173c396404593da2a9c37c87d5154e294c32a89ad0616011409040b993da2b544da8234816f396472182b30935027e7218617144e390c55589a309360614307408d888603b404689fc8137010c11c809b02d623f203dc979178901b60be878905f9019e04b808880cb019c43b8aa680c32abc45d806502ce018200ec5030039019e1a58aaf00ce2aac51e8aad00da0abc42e83d715fd01b65568877000e0d2c5578067016a2b2c5d1817f03d21734091822504b21be4462889f1dda37bc6ad87071a5a31445c98495066e096c1178e4315563b641248aa30856380c4f78455040a04cc411806d06be04142328e590f5a2c8c68181af13460cd403d8aaf147a0f5c1bd85f080f73a0c6038b830a9a0072036c81f026e0d2c55786f900ce2aac0038a55116e25f42c289a90e9608cc036407981322a9a033c87700cd01ae07889ed09ed019e0358397016a369425a84d1107e16bc033406d975a11aa035caa312f220ec3a38067816a0d2c5578aa70df22ab40038ba30466228c565817f0e7e07a40b74065955e22ec42440618e0a15ea02bcaab00ae2abc51e8009116e2acc0ba806100122abc528819709e6113a030c0090aa9015e0048ab317a22ab2028c009141a30c46b7404b8e56037a00ecc3309f603ea00dc2a7017202dc5b84009801205b4557801b1aba00b200dc0091552007400d802c804f230c4608d62803b002455480510146015c0018aad055e012c170800915520e4c2d389ed02da2abc6c18389004e260c3d3856b003a01b44298b7480af000c025800903262e84013405180960144001804b0012064c5d0802680a3000c2508af7013e0024554816d155e2ab46c18027035a166c62b81508097002455480a3005a05b455780091552068455589610ad628f43d38003003a2bb443280ea80130024025801b005900260b68aaf009600245568021154e1c2c529869f00a21f244f680030b722ecc129806080a305b45578aad00422a9c3858a53009a000c1548ba115562b840b1802d0e42328a025caad0012012c22f800308820aa4217404b80962ab4001844106162c3c00482a900ce27cc0cb404b954e08c4001817515e900ce5c18ccf03210026016800902da2abc20880650b6627b429780f500660982004c06500f205b4001852f0b5225e402880ed00062ab4220805708ca2c3c03c84a1050601940b68aa70012012a028cb1b0aee0a7c1e580e8809715dc1fd83c90e5601ac1168050801305d455789ed001216a4076823100062ab42208057161e12842b5895302220abc537818b009601ec00281bc80cb01e45568003055e0b841c98065027a2dc203cc02d1556174c0ca4067955a01e4001404b80062ab4220823101da119402582a10e461c6c302863500ce18040a0419784d2000a0cacaad000611045558b0f046203b40ca864113e62bd20cacaad00060abc2b587a7009a1d6402540fb81ee03ec26f40e9955e065432a89ed14a60f5c51d860b0c12164c07441958fae0fb20c9c16d031a2aba0c8ce61009e0dbc0c84009949600220c8c8a510820394183843501fe3b64505418b955a062c0014111955e28f445d811107ee211c4228702831b2aa437f8bfe83171cac0b1416d8006361455682af0005059655680030896241a0b0cb83186603da0adc81b1ac505263e489ed0291002e178800a82b32d3c0054105820a2d3a0a8caad000613f20a7c615069e36d45ec411d8b4e047207ec0fd033501b603680028283192c337413d85622e3a09cc6db126a31c2093cb510d75046e55387d5118a22fc0be8130820310747768a0a81e303f408040d9802200541e6407385f20604039403781b203c401b410d802e0eea063c00d018d041604e8b930d4d03fe78686ee81f73c2c21c40f79e161bba073cf150861039678a843e819727c425b40c38a0a12da05ec9f1104d02864f88828811f0f2c216408584762ab2040c0c3155101d60c580fa80e30cec2c5406d90c6217c2ea4065816e0b6a02fc6cb0d9e1c9a022c30f05b2099a01ac9830a3d) (q (ReplayFast.packedGroup 6 0x2ab403980ed000a07a41e480ba800b02e4639802d00ce007c17d801d19da31c4076807d000a02d463c8cef02e608cc1b386b50762082c097401f81da02e4639801f005a02d4036807d008a2abc119801d157a2a9c62480d3094a06c41088ac881a70114557802d003a02e46398abd154e294c039801f016a01b43bf83cb194202ee0168233016a007c00e80b918e62af45538c49008a2abc529806d00fa05fc08681bb0cae08443a140b9817209cc0b4872f005a12845558aad1452110c05d817502fe06044f981e90e5609e469d40bb805a2ab400f80b500da01145578d0d0f0602ec511872f0886007c01686411a1a1e0c3c78a2901a617d401640d39142195c28840bb954e294c32a8d56817309cc556872f005a08cc00e8a29011a0f1c39589f31391019e00f806714f601145574085817204dc49886da80cf019c555872f155a04c401640678e5e2ab4042802d1452110c395842d086602d46d680671b01025e03b8628810b00b40098084803f00b400f8aac80771c3c0d884a502fa1d9a00fc045155e025c397801f007614bc5d187870e2a1c5c558840102962b7a01dc72f027227b405d8097003a08c463c8cef19da05cc4f08a0706ce02d45d1822b04b200ec557801d0792267c32b80d30792007411880191b520232069caa714a6048c3a184a5041a1f7201dc03b154e2dec12b85f516f207a4097403b81da2abc118810102460f2c252803a81772abc04b801d003e08c463c8cef19da05cc45d82fb016a08ac08980bb14a62a9c12b814081771cbc1188097155e007c45d80b50456096417d811318f233bc676817313c2190c1e580ed15be110c4f682491ae602ec1dc8273011a125c56d8aa70caa355a05dc4430796044c4d8838712c61c7c02380d3050a02ea04bc1390e5e281c4f0801f046205f40c1817502fe06040958aaf154e0f2c529809711760bec5dd80b503d2260c62481110a5e197c236881504cd025e0c18aaf02ea2a9c529812b079606040bf817d0ece03b4221844713ba025c08d4139803e04e40c184f3025504e60228139174604f40108aa6828303b4124854e827b13cc0804139803e011415c85b1155d04de05c8138803f00b455584a1010604dc1b3801f07e60e5c18d413785c22aaa098c083003a08c46cc84a101ea2f74223412f896a301c3f4412b955e05f40ba864314a62a9a094c3151555048e3858a530ecd04865578a530eda040457e411b878e298208ac6211a6102160068015174d018e4b68904808b2ab4016801d008a077c5e8830b154d0116016801d04920f140ef8183046602d455288770456094455382f7008a280448c8085010e12a4089883100c504464f7853e82032abc52988a8807700ec04640ff803a34645538c5117260ab459e858d1a5e08cc16e8987016a07bc04e4007800e006a07ec9f31682097207dcd491551016e00e8aab00b612b413f89f281ef2aac13f805a804702d400e82331556020c1cb82e109a22b1c07a84b50652008a07ac17f17a9018e03189fa8067380c01940538582014a040caa914f60202078cbfd006737bc411803281d719cc3fe40b9925624b4638406b9bde380c72c8e43035e030c281883501ca0c1c21a80f718662e0c4d1820f00d5029e2218cb280c336642234057891e1a3a028ce59009e3504147879c805b006c0164007803a001c5544025805a006e012801b0b4e2aa402b4025803616ac556800300a2323200dc003155a112c004801b12fa029c55782af103e14bc0b28061004a0ee444240a7955a000c1578d8480c300244be80a680a300240288aab01722abc0308a7b1552015a05ccaad00060abc6c24051800601440048973103e2ab400189e3078a2f3a028caaf053e006c00484bd00a102de00485a7025d006e00d823d0005029e004810701f9006e5578003014e006c6c18009155a06340108ab28037029c5548aad00060aa400d40a780122abc5288aad00062aac45b8a3d014e113c1e58910814f2aa402b4099955a02641e284430be5026600e8aa9000e02640a48aa6813f03dc08080fe81330264556409b878a249204cc01d155202646d38c7681332aac259817b038d022655683db0c6100be017806a80eb19f45c0406b944e02da032c09f17050156094853116ad00a63e7851e803b00a400e8aaf18290076556802902e22aac15c801d0df2294c27985b1147a30543bf404588f22aba014caad003a019418580b50472312401489ed0a5e05e4232402980ca27b400e8655155a193c014801d00ca0c2c02a8aab0caa2ab405a8239189227b429786bd0c9e03c41dc8099155a019400e830b0aaa02d403587f301e20ee402a8aab0caa08e462489ed0a5e1af43278075088619041de83551a9a1c7c16084cd14fe31a4209898102ba040c36e812b1592022402289850cca0a1411b80468133026441f8c69098e119204cc01d14a62ab422189ed016a2984215808f1abe0e44300878f1a6236b41f3808880532abc689847300522e7c08d883f026219ec14e83b902b631f203ac17d0f0a343202ac0650a5e007432789ed016a08e4624839705260154236888f1a1e127c0348815132215e42d381151b5a054a034c52f0526160c5ba4055907e20ec25a4033944e1b9c3d681af134600ca024c26710960eca00ecaa7003a063c11c8aad016a08ac12b824f01d6) (ReplayFast.packedGroup 6 0x3f2004ca7b0012259c3bc878f0f06020452b8aad0042021c3c88b65096a20fc1608401003e14244f6852f00fa21a430d81ed1b12098413782d680fb041c08582a4801329ec3bc878f0f06020452b8aad0042021c4f6879100120e5c64684b5107e146468e80690a5e041c152400993da1e0c5b2808d012e013401087910a12042c0848891102a01f44f6855518d2002419682f910ee17342e34097805a21dc5538697159219540af852f11c102365568021003e27b43c7878314e229dc16a808d1012205429783a308da25c407984dc811b1e0c4f6878f05aa2d9455687910a12007c200805704cd02060408002810f27b45e485271b462a9c43b80b6810300b453d8aff155901f640a89ed130614bc2364057814632da010caad004229ec55682b9009a09ac0528316804327540108aa70aa2294c38583d315ce13a42b4807e808b19cc3e7852f11d227b43e386bf179a139c05185d900ba10041cf84cf15ba2ef444e81ed0d261a4413383b910122054433895b19521a02012caad006200945e88aa701661f2c3858099000e294c1e2848f05ee015c5e88aa7013202cc01280450b4e0f140408aab13aa0bdc04383390f961c2c529857300ba283c05e807d13061ad415f88f3140202341e2826d03c632bc301408d84c209bc0f4890b012d01f602e8aab0bb22a9c38587cb09ce294c05c807d11da19dc2bf80bb0e8215c40e880c080fb2a9c3e5872480af090c221808d00ae03b44d9809b1ae609cc03e81b11776240c53f40c1955620242c8820712b615b205ecbd1154e02cc38585a7008a1f2c2b98a1b078a198c0408aab00ba02f404c89d5010e123c1e28bd1154e294c4798d8d08ce1514130865704da32bc0f440bd885a02f40408aab17a22a9c04c80b3004a169c40489d500ba0bdc04387cb0e16294c35a8983017202ec2a98466817b111426c40bb954e1f2c13083e1053a149464b40b9954e15e446e8740810302ec0168bd1154e02cc3858189030e060c05c808100c102ee04c8007005a12b205cc2e500f2020c1cb83c5092606240c388f319d62eec44d827f064a0c82059c0451551026604c80451551026e24783c51afe01d204cc099010e026a04ccbd100f7028c03d408b954e192413b407b954e15446b14051809e1bc40284079801e0044160880a80eb00b4121808c80b7026400d405988361c3a029c025001a004c0578300806300b40188aa9176e01145538ba3155e294c0bf818103d2014c4a5894708ea2982029c05b006200b403c807500b600c4554802d174605fc0c081e9008a2abc5db8aa714a602d46558a3104b235ac090893d1286252408d80fb00b209ac54780530a9614c46d7813f1556197c1ee80d7184605142e2407995522e8c0bf818103d201145578bb7154e294c05a8cab088619042b48d81011e01fa03ac031155200b45d1817f030207a40228aaf176e2a9c05a8a3105f622ec5558397048a020c2508a9706360d5c03a8cdf11cd01d6185813080b700c4554802d174605fc0c081e908860d52018c02d006202cc057805b0e5601e2018c03101162abc6d38aaa806300c41d7802d00b6074a018c03112f21f3c2df807b01162abc4f680750172036c22940b98f9e16fc03d89ed09ee27b4018852f0f9e2ebc32d408b80621f3c2df8cbf00b60114045807b01760f1405c80bd0a5e25e43e785bf175e051c11a89491862067426a40bd93de14fa05dc08b12f200c43e785bf00f63154016804514f627b40438075099e174415e40b98afe0304553408b878a249203cc443085900ee0fa807d007501ce0768bbe80db02cc547405b997e0ae4018805b12f220fc0518d0f1ac601e202dc57f00f1014e1cb88ab0172022a018c0ef0062369c555403180622a9c003802d0486020c5794031805a014c555839700e600c412180ed088604a44578124806300b4029870b006201cc02d808080a729ec2df88a6806329ec039802d058202cc02988ab0a6225e42df80bb008a00c458d85d101f100c6016800704862a9c0368030817700b4160800701da02f42df88ab12f214c41358a7b14a61c2c3e58b1b169a15fc05d83d30c8502ee05d8aaa817b2a9c6d38bbf155500c65558397006102ee1cb80b9816600f41218083019901ce17b8aaf05c2369c555406d90762e72033c1550229011e3738e031bde396460e80bd019614d4287401f916e002400e8d19117602d41198e831cb20ce417d8005186a29640898def1c061b9c00f8999096a1ad4721839d18a20ec45c982ad089200a46ad8337008e07bc1178acb1a5a089421585cd08aa0814776820906be2cb452489871a0603c2023c029116e002405a88c31182011c338811b1b01011e45b8009005202d4119864f0a762a9a014c8b7001222ec17d86b514b2230c460802905f622dc00488bb016a1ad411988a303de10ac4f78459008e2a9c4c188c30e1601741e98add0a962f9c08e404788ca28a408d813316c100a647689ed0f9e08d40148651156100a63e78983060a00a200fc2c1057e22dc00480fb11862304476801f05820afc4f98233016a08ac12c80fb13da011c529870b0caa27b412c852f0c9e07bc09a8d5711c21192023caa710ee17d40f4872b068608d200fc8b700120bec45d883f186a224440481090206042c05a89ed13620e1c4b1804713962b7a002c0b918e6))) (q (q (ReplayFast.packedGroup 6 0x1f24297805f015102960168011002e0afc5854099954e2aa43e580550b4e076a004c02d001a003c0088009088d016e02f805a809700c45564035805a18cc315807700960972004c0350012026200dc035003500a601a8028813f00d4004409d806a02ea010c03500422aba04dc03501a501ee01a807a807700d401d4097806a03e2035c03500d500de01a8036811f00d41d2408d806a032a044c0350181021e01a858f155d021601a80bc810300d4059407d806a0292034c0350c85018e01a854b155d017e01a809680b700d453c4055806a1132029c035010d012601a8080808300d403e403d806a018a001c03d0082000a01acaad0069011608a8012806b11cc16080ee80371f3c3398d39001200b4022801b0da22ada019c06d007a0152014c3b716fa188c556875b011d009e07580ec804b3b6427785a1013e009200ece59193e268a00dc52f0f9e0e8a009ce591c061ecc01780c301c9001e5568013155603f4554800700b60332003c44300262aac0148cc713da007441c80fd155220f441f80070a5e006c01a801d107220f4221852f13da21f404d8027003a110c0098aab0052331c41e883f01fa2aa4003842d0796028c4d78032806b11b44c186b505f60be46b983550e560f2c06b803d12c2028c0138ab1010a192c2b1855b07821f0c05c82010bce1804024402780262aac0148cc7004e27b400e8839107a20fc741800701fa2aa43e7852f18a21aec33d88ed11ee0d540598ad70ac6017c3d440338166113a014c01d107e110c1e2842c804f27b400e883f0a5e004c00d802701120bdc0e680530c0611b441080d8804f20e441e800701fa2aa43e7852f1556009c04688ed01e1009e41e883910a22134555800701fa2aa43e7852f0172158c47680f0803b27b407e8aa9003a187c0838029004e155472c80131556007466380fd1552187c741800719b2314404e8b931c863564373801b0ce619ec33e8cc5016634ac22188f706aa113c56b8eed01f21e2c05d855d17e6015c681811706a2170401940299cda004c5558e6f127224cc00380fd15521f3c297801b1b86090c01a886901da01a2013c01b048603f46ac80131556001c628809d19b2041400e89ed015e340c15782c10aaa2aa474187cf0a5e02ec051807b177a339c2fa80db1dda07a40708069004e0234079402780262aac07e8aa9000e03cc0098aab004e001c07e8aa90f9e028c6288cd901762ef406d8cc51a5601ec3738d59013a05646f783371cb2390c2ad811706a200cc5a4872b0051009e07e8aa9000e028c05d8026815f001c29780fd1552336400d8b230aba08fc6738037004f009c68f8d62806b03f42408aa8803b0bdc01a83c5003900d607e8aa90f4e03f45548007014627b417b87cf0a5e004c555803505ee006c4c186b5058203ba01ac0350236343c08e8bcd118e0af44768aa70ac605ec25984910391021607e8aa90f9e2ef4086405f81fa2aa4040807d0c3e004c55585011cb227b477681fd015e03f46ac8007013a2e4c4878d0300262aac0428def19b20c2419b8e430dce1b4c02f8323006502be07e8aa9000e1af43be86c0815b2ab422180c70e5610b204dc0fd1552001c11f880080d3001c0bc84430249004e55680df0036110c3208013107e35cc1e483828027037c556844301fa2aa4056861f000e006c32089ed01321f3c29782e100f20e5c2d3810900fa1e9c04d8007155a03f455480ad0c3e006c06f89ed0f9e14bc1cb82e10b4e042403e87a7002602bc03487ba8137097407180bf09a201a66c48069136224342fd81ab034a2254449809b01d10426056810881bf00c455640ad955a016c176801b00f2037c55389ed023a260c05687ba823b03f455480071766028c297846d1036200208dc0fd1552123208acaa71a5e0d8a088caa71a5e001466b858d1a2903de55582eb01ed039e12180e1168503962818835016f058401240ad80260bb42498187016d01be056801500dd0076380801b003a2aa2012c02501ce0392030c0610059043607e86fc821704c4016406d858201b207ac0fd01e9042607e818d155d036617f80d881b703f406d410781fa1a52081c2331801040607e8b02803303f400c40d395521f2c06988e501790096012830681fb007400d4025886a0094214400980122aba022c045155d01ee03d8aae81f3294c5574027804e2aba073c02501cd03ce0cc8aae806f00dc55740f1873e2aba077c0250905037e0128b1c81b70a2455740d785922aba069c711155d03366d38aae819730ec55740c187522aba05ec725155d02ee2008aae81732fc455740b7804a2e42059cadd155d02963a88aae813713b455740998b362aba04bc551155d02364618aae810f1c5c557408194e22aba03eca77155d018e5b28aae809b0dd44878b3d018a0ab40038d18805305dc06f401f8d1a1b1a004caad0012007c2df88a6804300c400fc0630802008400f8029009a002401684b512ce01f443b89ed0ce6028c3e78bcd00ba14bc5de805707461e7c39483b90d261a4423d407d80120094553855100ba0e92031caff005900862008787186d007e200805d099e0ae4200883f005a007c00480250e8a262c4c48bbd005a007411982bf058201741d28add1b52008200fcaa710ee028c33989ed0f9e14bc031801f177a34e416a81ed10d10086136857f0836) (ReplayFast.packedGroup 6 0x27c00f4003998a042c56f80ed088600e415a8e43000631443208b2d0e56005c6958ae51142196403886151dda07640888012803300340168aad1e023c0c20f8423084a00ac013802300323562011c053000e003c02c801f1db200a472c802b0062390c7808f03084e274c5a486e7198a0ad41568449003637bc19b88230f5a140c4e8842519b2332459686591a06008c1a0814e803300640218ce4804f003401680ed0492024c2a481f5012200fc1ae806701a2009a015caad0039008e00f8009001e014c72180291e023c0c21389d31692006c6f78e5901aa398402780650049007602f801f013e0274008805f003a008a00dcaad003500a60048554804f02ac01640238ce6023200fc007155600c200dc01b15560274025805f005a009c57f80110f9e01f443d801d80be1f3c297802300ba0074130401b8096017c016801b0ce62bfc3e78084803b017c4f686730ca2007c044401b805a00342fa80e700c100460038011155600c200bc05b001a00b402c8b93055a043c32c8d0305ba356400288771772185200ac02d1a0603fc6ac4011801a017c01685f5048603b4221801b002235640ba878f0f0627b43208cdd0cae228401981028023016c003800d005a012c007800900b2005400d8cd905e22cf40188e431db234bc24380171cda39bc1b486f11272340c038801107aa17047768def178203140224011801a00b4004805900b600546978487003633641788b3d1a0601c400b8e6f1cda24e43788369088617d40f4801d000e0034025802d00b2002400785f503d200c476c8011029a07cc77680c51782261c035401d8e5610b200dc00d005a17d406e8cfb03d232f421581431155005e006802d0886005c1de8ce70859005e004805900b6003401680151a5e121c66c82f1167a340c03885f51dda005c0048053005a001c02f800d001e00c4721844301da090c76c8673004e19040158a291bde06bc31980350e561b9c60e80a1185201d42818ce5005220d400e80b6802f005c00d805e802f003401689ed0bea00b4006805f0886190451486331142195c66e4015805a003402f80170f1617d4339867d0cf602043e4803d004228a4221872b085a339c01b80570029005e02f864f00c61f2401e8041009214bc00a86550232021c00b86cf0d961d746444063801a00b42fa8020802f017c29787c9002a19542fc80868003012c016805f001a17d43e480630002005c17a89ed177626f44c1852f19ba2ef439c406380be00b4006844301da17d43e48447079205dc4f68caf1a62195c297812680bf00340168aa902ea2e8a02dc58d0019016668c80078012001a029ce03001300340168009155205d45d14009805a2ab4029802d001a2ab400485f50e562492029caab00a6016448583c912490166016804b1b49014e07b802c807f00b4067800c8047014c6474015802a2aac018800705c22ab400a8023155500c601680730019008e016804b057201e40564015801a00b400a8aa9155a008c01f8673088600c44f7865500b200b4556845705a200dc03688ed04da263202cc007145203b412181250c8218cc612853d0a5e1af201dc00d005a090c0768da9007601d201fc03113de008c32a8234806300b400685f500462ab4185802d08861c7c514872a804700b40068015155a17d404e809b0043003401680dd19f6111a00ac00d005a05d400a8ba30aae1e3c33d878d0cfa0714010802d001a01540ba823301fa0204047857f00b1008655580830942040200ac00d005a21dc327400f9d06012a006caad001e110c00682bf078e10da006c02d00be00540188023016a3604010802d001a017c05a801516c2119409a4021813a01ea00ac02d001a017c01880b5002a029407d809f00450056016805f001a2aac00a800f057e10aa00ac09f01f5003e018802d001e018c59d898300ee0084553809700be02d411988a300b61d0c6ab89ef001a01bc03f802d155602d422a8015007e04ec0968225013e119203fc30b0356119416c886880c700b40108aa7012e017c05a82331146016c3a18d5713de003c0068063154e025c6ab89ef08b22ca4297808b0772221c41f8a6080c701bc4478d67052a018c0e583cb0a561af422a801514c20afc051813b117901be0168021154e025c02f80b50466228c02d86c50afe02540068ab104de0b5c037872b194101de0168aa7012e008402f80b50466228c02d86c5012a003404180a50e2603d412e4015805a03f412480b5046600540c0807705f222f43878113042500fe016872b014600fc35a405b8caa2a9a01fc03f05ad003e016805f057202d411988a30042003c2154021805a2a9c0be80551745003e553845f08ae19544f7800f004214a4245400f954e117c22b865513de017c04b846509e6047a006c02d00be003c02d800d154e28a42e6830a80b700b45538099058209ac514842b13de0084016805f05de0b04215813f01610086553809700b601fa007c02d05820044007804b07062aac016805f004228a2051c03f03d1010e016804315bd0266016817d00aa2e8a02fc05f01320ebc55682b9005a110c02580ed014e02fc064838480bf00b404c8aa7155a110c55487c900aa025c07680a90a5e19544f680a300be355c0458d31098e0c32054c02d013203b45538aad08862aa43d080371a62055c4f68aa70caa)) (q (ReplayFast.packedGroup 2 0x8466c800500be007c0038011012e015400080690cfa19ec1e5808100750016697804d002a0014006802d00b22ab42fa8021000635640628114800b06bc02380d5005e140c7308b83004a0d040284003805a0034007800900b2006400d8def155a00a42fa8ed9000a05d405a887719b20bc4005800300be) (ReplayFast.packedGroup 1 0x1003a2ab2000c05900a600340168009000e003c00f86e70006356400d8def198a0ad41568449066e208c0188e43155a00a42fa8e591db2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4900000a00000008000a000000004000020088000000020240040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4900000a00000008000a000000004000020088000000020240040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4900000a00000008000a000000004000020088000000020240040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 42, 45, 53, 87, 91, 101, 122, 157, 159, 175, 205, 207, 228, 231, 234] 0x4900000a00000008000a000000004000020088000000020240040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
