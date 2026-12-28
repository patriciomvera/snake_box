import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1822fc5789f)) (.fork (leaf 0x1ba1742d84d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1422644b889) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfa1d439855) (leaf 0x138840))) (.fork (.fork (leaf 0xda14426845) (leaf 0xb2d5e2ba)) (leaf 0x1da2b45288d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b2354698c5)) (.fork (leaf 0x1d61b435863) (leaf 0x105e04406))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x620bc1682b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x19224444809) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xd259d338)) (leaf 0x1ee2e45b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1101c7)) (.fork (leaf 0xd619c31823) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x640a813024043084)) (.fork (leaf 0x14227c4b81f) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1d239c64869)) (.fork (leaf 0x106a0b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe214427849) (leaf 0xc357f2fc)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1f23646b8d5)) (.fork (leaf 0xde1ac2782f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x2023fc4087f)) (.fork (leaf 0x1622a452889) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16224446889) (leaf 0x1438d6))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xdfdb824c)) (leaf 0x17e2f45d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 0 6 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(prev h 9 6 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 13 5 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x19631c61883)) (.fork (leaf 0x1021842f851) (leaf 0x12c828))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x2023fc7d8df)) (.fork (leaf 0x17627c4d893) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee39c638a7)) (.fork (leaf 0xf21dc39837) (leaf 0x124e42274))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xbbd702de)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b235c63857)) (.fork (leaf 0xe21b43284d) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xba16c2684b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15a2744888d) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xd9dac248)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3a03c0700d119c33048050)) (.fork (leaf 0xde19c31847) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xea1541a815)) (.fork (leaf 0x1c22844f89d) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1021fc3783f) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe615429813) (leaf 0xcad8e240)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fa3746a89d)) (.fork (leaf 0xee1d439863) (leaf 0x1368bc))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1de3ac578ab)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1aa2744c895) (leaf 0x14968b288))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x128820)) (leaf 0x1f62ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 3 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 104 [103, 102, 112, 120, 72, 40] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x118a2f)) (.fork (leaf 0xfe17c2d84f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1b22e44c889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1de3a4738a7)) (.fork (leaf 0xfa1d432835) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb6d66234)) (leaf 0x15e2ac5388f)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xe21b43584d) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1722d41c835)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1de3ac7386f)) (.fork (leaf 0x15623c45883) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xd5da4346)) (leaf 0x3d85f0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1d232462889)) (.fork (leaf 0x107163) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1322240c809)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f63b4758cb)) (.fork (leaf 0x102a03) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xc758723e)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1c23646a899)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x14227c4e89b)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x146685286))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xe2dbe24e)) (leaf 0x17e2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(prev h 10 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(bitC h 48 0 3 (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 14 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ca35462845)) (.fork (leaf 0xce19431823) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x5702e)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xee1cc2b837) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xbfd782ee)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ee35c69857)) (.fork (leaf 0xe21bc3384f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xee1cc2b853)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ee3cc69873)) (.fork (leaf 0x15e27c4780f) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xdcdb224a)) (leaf 0x1f22e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e635469893)) (.fork (leaf 0x1ce1bc33847) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1c22844e891) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x12622c41803) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xced96242)) (leaf 0x17a2d459835)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1da3a4728c5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x118e2a452))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee39c6b8c7)) (leaf 0x17a2b45582d))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16e27c4b893) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xe7dc8250)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 8 6 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 15 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xc217c2d84f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1722644a889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xea1cc2a835) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xda17426845) (leaf 0xb4d62234)) (leaf 0x1da2f45682d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1aa34c62895)) (.fork (leaf 0x1d61ac3184b) (leaf 0x10760740c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1e23bc758af)) (.fork (leaf 0x11e23445883) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd45a1246)) (leaf 0x16e2cc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b232463889)) (.fork (leaf 0xe61ac31823) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x12620c09803)) (.fork (leaf 0x17e27c4b88f) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1d239464869)) (.fork (leaf 0x1021e43a839) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe214426849) (leaf 0x11f80e)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b235c64859)) (.fork (leaf 0x1de1bc3384f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ba3544e895)) (.fork (leaf 0x1d22c454889) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16625449883) (leaf 0x145683286))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xe0dba24c)) (leaf 0x17a2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 1 3 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 10 3 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 13 7 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1aa324628c3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x5)) (.fork (leaf 0x17a2744d895) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfe1dc39857) (leaf 0x126645274))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xbdd742e6)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xfa1b42682d) (leaf 0x10d613266))) (.fork (.fork (leaf 0xca15422843) (leaf 0xb215c2a853)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x13e2444788b) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xdbdb024a)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ce19c31847) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xba16c0e81b)) (.fork (leaf 0x1822844e899) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1f63ac5586b)) (.fork (leaf 0x2022043f861) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x121892)) (leaf 0x1141b3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x116a2b)) (.fork (leaf 0x1e61d439853) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x17e2ec5b8b3)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ae2644b893) (leaf 0x1458da))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xe65c5388)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 8 1 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 15 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xbe15c2781f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x2023f47d8ed)) (.fork (leaf 0x17627c4e89b) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d239c638a7)) (.fork (leaf 0x102175) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb8d6a236)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfa1b43584d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc611421803) (leaf 0xba15426845)) (.fork (leaf 0x1131a5) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x114a27)) (.fork (leaf 0x13a2444688b) (leaf 0x141852))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xd7da8248)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0xea19431845) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x13a2340e80d)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1021f42e83d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xb615429843) (leaf 0x120810)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f23646a899)) (.fork (leaf 0x1021c43786d) (leaf 0x114e22442))) (.fork (.fork (leaf 0xb214424809) (leaf 0x17e2dc578a7)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16a2744a893) (leaf 0x148689288))) (.fork (.fork (leaf 0x102159) (leaf 0xe3dc024e)) (leaf 0x1f62ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 2 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 11 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(inc h 14 6 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe619431843) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x79072)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d239c728a9)) (.fork (leaf 0xfe1dc2b837) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x11e80c)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ae31c4b857)) (.fork (leaf 0xde1ac3384f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1d239434865)) (.fork (leaf 0x15229c52889) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1f63cc59873)) (.fork (leaf 0x14224447889) (leaf 0x14267d284))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x12681c)) (leaf 0x1f22e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3a43c86d0d61a630849052)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x131832))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x15a29416825)) (.fork (leaf 0x14e29451883) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1e23b4758e5)) (.fork (leaf 0x18624c41803) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xd0d9a244)) (leaf 0x1ea2d459835)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1d239452865)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xb0d5a2b2)) (leaf 0x17a2c45682d))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16e27c4b817) (leaf 0x1468dc))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xe95cb252)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 9 3 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 0 2 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 16 3 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1ba1742a84d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023e4748b9)) (.fork (leaf 0x1b22644b889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xea1cc32855) (leaf 0x11de34270))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x11a804)) (leaf 0x1da2b45282d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b235469895)) (.fork (leaf 0x1d61bc3584b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x10613f) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19226444809) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x123816)) (leaf 0x1ee2e45b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x19231c62889)) (.fork (leaf 0xe619c31823) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1021e43b839) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xc4581300)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11161b434))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1d22a452889) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16228448889) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xe05b924c)) (leaf 0x17a2ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 13 6 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1a632c61883)) (.fork (leaf 0x1021842e851) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17627c4d81b) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee39c53867)) (.fork (leaf 0xf21dc2b837) (leaf 0x125643484))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xbcd722e2)) (leaf 0x3b85f0b015e2a85308e)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b235c4b857)) (.fork (leaf 0xfa1b43284d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f63d4798b3)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x12589a)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1121d1)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1308b0))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x13e25c0f817)) (.fork (leaf 0x1822844f891) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1f63ac658ab)) (.fork (leaf 0x2022043f87d) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xcbd9031e)) (leaf 0x3643c85b0b416628849032)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1c237c6b89f)) (.fork (leaf 0xea1cc31853) (leaf 0x11762726c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1722dc5a8b3)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1aa2744a815) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xe5dc4250)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 3 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(bitC h 39 1 2 (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 7 7 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2023045e8b1)) (.fork (leaf 0x1be17c2d84f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x10ea1b)) (.fork (leaf 0x13e2744d893) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xea1942a835) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb7d68236)) (leaf 0x15e29c4782f)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xda1ac3284d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x19626c45883) (leaf 0x13be70280))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x124818)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1d236464889)) (.fork (leaf 0xea1b432863) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x19222424809)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f63b47586b)) (.fork (leaf 0x1021f43a85d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xae15429843) (leaf 0xc7d8830e)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1f23646a8c9)) (.fork (leaf 0x10a16f) (leaf 0x114621440))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1da394568a5)) (leaf 0x1d62bc568ab))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ea3cc72875)) (.fork (leaf 0x16a2644a893) (leaf 0x144858))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xe35bf24e)) (leaf 0x1f62fc5d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 2 2 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 14 5 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1111c5)) (.fork (leaf 0xd619431843) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x6704e)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f23a4738e5)) (.fork (leaf 0xfe1dc33857) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xc0d7a2f2)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1be35c63857)) (.fork (leaf 0xe21bc2782f) (leaf 0x134838))) (.fork (.fork (leaf 0x102145) (leaf 0x20238440861)) (.fork (leaf 0x10d1a7) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f63cc698b3)) (.fork (leaf 0x11018f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xdd5b324a)) (leaf 0x1822e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ce1dc33847) (leaf 0x103e00260))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x14227c1081f)) (.fork (leaf 0x1822844e821) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x18622c41803) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x122814)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1da3a472865)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1378be))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ea3cc6a8d3)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14d693524))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x129822)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xfe17c2d857) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1722844c889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xf21d432835) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb5d64234)) (leaf 0x3b05e0b015a2a85208c)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1b235462895)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xea1cc1a833)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x15623445883) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd55a3246)) (leaf 0x1ee2dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1a232462889)) (.fork (leaf 0x2c43883906a0cc19031822) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x18620c21803)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1021e434839) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xc658523e)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b235c4c859)) (.fork (leaf 0x1de1bc2782f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1be35c4f897)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1a626c49883) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x12781e)) (leaf 0x17e2ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 1 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 10 5 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 49 [50, 51, 53, 57, 17, 113] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ca354628c3)) (.fork (leaf 0xe619c32863) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x7)) (.fork (leaf 0x17a2844e895) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xee1cc33857) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x11d88a)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ae34c63897)) (.fork (leaf 0xe21bc3584f) (leaf 0x10de14266))) (.fork (.fork (leaf 0xca13424845) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f63dc798b3)) (.fork (leaf 0x15e27c4788b) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xdc5b124a)) (leaf 0x1f22e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ae35469853)) (.fork (leaf 0x1ce1dc37867) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1422744c821) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x20220438861) (leaf 0x13f84e))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xcdd94242)) (leaf 0x1171b3)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x2023846f8d1)) (.fork (leaf 0x1e61cc31853) (leaf 0x118629450))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1f63cc5d8b3)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xe75c7250)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 8 4 (by decide))⟩,(bitC h 24 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 15 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x19631461883)) (.fork (leaf 0xfe17c2b81f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762744d893) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1de39c638a7)) (.fork (leaf 0xf21dc39867) (leaf 0x13a844))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xb9d6c236)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1be3646b857)) (.fork (leaf 0xda1ac2682d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xbe15c27847)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x2023c4768b1)) (.fork (leaf 0x15a2744688b) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xd8daa248)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1121cb)) (.fork (leaf 0x1ca19431845) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xde13c1780f)) (.fork (leaf 0x14227c4e891) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1021fc3b86f) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xb615429813) (leaf 0xc9d8c240)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b23544c859)) (.fork (leaf 0x1021c437831) (leaf 0x115623444))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ee39c5b8a7)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xe45c124e)) (leaf 0x1762ac4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 2 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 11 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(bitC h 36 1 2 (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 14 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0xe61ac33863) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x610a212422843084)) (.fork (leaf 0x14227c4d897) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13c848))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc2d7e23c)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1bc3584f) (leaf 0x110619430))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023e440879)) (.fork (leaf 0x1722a453889) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1a224447889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xdf5b724c)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1141d3)) (.fork (leaf 0xde1b435863) (leaf 0x105603262))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x7e0dc17827)) (.fork (leaf 0x16629c51883) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x13224444809) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xd1d9c244)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1da394628a5)) (.fork (leaf 0xf21d439855) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xb1d5c2b6)) (leaf 0x1da2c45682d))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x115197) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xea5cd252)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(bitC h 40 1 3 (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 9 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(prev h 0 4 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xfa1742a84d) (leaf 0x12a824))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x112a23)) (.fork (leaf 0x1722644b889) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfa1d439835) (leaf 0x1388c0))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xb355f2bc)) (leaf 0x15a2944682d)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1d61bc35863) (leaf 0x106605262))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x7a0ec1682b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1e23b4728ad)) (.fork (leaf 0x15226444809) (leaf 0x140850))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xd2d9e33a)) (leaf 0x1722dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1111c7)) (.fork (leaf 0xe619c31843) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1be2844f88f) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d239c54869)) (.fork (leaf 0x1021e43b875) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xc3d802fe)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1b235c6a899)) (.fork (leaf 0x1de1bc3584f) (leaf 0x11161b268))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1722a452889) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1a224446889) (leaf 0x144681286))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xdfdb836e)) (leaf 0x17e2f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 0 7 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 9 7 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 13 5 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a631c61883)) (.fork (leaf 0x1021842e859) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x2023fc7b8df)) (.fork (leaf 0x17627c4d88b) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ee39c63867)) (.fork (leaf 0xf21dc33857) (leaf 0x125643274))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xbc5712e0)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ee3646b857)) (.fork (leaf 0xe21b42682d) (leaf 0x10c611266))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x15a2744680d) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x12581a)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3a0380688ce19832048050)) (.fork (leaf 0xde19c31827) (leaf 0x130830))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x14227c4e821) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1de3ac5586b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x133e604be))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xcb58f240)) (leaf 0x3643c85d0b416628849032)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1e61dc3a873) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f63ac5d8ab)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14968b514))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x1288a0)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 3 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 104 [103, 102, 100, 112, 72, 40] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 7 6 (by decide))⟩,(low h 89 [90, 93, 81, 73, 121, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2023045e8b9)) (.fork (leaf 0xbe16c2781f) (leaf 0x12b826))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xfa1d42a835) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x11b806)) (leaf 0x17e2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe21b43582d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fe3bc758af)) (.fork (leaf 0x19623c45883) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xd65a5348)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1d234464889)) (.fork (leaf 0x1ca1a432863) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x15222414809)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1021f43a86d) (leaf 0x13065927a))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xc758730c)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1c23646a859)) (.fork (leaf 0x108a0f) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x17e2ec4f89b)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x13a2644a893) (leaf 0x146685508))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xe2dbe37a)) (leaf 0x1f62fc5d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 10 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 14 4 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xe61ac32863) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x5b036)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ee1dc39837) (leaf 0x128649276))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xc05792f0)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ae34c4b857)) (.fork (leaf 0xe21bc3382f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1b235c2c857)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ee3cc59873)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xdcdb2362)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e635469853)) (.fork (leaf 0x1ce1bc33827) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1422741081d)) (.fork (leaf 0x14227448821) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x14622c41803) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xcf597242)) (leaf 0x16a2cc52895)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1da3a4728a5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13783e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1b235c6a8d3)) (leaf 0x1da2b45582d))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe7dc838e)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 8 7 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 15 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17e2dc5789f)) (.fork (leaf 0xbe16c2b84f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1b22644a889) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ea1d439835) (leaf 0x11f637270))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xb5563234)) (leaf 0x1da2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e23bc738af)) (.fork (leaf 0x13623445883) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd4da2246)) (leaf 0x1ee2dc59897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1d232463889)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x14620c11803)) (.fork (leaf 0x1be27c4b88f) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1d239454869)) (.fork (leaf 0x1021e434859) (leaf 0x13d84a))) (.fork (.fork (leaf 0xc214426811) (leaf 0x11f88e)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23646b859)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1358ba))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1d22e454889) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23d4798d5)) (.fork (leaf 0x16625c49883) (leaf 0x145683504))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xe0dba372)) (leaf 0x1f62f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(inc h 1 4 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 10 4 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 13 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ca324628c3)) (.fork (leaf 0xd619c32863) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x85)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfe1dc39837) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x11d80a)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1be35c69857)) (.fork (leaf 0x1da1b42682d) (leaf 0x10d613424))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xba16c2a853)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f63dc798d3)) (.fork (leaf 0x15e27c4888f) (leaf 0x142854))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xdbdb035e)) (leaf 0x1822e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ae35469893)) (.fork (leaf 0x1ce19c31827) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1c22844e899) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1d632c5586b)) (.fork (leaf 0x2022043e879) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xcd593242)) (leaf 0x1161b3)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x2023846f8d9)) (.fork (leaf 0x1e61dc39863) (leaf 0x11862926c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ee3cc5b8b3)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16e27c4c897) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xe6dc6250)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 8 3 (by decide))⟩,(bitC h 24 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 15 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x18e31461883)) (.fork (leaf 0x1be17c2b84f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x2023f47d8dd)) (.fork (leaf 0x13e2744d81b) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x108175) (leaf 0x12363f272))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xb956b236)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1b43582d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xda19426845)) (.fork (leaf 0x15e2a4538a3) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x2023c4778e9)) (.fork (leaf 0x15a2444688b) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xd85a9248)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x10f1cb)) (.fork (leaf 0xca18c22825) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xda1341680d)) (.fork (leaf 0x14227c4e899) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1da3ac5586b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x120890)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f23646a859)) (.fork (leaf 0x1021c437851) (leaf 0x11562326a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1de39c578a7)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1aa2744a893) (leaf 0x148689510))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0xe3dc037e)) (leaf 0x1f62ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 2 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 11 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(prev h 14 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe619431823) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2102202402803004)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1d239c72869)) (.fork (leaf 0xee19c2b837) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x11e88c)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ee35c4b857)) (.fork (leaf 0xde1ac3382f) (leaf 0x110619268))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2023c440871)) (.fork (leaf 0x1622a453889) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1e634c59873)) (.fork (leaf 0x16224447889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xdedb624c)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x10f1d3)) (.fork (leaf 0xf21a432829) (leaf 0x1318b2))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xea1941a825)) (.fork (leaf 0x16629451883) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1e23b4758ad)) (.fork (leaf 0x18628c41803) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xd159b244)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ea3b4728a5)) (.fork (leaf 0xf21d439865) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xb155b2b4)) (leaf 0x1da2c45688d))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xe9dcc252)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 9 4 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 0 3 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 16 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17e2ec5789f)) (.fork (leaf 0xc217c2d857) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1422644a889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xea1cc32835) (leaf 0x11e635270))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xb4561234)) (leaf 0x17a2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ba354698c5)) (.fork (leaf 0x1d61bc3582b) (leaf 0x107607262))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1622b41882d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1922a444809) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x123896)) (leaf 0x17e2dc598a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a232463889)) (.fork (leaf 0xe61ac31843) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x11620c05803)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1021e43a859) (leaf 0x12d653278))) (.fork (.fork (leaf 0xc214426849) (leaf 0xc4d82302)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1f23646b8c9)) (.fork (leaf 0xde19c2782f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x17a2d44e895)) (.fork (leaf 0x1722c454889) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x340580a012223846010) (leaf 0x144e82502))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xe05b9370)) (leaf 0x17a2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 1 2 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1021842c851) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x2023c470881)) (.fork (leaf 0x1422744d895) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xfe1dc39867) (leaf 0x125e44274))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xbd5732e4)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1be35c698c7)) (.fork (leaf 0xda1942682d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xca13422843) (leaf 0xde1ac2784b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1f63d479873)) (.fork (leaf 0x10e18d) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xdb5af24a)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ce1dc33863) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xee15c1b817)) (.fork (leaf 0x1c22844f891) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f63ac6586b)) (.fork (leaf 0x2022043f879) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x121812)) (leaf 0x3642e85b0b416628849032)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1e61d439863) (leaf 0x11762744c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ea3cc5a8b3)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f23dc798b7)) (.fork (leaf 0x13e2644b893) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xe65c5250)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x202304588a1)) (.fork (leaf 0xfe17c2b84f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x110a1f)) (.fork (leaf 0x13e2744d88b) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee3a473867)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb8569236)) (leaf 0x1de2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xda1ac3282d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xa611421803) (leaf 0x20230440841)) (.fork (leaf 0x10e1a5) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1de39c5786f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13be704de))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x124898)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ca1b432863) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xba1340e80d)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1021f43685d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xc8589310)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b235464859)) (.fork (leaf 0x10c16f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ea3945a8a5)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1aa2644a893) (leaf 0x1448d8))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xe35bf37c)) (leaf 0x1762cc5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 2 3 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(prev h 14 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ce324638c3)) (.fork (leaf 0xd619431823) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x6a054)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1d239c728c9)) (.fork (leaf 0xfe1dc33837) (leaf 0x12964b276))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc157b2f4)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfe1bc35867) (leaf 0x1348b8))) (.fork (.fork (leaf 0xae12423843) (leaf 0xea1cc32863)) (.fork (leaf 0x1111a7) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1f63cc69873)) (.fork (leaf 0x12223c46889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xdd5b3364)) (leaf 0x1822e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e635c69893)) (.fork (leaf 0x1ce1dc33827) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x7a0d416825)) (.fork (leaf 0x1c22844e821) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x14624c41803) (leaf 0x13766727e))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x122894)) (leaf 0x16a2cc4a835)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1d239462865)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ee3cc6b8d3)) (leaf 0x1622b45288d))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14685c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1298a2)) (leaf 0x17a2d44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 12 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xbe16c2b81f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1b22844c889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1de3a4738c7)) (.fork (leaf 0xf21d42a835) (leaf 0x139842))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb6565234)) (leaf 0x1622bc5388f)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1ea3646a895)) (.fork (leaf 0xe21b435865) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de3ac738af)) (.fork (leaf 0x19623445883) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd5da4246)) (leaf 0x16e29c4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1b232462889)) (.fork (leaf 0x101163) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x12222408809)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1de3b4758cb)) (.fork (leaf 0x1021e42c839) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xe214426811) (leaf 0xc6d8623e)) (leaf 0x1762d459833)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1c23646a8c9)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ee35c5b897)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1a62cc49883) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xe25bd24e)) (leaf 0x17e2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 10 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 14 3 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ca354648c5)) (.fork (leaf 0xce19431843) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x87)) (.fork (leaf 0x1ba2f45089d) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xee1cc33837) (leaf 0x13b846))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xbf57723a)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ae34c63857)) (.fork (leaf 0xe21bc3582f) (leaf 0x10de14426))) (.fork (.fork (leaf 0xca15426845) (leaf 0xbe16c2b853)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1f63dc79873)) (.fork (leaf 0x13e23c4580f) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xdc5b1360)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e6354698c3)) (.fork (leaf 0xde19c23827) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1822844e891) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x20220430841) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xce595242)) (leaf 0x17a2d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ea3946a8c5)) (leaf 0x15a2ac5282d))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xe75c738c)) (leaf 0x1822f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 8 5 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 15 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a631461883)) (.fork (leaf 0x10aa13) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1762744d88b) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1de39c63867)) (.fork (leaf 0xf21dc39857) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xde14427847) (leaf 0xba56d236)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b235c63897)) (.fork (leaf 0x1da1b43584d) (leaf 0x133836))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xde19c27847)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x2023c4748b1)) (.fork (leaf 0x13a2344580d) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xd95ab248)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1131cb)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x13a2540e815)) (.fork (leaf 0x1822844f89d) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1021fc3785f) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe615429843) (leaf 0xca58d240)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c23746a89d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13683c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1622bc568ab)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16a2744c895) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xe45c1380)) (leaf 0x1f62ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 2 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(bitC h 36 1 3 (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 14 7 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x10d1c7)) (.fork (leaf 0xd619c31843) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x2402803004003004)) (.fork (leaf 0x14227c4b88f) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc357f23c)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfe1bc3582f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x2023f44087d)) (.fork (leaf 0x1d22a453889) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x14224446889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xdf5b736c)) (leaf 0x1f22e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1181d3)) (.fork (leaf 0x1d61bc3686b) (leaf 0x105e04262))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xee19c1b827)) (.fork (leaf 0x1662ac51883) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x15224444809) (leaf 0x13866927e))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xd1d9c336)) (leaf 0x1722dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1da39462865)) (.fork (leaf 0xf21d439835) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xba14426845) (leaf 0xb255d2b8)) (leaf 0x17a2b45282d))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ee39c5b877)) (.fork (leaf 0x13225c4a889) (leaf 0x15069928c))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xeadce252)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(bitC h 40 1 5 (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 9 5 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 0 5 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x249a1a2c80b06810d0e3b0875f03350d064fa86ad0f210c3643b830c8663283451243278c9e2b443284323900e1864327431d93e2291218dc75d0eb6066a18ccaaf07d10c4636d8972861b21d40cd43018f362bac3c942fd8e322b7c38d42dd8c662b4431842b9857228da16dc75913ea1e4216cca3505ae2a7c19642d7866228d216ac75905a10b4e17282df03310b464fb8790859f069c3a886870d010b36354871885970ef41dc819c856f22fc15b42bf86e20dcc0cc42b982f2225c15bc8c3033d0ad6354868085671c8c56d871c855f0db41b5819882f328dc4498179112d0ab61ae835903310aa619b833d03390a8e75e8ecc840b081468d429f840a346214ec2051a2d0a6e1028d148533081468941d583aa30b214bc1d518550a560ea8c2885270754613429183aa30920ecc1d9183d0a3e0ec8c1c851b076460d428b83b23062140c1d9182d07760ee8c0084ff07745ff427d83ba2ff213bc1dd17f5099e0ee8bf884cb002c5f8426384122e7a12fc2091739094e1048b9a847f08245cc423d83be2df20f9c1f316d908de0f98b6a8407080c5af420b84062d720edcb4f0416076c5a0423584162cf2119ca2f107908c651585a4811f28b4047407d945201f2026ca2d009908b64eb85e30ef908a61fc83e8844f0d9c0cc42258986088e3518720844328d425c821f85920ca210ecd2f1a62086e1658a34840b343c0008d1083e30c3c015831683df2dd45bb807b8bca01ec51b41dd97ea069c5fb41d99826305435741d7980629e46024137985e04dc61841d5984206ac61140d997c62f845398bb8819b03345e6400b80162f745e681d30016081c1048bdd01b22e3c5cf8bb1001608240ef8bdd01b22f7c5e28bc717722eb45ce821b1719074e5d18a71174903665e68b8514ca2e1a005c21d01b208245d08207172608145c181f316e6075c0ea81d903ba07bc0e9800b1d963b24581400b80162c420e9c1d3163d07be0f78b2883bb077459b41d983b22d1a0eac1d516ad075e0f88b6481b3082410381df03e6080c5da8bb7174a2e7c5c78b91170e2dfc5b68b5f043e076c0eb8b3f16822cec59780d91659087e5a7864716950876104820703be2f245e58bb9041a2ec45cf8b9104372df45ba8a5f16ed08365dc8ba314d62e92105c20b16560684596420b83ae2cba104cb9503522e5a103c1df040a2e020efc2070412077c0ed81d716a22d4c5a58b3f16822cec59780d7165908261018b60840f07cc5b74205840a080c0f88b62840b07cc5b8420396b2000c5ad41f396ce068c5b441f183aa077c5aa41d583b207545a241d983ba076459a41dd83de077459341ef83de07c47648ec7160107c60058b0e83df074c58e41df83aa076c5a141d583b2075459941d983ba076459241dd83ba077c7638ec515fd077e0058b0c83bb074c58d41db83aa075c59841d583b2075459141d983b2076c7628ec315f9076e0058b0a83b3074c58c41d783aa2c840eb81d91d823afc57c41d980162c1a0ebc1d3162907560ea81d71d863b0457d41d780162c220eacb1703a728b4589400b94522c12004c0091582002a0e8c009157e002a0e5c009157a002a0dac0091576002a0d7c009156a002a003c009152e002a002c00514aa001a0d5c00514a6001a0d4c00514a2001a001c005149e001a000c001149a000a0d3c0011496000a0d1c0011492000a0d0c001148e000a0cfca2f145629020ceca2d145228fa0cdca2b145e28f20ccca29145a28ea0c6ca1b0015062e50c800a83132674005418791da002a0c2c855000d060e428800682f3213c00341779096001a0b8c849000d05be422800682cf208c00141639042000a0afc81d0005053e40d800282872054005413d9026002a09cc6cb000d04c63648006825b1b1c00341298d86001a091c6c1000d048635f8006823f1aec003411d8d72001a08dc67f000504663088006822f183c00341158c12001a089c605000d04363018006820b180400341038bfe001a080c5c5000d03fe2e1800681f7170400340f98b7e001a078c5bb000d039e2dc800681bf16dc00340dd8b26000a06dc58f000503662c5800281af162400140d3800e161400240d1800e160c00240cf800e160400240cb800e15fc00240c9800e15f400240c7800615ec00040c5800615e400040bb800615dc00040b7800615d400040b3800615cc00040b1800615c400040af801215b400540ab801215ac00540a58ac20022051c55f001102862ae8008813f1554004409d8a9a002204dc547001102662a28008812f1374004409589b60022048c423001102362108008810b0b74002408185b2001203bc2d7000901d6169800480df0b34002406d853e0002035c29d000101a614d800080cf0a64000406585260022031c28f00110186090800480bf047c002405d8236001202dc11500090166089800480af036c0004053814a0012028c0a30009013e05080048097027c0024049813a0012021c09b000900fe04c8004807b025c002403380de0002018c06b000100be031800480570184002402980be0012013c05b0009009602c80048047015c00240218056000200fc029000100760028023000d006e0028021000d0066002801f000d005e002801b000d005600080170005004e00080150005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x383214fc1af1c310a7614e84571c150a760d78e1685370a6c22b8e06853706bc7094295852a0a6c10e8d3a8537116c6a4429588b2355a149c293052a087469c429588b6351a149c4591aa90a361468293043a34da149c45b1a890a3622c8d5285170a2c146821d1a690a3622d8d42851711646a84205840a0a2c2448cfe851711846864277853e09dc2448cfc84ef1184685423f853a08fc2448cfa847f11846844237853608dc2448cf8846f11846834235846a0a540568c0b051908d609b8c368417082c149828b04ee3022105c137186907be11f844d03de08dc105823508c514863458751097d14766fc84011bed146e12d80f503cd11de6ea8dd7080611da28cca370bc2234444b41a38346175c2e84447946e233c22344338e4e10ca28bc369081e11aa0e8c1d114122872224c001089103860d3843101d60382212c1a308490f560d1861508490ede10980ef07aa0f1a1dac933126a0edc1da42a180020a9c21782a08663069c09d810701c100260048330874718741d1434d83460d321a8c00906a114564bd898712e10a0e4068282856b069c15a45138c6a2b2431d450f84962a14127449987fa074424c855a82af055453b8156814f06a4053450b800e2062282c001104d06d60da89a08a03001442b44fd83a2156a27bc1a90c2513d644a8a36821f1abc516810e811f17e404744f380020a82278c897146d13be00185c689d3069c0704387870e28da1c4c389146d01c60d1807089cb068401644df836a137a25fc1a70d010cae1958a348667074450e4329866628d213ec3291469094e0048a248407068c2e841d38012158a056c27d015a2fac5f0866317c502b625f8253179a074c1298bcd097e02b41018bbf174e08fc22681ef046e082c23182351672296459d41d397722ef40e98202815b2e8c0568ba489c306c4139825485ef0bc417b819889bb27d43ac83fa89b71fa42f1863680fb01ec03e44d998c61cbc6324437886e0662269c0090ac51336393822289970acc08f872b033d132646888d91489118e2318b4c84a7094c5ea445388a63a42261c4531d1d12fe1298bd683df07bc5bc444d889a2e2225bc98712e512be1708a34893f13142588a42893739ac4c88e6c81e703cc03081e6892b360c19f8d84892332d43d38cb6891f37544628dd689171cf40d6819f000a0672244ccf5101a33ca23dccc3196a32dc549447791a6291223ac3e714d20fc2238c4c3146911be15f84f888d70fb455083e6882b230445e8a44865f04d412d8250859b17dc1684265898204ac246425f942a169a11ec2610495073e0e781cd0331083620984150bee193a104c6ad0e31081e09a824a83bf263c16641dd865e28d20ecc6eb0dda066a0ebc1a10b2d075637386e10335033635287a10f29002e0eb846b03aa07640f98c1103ba097c11e800b03be081c1048bf117c22fcc5d1820d019a2e945f1862716ed03365be8b91019a2e945f1863d170d03365cf8b8d173a2ecc5e280cd17b108f611e8bad04ca03645e0425f84ca036412f8bc517b6002c5f9446b826e30ea0ebcc4d189611ac0eb8c3c88d707cc606828f052e09fe09b8c3883e709fc235825317b607cc12f8bc688d72fbc1298bd5179a2fb45f18a7517c1094e0f98bc317820834101c1db175107ce0ed823d175d076e129846b08de07cc101846303b511be0f78b7a88d711345c54463969616c45a444619a02001c681445b9a7a001469f44599a960bb46a644579c060d7470244559cc212ac73144539d1a275474544519d5a074475742639d6a002475b425f847a2ecc131844d040e2e3a11ec25f08a207bc11e4451889a2e32227c6ad10061e62226cb850bf22e1a225c6ad10060b6a224c2c105e20a82223c82f113510ce351871e885300041738428885728244c0896e88530a9c150439788020fe41cb8636884f25fc4b8442590e2176c2e8442387ba108630a861703351076166819a82df05c40b78a3708322bd444c441b920a2bbc4834419912228da08fc719023e1c72206c5eb033d1026043819c880737546eb838311b628da1fdc9bd15ea270a113c363044d0fd64f989bc87c704d424e8154823b0474091871a87bb194c08283db8cba067a1ecc9d113890f5e05e83ea87ab29840f343d382560f46077818f02b10f1e10980ef03d10f16224844703310f0e249849b14850f0651a835d06650efe4e883ba877b28dc44b8aef1131041632981050c9d0eee4498a36877308540ce43b78cde19c452243b5927224d44998937033e19a43358a44874f391449d8e46874b235c46e819e8747176c31943a180b606721cfc6ad13ea249a1cdc93f127a29121ccc721158a1c7a1b9c80706e50e5e2f08a36865b0cb451a439598d231fa1c9ccb5043232da1c8c89b146d0e3640585f10eba0d0218ec9e7063908962608224871739d40da8e76870b2a3c12543839baa0efc6eb437f9c8a391c4a08943033d0df64e08aed13890dde6d38dbc835f383c0d78e1086df3a5c1b7437586ca0f9a1b9c7eb0c32284c36d83430fc5072e0e58ea086df072c74f4361926a24cc522435d883628d2167c6cf0d520b3a1acc9ed13ca29121aac3550ca90d5e1268a8b04910d56562865686a3283c4f6880914490d3e36d8a1312e50d3630a85d086971a3c0cf43498e521cb452241cb9d36072c74e43478d5a) (ReplayFast.packedGroup 6 0x75a0a2c145028e066233ec97912fa291233dc0cf0b560f7233cc40b07cd19de3aa875710061ab42a1819b0b1a03741044675900e1b943f1467390de21c40cd467193ea19be4e889c08cdb32d41178cb68cd7263c4b942e785ce0bac0cc46698eb227dc4de466793ea1ab43cc466597c6198c5f046519746186c5d241db946e36b41c181da8c9f154c4834235846a066a326c82f033d18c672286311c8d0cee19c833b14850af615482bd0651192651a84951b21171e24a8d8c8aab0ba418cc3ff06320faa151c40b06a60ea211ac9d1105a2402005c2790aaa002c2f78c4e801708d40054279980603dc60241ef854600ec0f740a9815209e42e34647826a191625c848c8c83136461e463d8d421cd43904631929625240cf462f93ea271a0bbc177125918ae164840b076503c607881010ca118a632a80e70c9d189e4fb89c08c472b1c31a4621946e20c42f183ba8c2b2b241c846138cb617ac32a44bb897612321a6c5f10699184613c83568c1f0b0c2794405880a238c51b460d806a1392193c5f7064d05de0bb892689f7147c27d84f888eb102c23a460b9b46169e6dd8dcd0b4d18264fa85bc8c0f14bc27c46058e4e067a301c51109f918062f881d4841732d43d78cb683b736d46e48ddc81b3076c06c820a8bff0bac17385c88bfb36342fdcd611aed08b634687f3045917be631819718c9179e6ea83cf1bad04c6351892d02621c822f2ce291c71177e41c819e8b83082435685c08bbb318c39e8c648baf32a42eacc8b192504b63508721025a1e6a2e8c6a10f3204b439045cf821a067a2e6c0f503c1172e28384f8874b32d43d98cb6838f37541d28dd68207044c08184f0838b07140e381988b9306e40dd81988b8f0984093824c8b8b318c39a8c648b871ab44c782090b8303c439045a78ade14e42b88def0ae60a742d345bf8bf20ea22dec7a10b2116ee25f819a8b7337346f045b79a3a0ac468f42c5858a13ca2dac0b507fe0fa417582e7039d16ce4c782088b4f15dc71085a51c5a38f472645a58afe115c0e5854d04fe0dbc14b45a38f46067a1f6c3ed154a0fa2127cc93195109261248a83049d166e09c81210f31165e32d85ed0ca9125e24b8264895b12b424645958bc61fcc31945938d5a17dc4fe87908b1f1fac2c7439787fe196c1cb42b190620ac451b45918d4a1e622c7c6d10fc5163637186df0335022e2fc808b0c9d162e13882548b13045c08c850a820f03a408384e88b0f178432d86368b0b1a440cf45838db61f8a2c0c5310a7e26f22a9c9371272067a21bc193006e055a21ac435086d152616384f28a8f111422181988a8b129c07a81511502054a0c7c18f0326067217dc9d1137d0be617c82fb0331150e0b189268a83059c49345399bc2378c1c18dc91b5636d229bce271c6d0a6e70e8dfb053514d66ec8dea8a6736c46e545279b623712291cd891b3d11866ae8d7288b3118422c448b9976333a244c2811949116e6478ca488ab323c6554137826e31fa016c02d18b5114e6208c5a853300b462a428b9882315211bc21d0a92376a10ec21d0a8e371a10ec21d0a8a36ca10ec21d0a86368210ec21d0912362a10ec21d08b635d210ec21d046e0a2c14c8d24843b08746af423788a608dc29c8ce688a7114429b8cd088a30a4429a8cbc85230a042998ca685030a042938c90850304dc2918c80826f01141488c6a808b00b41408c56805b099c09b8c42801b003c00681a1008a0b4c016441f8e6a069424542899406210a143c289050d01fe20f807e80ab107c02a41118a820442049c5410125076e0ed85528417076c5e8820b08aa2fa2133c1db04ce11445e9438b8716114a2a5c54b08a5153e1c5854e8aff152c2a7457d9c86394a2bdce411ca515e67218e508aef390472845759c4638ca2b9ce231c6115c66f9829e8adf374c6f3456d9ba2379a2b5cdd31bc915a66e88de48acf369c6df45659afe36522b1cd811b2d158614a8d68840b336c102455f99ba08122aeccb3198d156e6598cc88ab3321c64d455799123272005c00b18ed15560058c748aa72f4413341db8aa6076c5d54553974e2efa131cea504c50a5e7518262851f3a94754427f9d463aa2056c0ad18bd08d60568c5c801702b40058c6083e708d462240ad8aa609fc14b828f015a07cc6074553846a31222a8c235188d098e753826283973a640e544539d12114a2a7ce8708a5130e74284c28a9b3a0c261438b9cbe0e2a2a5ce5d0715118e72d846288af3964231444d9cae113214fce01053d0a766ff829c835f37f40d784571c1106be0d78e148a93370c2a3cdaf0a8b36742a1cd87091335c422dc21d1ab50a566958294852734a4149428d9a4e0a3222ccd230515087614c845908b6348410e8d3288b7116c6a0445988b2353a102ccef040909de6758276847f33a411f446199ca08da14cc53905321184671848919ed11862308d048a73333429bccb90a6b328c299cc8d0a4f31f4291cc670523314c140c137187d099e5f3820a826f115409b82910502301c5f28266826f04dc6194455979e11465d38bba83df2cec0f742a3967207ba131c2a304c61144759426384c63aea151c2a308aa1144758445584c63ae21c5c38b1ce61154734438b871639f2231c4631ce211547334463871639ea226c44d1cde1154732444d871639e214fc29f08ae))) (q (q (ReplayFast.packedGroup 6 0x24b2078c5ab03be0acc0cd85f301e1164e40585928f47096c0de82068047009c01183128dbb18e431b86dd007609ac0a9472787ee1c9a30ac3c911ae18523cfc23f197e334a3cdc1bd0df91e5e35689308f1309cc3b2c1b104a1169651b85e30f1109de08480e0847f1a0411f42058d02156c65782051986158466b856504ee0ddc33d85691af604dc6c885771b4a1d942d244598d0211623cac68104ed157e340855e8f1b1a04102478b93ea1ce23c4ca3713ae0eea30ac6150339016602d805902b115f671a82951c7a15f42d283a71c9900c601880330751010e1d98043075114f6296853d13850be6113819905f215223c3cd7d0c911e162478dc08bab330c23d84910ba91e06283852d06ca06f427c477f93aa274c0f04503825a2b3c2e844fd8a0613f23bec80b0d5a1e72349c9d10d250ae615c8a368d7716740cd42b98d760ae23bdc31b0ea316b4359472f946e22fc39745df8d82154c35185df125d1b3e2a98839125d02ee05980bb0d9e1a2435385ba8423085c1088a428d571d443a9819a897f1aac25f47798d5612fa3bbc7470c5d1dd64c7847f12e51dce1b489bc8ee31a3c56185868d0333841358cde815b1a04056876f18b102b60568c708edf318c6328a89189d1db66cd83691b311dae49c8a370aa6178415c476993aa138c4e14767804a008c0ad4191832a064452140498bb6080a01ec19d042601e40248051007a029a3b2cdb91c9a373471e8de10e061af23b1c35308161c7a1c2cc3d08a631b463785ef189e0a2a126c38504991d8620084f08e3f0b8438f475584b617241254493892612b23a7c9f50e8e16f42d187988e9703bc0d281588e93075438c458b8362162a2c1ca13100a18642c141d99426076440286190fc51d066ee8ddf091e3704293473f931e181436a87248e77263c17e47238f121c8a39cc6ad131e249a0ebc03b03ad1cde2fb8737076a0d8447286568e471a943c387228e6f1ffc32f86588e5f20bc28e45af8b5e09f2393c3fd14851c8e1ed865884bb097405a824a8e3f0fe41f845058ce61412359c80b0411155605a85548d1f178432d86388c9b27442a9864f0d661a3c3264717887e110430b43d384b60f4a382ccb5045632da37ec24b14da09422aec9d10d3d156e2ae855b196a32dc6568a93193d00460088015044e0b0420583a88d3f26fc57589c4866303b41984575979a194406c429f86c619e2146c29f0ae908fe11f828c8d0302b463945758d0215d214ac6811c5d0a4e14985b7052a35aa345c2931acd19ee1498d64853b37c414e4617817e1a2a23bc383146e071c39d873708ed129616c869e8027004c37e442f8c32185a1dcc99307710496065867a820f0494083442993a226fa178c2f10e090d7e221835e858f10bc1b182c70851114e2a88452894312942508a428e2710fc386c4410331163e40187590b1d1c1e43489f30cdd1c1621f860e8e0737bc14e47018336075435387430b3d1bf62a3860e8d1703040cc459f8d1612fa0a3c1470b3e0c3a0a3c5ad028d1bee49b883912511bde0bb819e8deb219c41d85048de70cec18b46ef8392181a2b9c43908760662038c0bf00e1047e0cd880d04e609c42d681d5023e108a2b8c25b03c904de2b88572807f011409b83950bde313a01ec03d007e0792341cddd035f1a0c6f681ae80a3013c02981e48093012402881e48dbb18dc56186388c0b1cac30246db900a1f8a199c9dd0665141641685048a6b14d414d46d782b6296c0ac46d38dc2263c4b946d1825e04cc0cc46cd931e07544b646cb81020672364c1e10096079a363cc9f092232a465f4193832605721dcc80f0011084e10983b88d8b0d6c28484f88d431c9c350872086bf0d7c361c2a505be183a23dccc508f6327c65446c18aa624b20eeca3503ba2a7419646bf93e60f62105c20b074a067a35ec6811c590e2654c83888d7717840cf46b98eb227dc4e3447188e212e44f9892e8d6f176c416819a875b0ebc54e83ac8743056401483a08d6b24bc56d89288d67274434e46b185520c4a0d1ca370206068a34fc32d05ae11c410d89268d3b240c56a89088d371d644fa89c68d3323742a9869780060f240ce4391946e20b44e883908d2b20ec28244df9276137a349c9f3138d1a464fa89bc835b318c63281a5035a06721edc65b07b501760a9805d02a9195e3298acb0cad039607280fd09d11a36042819c8d0f186c31b468581ea188601a813302a518560d5819e8c1728dc4eb86208a3b28dc30a84f48937126c28e8e1b1b2636946c6860a8b4f126c28e8e1b0b4d169624d85a48a97126c2a545718a3a15c214dce1b0a3a0a6a226c49b089906be28e81ae8aa309e42a844598b6e1162146c5b705190a4e2db82928ac316dc2b041f384f207ca016c1ef04f200b2056c2790159122613c81ef09110a4613c81ef052108760f785b704f2087214cc1ef04f20a62228c1ef04f21144667413784f207bc09b404584f207bc022426784f207bc13340d984f207bc06c428184f207bc1408caa8ab3002c2ac45578016155a2bfc49b0afd0e2e24d838a8a9f126c2a744638936118a22bc49b08ad15d670d85748ae7386c2b9429d8a3a0a7214fc51d1bea0a7a341ce1b1c3d1a0670d8e208c3f187430f819a8cff042427446178fd219d2014c1530052056209fc13b027e06620a3c6170dce) (ReplayFast.packedGroup 6 0xe54320803e823735bc51a8d631aee171a078c8e704a501d66ea8dd70bce1a5c0e340598bb60d32014ca35037e1d6419780a5101a096c03a83e106d21a8405e80c1016a18fc4e8861b090611fc2428487131e046c014876d0d4211fc03a83df0eb202f4242861b0c7e02d40df832f0236051c406898f13e61f8437a87c507b61d145068a0901e2177c15b85e105f2165c2f684f711ca22d409e814e80530d4c11380e909d21abc38c87210b6216ac1628029105e24dc28e8171125500a61ed819f0352178417c86f90052056402c819d00c60aec08782d703f607f404083aa858b1334249414f86c211c2078c5ab0a2203c208dc36913a225a41b2869e809f0c5c18f82a9009e0eaa03aca35023606fc3ac832f101a096c35080c1017e02d431f861b090611fc2428487131e11240cc80e909d21abc38c85ab0b5a0e7c575831b00ea1b042f0883707b6117a08fc80d0336047c2d68510823728d408d86a10dce19cc03089d10c7e256c39a86d512d206fc3ac832f014a096c3b680c1017e02f405a861b090611fc2428487029e20344c789f30fc21bd41ed81d50bb617cc32c8711124e117c16287bc829f1124205819901d213a40ac802900b2018c087853f029e1f0410d85050d551f0629f814f03f607b415d83af03d2013c0ce47bd81d206623b6c9670eda1d14575476d946a25ac3508759018202fc31f81bf0906121c4c7832f101a11240cc80e909d21abc38c85ad073e058c18d474586d20d941ec4735905e1ef2350c4c114691a0641783da8cf31f84328c72f057114fe29f853107b10eee41683ba8247032c06882250246193a31fc4b9146918f639a873d033d16de13587eb00bd044665a822b196d043e141810f02220a122bec72f0fc20ae42a6c3db024a16ac288cacd0cb107c607484e882030f6c31b40e783520aa204ec0e702021c7203ac63d0d420562030c075013a01840df89d1146a121407581f080c301d4030848704b6092a180c22707cd0be6289803b0fb218da075c3690cf101d603a85e305f20da42888969136a0c0451a80c1016a186c241847f090a121c4c78265081611241f88617038a101407583450dba202c31f820886030c0451a4511813a14440df83fb13e9144651a830185f20da424184490c2e03ac24c880a85f301d44eb809d04f31d1c0f8c9f5138105d6154831f0085053e13c83a903f613a203ac0c1013a120c4e88075037e17242888369089228d203ac061065e203407a8075093228d203aca3500c20cbc243848301ea030417c822709d205d435781a707be0d4c05f81f1101a11fc4e88485131e15344b38969028e1c642d5814f04b201d20a7c38d073e27d40cd813102ee053c0cf851d0bd60c022a6c9d1013a1a7a288c9f513811266437887106d2120c23f8485090e263c13284490c2e069c27486730d5e1fda180c1190601124e39a815885f328d4243848300c202fc06081f1065e203423f80f5016a186c04e8485131e0994224861709d21abc17c89690e3216ac4fa81310f8a067c1ed85e108bd0be64e8869e83e311cc07082f880eb0c5c0f883370426146c286851100e9117e36e840507af1f041f8409d837a0d9403087a307ae120c23f8485090e263c22f4075892612f403a809c88bf03d43fd8ab913ea24b449786af043613a4279861687af120c3c0425984b209b412843838b621d22192c74506990a6e3938a43062e02341f940f3806a1394192831281470e0c6d540a18a9a0dba04ec727062d01d625e833a80c3186403087e90e9a284c33a4073881e0f5a030ca1301ea1d6412d806108fe121c04b81590fd619d2030c29b0eb201cc4348369142603d4030850709b90186241847f090a121c22f849901e6079c364809d0cea1fac0ac802900ca01840ce808300ea028c05083b28537284c0de84dc84f313cc018819882bb06740c7803702b908de3e6857c807f1f24328803e83df1db432887c90d020a6c2db81ef04f208dc6f542058eda1f34102449b8eda1f3424d45a78f9a169a291c76d0a45159e3b6856686ef1db41bb402d8ca200b2244c6510f921222148c6510f920a4210ec76d0f921944340821c8533194414c44518ca21f2422840d98ca203621cac7c907290a063e48651050115663e4855880171f240058c871939072e3e681ca86df1f341b748138eda368a408c7c919091ffe3e48c82880f1db46d240838e4e290c20383f080e7284c3ff4071810601cc03847ff93a21a6a385c03b0e16054a3fdc0f50a0e117a3fbc5ad0e911f9e20980bd07cd04e6351813903bd1f86351893903bd1f7e39386f28b471e842d1400d806a00323eec5e30fd218641ed863b09b600ec3ecc405061d1f5e07584e88fa727f439c44178726327a02fc0ef0dae017c0f341d381ee240a042ccc11916116a030c08500c2067207ec41703a5038e07e80e309d11f3674989ff1d29155e3e48c850aad11ee657847a845f284c4e1422b845e08ac0ce47c998f206fc63d47c5931e05dc35647c186420c5a3dfc6bd1c791ef649b89088f77122c22c47b9926e1a723dbc3b114ce0eca139c273017a09223dac40b14691ece51a84c105e609f2022c651179a199402242678ca2099a3d3c67b1af51e960cc808981120ea2133c66504cd162e0a0858a8d6f092c0df89f713810ace51b851d0d6e0ef20efc92b15e2)) (q (ReplayFast.packedGroup 6 0x92c0ff80310182023c009809301d20a14140436d81d219fa0bac17507b227d2172c0c105c90ce620f8c6482eb013c2368a35098e102c164825b131e0ce43748133025e25b44b982af05da12ac0ba80430d5a1acc40585b10e420b5c15481a502a20c1c1f84339837a013c2398465146a096c0f8836505c2183c107c617049502261b68088810f021c1074013855e004c0cc43199b1a204a027ca35009e02d41708318838707040e18198863f0d9423a42e585ca03ca0f1c1e314ee0792143c4ab08350a0e30b825f81d2122a11fc395192908de1b386d084630e5422d421d8cee25b2027c471009d085e2058a34842337546eb85e70155021620780bd08d5013e12d804f024e02140d8827104a1081622681eb89860dba042cccb1772099c1c287ff187a07cc05688111932327c65685d519ae1e540278127093219945e6803f192a0214669823f0d16155c2ad878d052639546b78d7b0ac619242038567146a29742058de91c6a370418f876305c20cdc4098dab1b7636d46e68dc90ade14e4381828d03d6049c12d81bd04a205fa0f5ce7f046e06bc6ee85e7031e122c07a849a822f14c4252404f809e04cc09782270dd2263c08b418b9ac635da08bca3508160b8423583f10c36185c20280010582202c356878b13ea1acc2e081770466050c2d6883f0d1e097c01d82308157237430a40978bc223741de407d83aa1072034c35307e1013e08b8bb904b601a43c48bcd0cca04f40d8825104da02946278a35049a02fc027807c80ff36344098db4809f0b84027407d9cfe2ee413383850ffe332c64a8665179a0e4c71a8e551c4a0e9c0c5404f81ea102c4c784a70ec61b5c2c1809709a214fc26a80ab0a4a085c286807f009e07ac03e83df00320f2c1d7418b9ade28d46f48d590ec612546d582048237046c409404f81ea263c18a84a7012a0ce419d84d10422143426a81eb00fe01f400c8087009d045e03481168207196c0818658822f14c41b2825b0362094451a840b03fe124c3c5406980d20b8451a4069931e01a43748133025e089c4fa86ad10161acc2e085ad146a050c20585eb07ce0d040c5861680d301a408b81bf0ce1062e000831a831316ac38d411780d230f40f980ad0aae20445dc8267070a1ffc64c855b19961e3464f8cad0baa335c3ca8293189e096c6f482510dfa2f34143866518c604f41418c95010a1164669823f0d16358c3c38407023635f440985630ace370472a8e7f04b638d41d385a71c4a03d436b406980d20b8451a4069931e087403486e912e225b40c583650d5a28d4205837507e2186c40584050b821c840c4876313ea283408b86c080d328d41708a3508160d941f881bd04b6092c05e81bd04b60944143838d101628d420583650d5a263c03481bd04b6094451a83650a3e018c36b80e90c2e13cc27540698dae03bc0748617000213cc034804305520e0c16b421d931e158417686ad131e28d420583750c3602f4405878b13ea0e342ef86ad0f160e340b187490c9616b410e45df82c60754309812502851586405878b02c627d4356856107f61e643c88965021a17462e081428ac30c6c3ae80dd0e91126e71283a70b4d0a1e052898f050d018e052809700c61c9a245c25b024e1b5a19bca3505760cdc16b4283993e2ee45e684890cca1144245849119150a0637e82510dae018c1414205987a07cc056881104ce0e143ff8c9908f6335c3ca867b1af6155c2ad878d0ac215941bb8dc1040a126c2f381711aee06b46b082810f3d135e64a8084850f025c03184d105060a1c26b440984b61a12042cc9f0d8e32a404243af87660ebc15d84088b9f27444e345c799a608fa2cfc3b300861a320bac14901de05d41894583806e0cf4189448997722f3433284888a7f14fc393860289e70b04279453f85c21f7a291c043055113f610d82d689970b84265426984d213f2265c72709fa1bca18bc31f10250c5618b8a5b062912962b985ca828704c437b41178bc20ef408b84c9028618da24cc0bd0c21124e10d83a8890f096c3cd40a39b6e37243a080a31bb911c65098470890b275c3bb447193a21a6a1f9c36507fe02d41f9446188c2148a22fc3ff061d087618d834083df07bc10e8dc1091e14d2227c3430ce911262d0865d0a2510363ac858287d313340cf85ab0995095e137825704a10f261ed851280931d5c024439f8352154a073c0e7094904f6627813c80531214014839f01d628d21cfc029090e0d341cf87a30ce10e7e4e88a130d350d360df875904b6092a18fcd6f146a356424a85fc858b10141f442538dc21a9c2cf40498bea01220fec30702ad04f614c813c83db0adc2f083bc80c310141f54029805201841b483650ce1048e06085c880c3120c06080610b92112451a4061805201844e882c513ea07b4129898f065e20340fe89550e6a0c7c03089d103fa255439a8253065e00a44fa81ed04b6030405f80b50c36120c23f8485090e048c51a431f868a17442e0840c83fb094c197880d005227444fa89c703fa28d20f6c9690dce1b8433989c6824720344e88449024606641ed80e903e2117c0f6807b0bc607a2162c4c11469094e0148a1313a2201c12289f5138e28d40fec0c1017e120c22487bd093107ee2f3819d02e337541e48dd682b307040f8414f90d21a4a0a3c5d1089e05dc2e78790827b) (ReplayFast.packedGroup 6 0x27cc50983d883032384199417388a2116201ec7ed0fca0d8201cc00d043a263c3728971007205b40c08173004618642558157146a0b8440181fd007a0c1c11c421d843a28d211cc36507e108760068619043a00e4176816d030205cc0068023131e051c0fe421d85da0c54190836507e107f640187d3007a13f20a3c30503f900f61ae841308e100e6006898f0dca00f45098038807b0034011803d13e6284c1ec403588020c3c01a82bf058903e617083c6810b0d0c0a7403d801a18640a3800d004603e4042841d146a201c099812f057e091c11c846b06ba04942cb81c90dca263c1708763058a00f425584a709321f2c1de403d8b0607243f084bf033e001401e408581f204cc09782bf001a091c10e8023001a263c2178a0b14220e5451a87630802136c24d8084843b003437287db095e12644c78023146a1d8c3f0849b0fb903e60a380f904b608744c780230fc2003440384c3056e28d43b182e1028e07241eb8a0b14221f2c17c898f0ec60b84006880704b6051c0e480230956129c1de8401062a0c841b283f085f3160c25f8ac908020be418a8085076a0cfc22f44cb9426053a1dec7e109860adc2c3857d077a154c4ea807b083603dc0f043d7931e008c3f082e1001a072437284990b0612fc170840106ca0f5a261c0cf0a9912fe15b83bd0ca201ec2f089d50ae2067c002821284530d6c11440f9804603e4006449b93c61cba07cc98f0fd2178c4f180f91469087605e84e0828f263c011800d13fa1b9440185c3028e1f6c10e447584b61d92238c5f713fa184c32a86290aa6077c49786a510720f6a1e3c35b07f20f5a01ec3b70a1200f21cdc25b037a09421cac3ed146900e6257804d00710a7e2f684f684e71aa4290423d87b614441ee42378a0e173209cc39508a904861ad871e823f28244e789c4801b008c00681b104e627440118a350242096c0a4898f004627cc090800d146a0f645068a0913821f14042876305c2102c0d8825b0c36030405f813908020fc41b182270da2069c12884750eba047a0a4c2e1081611ac14f82370d6d04e62be880a810b197c1ed86610d460e6c0ef400d8f1622d451a82e1027202f4042829f06ce1b4400687548273126c40585ad064d04861b28023131e0524011898f0272072413985e313ae0d944f987c5146a102c170871f08d611c41f8861b0ec222944508355125e0484493413986ca263c20e8138829306f42618273146a102c1708149134e1c7c23583f10c3610042be880a829306f4139825b06ca008c4c7840b05c21c7c23583f10c3602fc20089d10fc219442be865d101a0944374823d009a139c25f807b03ca0f1c0f082150291130e1b2841d027105260a486b0897f0d9420582e10e3e0f5c23584710ec2186c4528354824304841ed40f986ca102c170871f08d60fc430d84010c6618dc07c867886df1af47148e3d1c723934724845706dd126e2c98475063504e64fe86ad0bee202c0bb87390f2622d451a813908160f6c1aa861b08d512662558774892727a433e4487839209ca23ac9fd10761ce2238c89d146a1d8417083f088bf20e44178500888f0bb41f8441f8f1e1c621c2c3850ffd10761b2808481e703cc1d943f387b6108431c43cf8592148a054c57504ce02a45dc43cb8b5619621b7c38b089a072c261828f06de098a05cc0f7120d003605c800c828f1b9440186ad028d0ebe509869a819b2b2c06643838da2092a18ecbb9187a2f34332803e85d7161420d423d825e04cc11e86d085cf0a5471e428588160b841f942699ab228d46b7849508c108f615784f282f702d411e412d9aee0c6206ac17f189d02960de84450886083a027c4a70c41008e0968a13009e008c099812f044e1194140846b081628d2047ccd70f29008e047804f050a06e42ff80d500461194027402385020d5c05282690c1a16c40bd802284d306e42e482270a91035605e826906ae03543064285809e096c125828508ca013a142c28108e607c2047c04f011e04cc0978227146a102c2358465050109a620780bd044e11aa047c08f009e09a414281bf0ce10a1612d824b050211cc0f842818182089c142426988ca013a047c269009e12ac4c7808f026604bc157897105da0b9c1428375081628d2047c1bd04b6013c12880a5011d09a60de825b0dd20944052804f011f28d4263840b011d04b62ae804f025a131c51a40ab879e02aa0bac3fd04d104b60ba898f0dca25b40968281081628d2140c24705da0dd2096c98f009e0bac0ba86e512da0bb4296838306ca15240de812d06da0a0451a412d82ea0bac4c7804f07060d942968a35059212c4262840b0c560ea42fc840b10061b944b682ed037a0d9412d86c509f225cc4e88759138e13fc4be8979025a132c003831d11be111c28c88d3033e0e441de851d013a176c47e84bf0336187c1ba80dd017a1962140c2ed0592096c1404383809e0ebc51a428188160a040218382807300e422f43af86ca102c22184450c2e11aa1c1c0350626017415442eb82ea263c02686e481e7010c04ac02f0d95015663687fe809b12ac4b94023931e030417580f3006a13941898023009a025402a84d5099d0b9e1b284430c2e11ac2058a34850b02fc30b82e70a910a0611387a4812717240f8401385a6004a047c1bd0a5a0b2412d836505c2094424383a90086)))) (q (q (ReplayFast.packedGroup 6 0x443db89ff05960e061fd8a3680d727fc3b4402180d600840cc41e18dca263c4b6415b82b60b8451a415b946a056c3b18a3682b7078405f80c1022e056a14fc65b11860a7a0f0c1e10fd21894509850b0dda1bac339848483c3091411d815b016a091c312850701ea078426a880506ca0b142e5875913fe1484291852500f610041c0816f0e7114963da83f08a470d9428380f503c201ec1ed852307e2100425386dc81bf037c2894523881628d2290c7af0b21045e1b281168a33102c1f84193806e064a0adca1309b900be3b382d9005e056a288c5e30d0d09fe1a2827f0f15140e21e85028a1b086c164878a89e710a451b41c381da00540e185070d910abe2b98199055e0a9e15384f2897b102c51a4351932a0d42208c275097a1042285c7590db514164c78972839b07343eb4503893a0b8c322450185e600d227ec3650ee513de1b483530ce228da272c9d513a2181c1ad8a36857b0af40ce44e193ee21a42e741e5848a08ec0f242db8f6e0ec42fc880505b512ee01d863a87eb0c341fa4119825612ea089c11902261e4a26dc41908020fc226ac507037a146a193c0d301920344193437595c20dd20ecc75903b112a617984a889a71fa42db44978e9a125a14ec2e305390cf619e8a3483fb034c0fe404d893a0132268c9c315ee26fa150c2df05410e2636f838888870d7422143c98ff20f22024c86b009106b600e80190359109e36a8426804f0ca4013827c877f154c0cf88390d69080e2e98202854b0ac415283bf146d133e35183da882b28d41e782c906510bc620a82f089870aa425fca3505ae297419444b192fe0d2a249c493125d125e509842e82b700ac0ad4435886a125a257c1ad02e512b606980cf131e1b3a254c7170c89127e0a087170975126e17987e6864327d419042a185860a8224cca130ce90f0e4ea850913850f0651a835d0782297416b438f826a096452183c309590e263af82b480a7377c0d7404b8096014a0b5c16d02d609f2130c26b04c218ca1c3c07900a20e3a029ca3700a60e241c34491992632bc2ea438780a6012c1c344898b620882238c61b07cd11b620582c90085117e4bf896e840717a4101432b946a0cac55382d688b31d64348445193ea17ac3ce444f893a191a208c4110a56134a221c21b04f910c64f989c4885b20bc3dc43bd86c60ef220bc3770ad10f264c2818085e30bc4386434b8aa6241c39a834a865b1fac1e441f98e9a275c4df41f583ea07e40f3404180820cb220ac0670e190dbe43486be8383070408340fd8a5203f214ec49d04c9028e6e080a30a7206bc14e836e867b010419e81dc88270864285440d997e0c3a203c92f15ba24aa094c9390252106a131cdc91ac6098a117c75913ea08ba1f7cd9106d90f5e5dc8bcd091219941eb43ed8c2e1d521ebc7bb092205ca1e3c6ad0b8204363c8810d0f310ef617784f286eb202c356854106e905ee2da817a86eb18043c8417793ea1ab41a086670b820436086817686e30e940e7c66d039d0ce6261819e825b28d46b7849502590c9e2f083b486431d644e04177925a05dc2cd819e84c735dc03f420b8416000c08841cb8396098a168c531055e13e2003c029000d0afe06584c2857309c423a429b8d1635ea14bc8030dc616b4104427f843616fa136c82d0d290926403844b0d5a17044fa85eb028505663568176813b09fc14b408d81ba1c72044c5310111018639887331489003604e83ca801336441924007837a28d40038a13083a0034003802300c226e44e882e106e217dc4058009017e185c36881588013131c40582e1131e0924004822902ea096c12586e9025e04cc15f808d08d60d7419385ab0ca2140c136829b0ddd05660d981590d5e0b4214dc4ff093d001e003802313a21ae2003c00714690a46093839a841f373c6f0417399160a443dd841702e502361fb83ef011a0c5203ec26900f907f606880c90571012630e8048839f0ce463141b3825e06ca0a4ce451276391a07ccc630c7a3192030c00d088a110c1708617006b102c1ba400988020c8403040078046001c4f9866f037e001c006802313e60f6433789a5077a096c0a484c708e611944c780bf00121b44000877a801307c41404007801a008c003820f08ca0b841b8846d08e612c42628159026604bc30b82bf08de09241f684ff13721c9c1368592800f003423282e106e2008c1de846d08e6131c25884c5131e126407c81fd039e05d4335897912fa05640978617006a0afc237824907ce275427f880d06ba0a6c00389fd138e08243ad80090b5a0f1a190c32106290f1e20a82b282b3096c0ac43bd877a083c23282e106e21ba4239825b02b10ef64f983bd037e19ba1dec6e908e6119412d81f10502092a107c1bf0392164a0acc159041d0dc61b8860e876b067c15b84f6816f02dc0638504872b1fac20640bb818e1d6c05d4331886206e419842938abe0a4a147c78d0525072e0e5828e84ff072c13f436d880e159a199c4071b750c962038db8815b02b4408430f99b21e520dbcc6f0ffd045e0db811685f3284c22741b383660db2172c4ab0e150b16216878084a70bb442c4175895205d211cc74304a508ce2ec8324843b12ac3ba41db843608ca051c0a303b507f609982e4817309dc05c867e80fb06bc2998ddc8073263c2d88a5d00f9003600680230072) (q (ReplayFast.packedGroup 6 0x22c12382450c4a08ec25c81290eb214b40254129825a28d2045c129045604a424b898f036628d41708005029e086c12382450c4a08ec4fa8759146a102c509880709fa080c27384eb00be0ea4021827f05520894045422b93ea28d43b18a3713a2263c50982e1081607d405e8625100e04940a7821b045613f44e383f110e208f42d885ad05ae066c17f81a7077a185a11ec1050d821ab2115c807024a1d7c1a187c50b5a108c082822a844b16c416b420394260fec1014129946a1d6405e8005048e189411d812d0a5a04a20fac14f02c60a7c0a78a35106e189400280bd0eb2059c0b1821b048e07d448f84a909561b9414441f594261b9451a82f308160d4440387e30fda1f9411e85b104fa1ecc4c781770b020a1c33083db03ea1ccc112428786aa17e4143423d8ca60f7433086a3047a07d214fca1303c10a265098976850f0a8c1d48a3706ca10a211ec98b0e661c92115c6a30d81084620582ca831f179c0b88211031e00dc36b815501ee0a1a109c28910b904a650981290ec627fc1c0404b8932284c51a82e108160b2424b8807065209f42d883230ca603142fc8663075227fc3b483fb0096134c15442038ec628da0fac359148a27244e341eb931e1e5a0f3c553080d077e4bf8310836725fc1a741af85620c4a0c6c481095614120a7c14f0f15013619b804d0741060625d804d02a5053e51a814f13a21d8c51b414f946a284c06b812d800a02f41238625047604a63728a1305c2102c16480c50b1e0fc41d4846d0bf20c8c2d882d904fa087415480df860e017206bc7590a79033e49c86a3125503161a9836506d228dc509855c816327fc29889c2810b161c3264005800a1d8c51a40419ade1a2c6bd85630c920ddc1928dcd0ade04dc2bb8de10e061af471e8e4d08ae0e2c04e81eb089a392471c8e29035e37740968dc8800b00140678a370c4a02d405e80b10995001605e8a37000a0adc31280b5008228dc4e88a370e5e21a2020c19f00821f3c3ea814e808328dc2f08a3508160b844e880c5146e21b427a882d1426053c04287c7008103161f8876110d100f6060803d0c2d01e60f880e903e9019e4bb84ab0c8901261ae812080830f6c11e80d70a25001600285f7100a1a9416a40218f521eb433e8128800b28d40608485000a09140d98617004200f4509836f146d00f615686c28043284c272835f146e21a435c4005800a008451b876314690086509886913a210c200cca350552131c02082bc802f007400c80ef031e122a002c42f048e091411d800500ce142402f842f048a019c4f985090476001400e801700f21fac033823b048e056c2178021000a063405f80c10a8e02f405a82450c4a037c02480c50aa620243fe803d0b0d01e603c81e70456084c40285f70f261ab201ec8df0079019e11d824702b610bc0108005031a02fc0608547017a02d41228625146e037c0c081df0092154c101858711be201430987ab11ce00f2024c18d003a005c0d5841b01ee019c20d86890356275439a8909065a20b402486ba80cf079c1158067033e27f425641df803a0064077818f0dad0636255897f07a1060600e80190fd603bc0c7848a81bf0afc40240b18cba032c3e787c701be08f2033c5e1053d001605880050036019c51b80b5017a030405f8547004218944fe8181031a189405e8805057d06360cf86a503bd02c60338a37017a02fc0608547016a008431280b1033a06044fe84ad0006067c35281de830317dc40284c313fa184c2f0829f0f620d7447387ab0cfa00f4165821b131e24ba01ec03d06c2161c0c68180840724dc49c855307b617b419340b1816227f20efc807131e0afc36040b18d5a02fc06085470df606a4058893903be263a058c625017a20140cf82be814f0b841f84067885e091411d850906b6029c36480570c2e019c1fc8386814f02fc060854713e612b451a82e1146a029c1fc82ab05520c52053c19d0c4a091c01080bd017e03042a383c50006263c05880a7018b02f431280c50aa502c63e887d5016225ca062c59706ba048451a40a7931e077c40387e10e2a08f203cc057146e03041568079081628d203cca350e3e28da025ca3700a201e402580a6816312ac4bf843680db19f425b40218dca008406080bf0e2e151c509850501620e243af806c8163284c4c786e50cd21d44186406d91f61342010ca13017a189440382bf017e03044c787e10dca03c405880bd01e2189440382bf017e263c0d386a90c2e00840ef8a3500da154c205859707e2239401e83968163104c05885f3018a1f1c1fa83c50406130c24940c5818a02c431282f8882702f4078842f0c4a201c15f80bf0182263c3f086e5048a08ec2098a35131e201c15f86e5078a25b429282ed0fc21f1c27689f30f8a067c1cb8522882727cc12484ad047a067c1ed85ad0b2e0fd4186819b11ca1f1c4e28001107627544e68617125e249c02b83610e1e104a261c66111ca1952249c7e5007a124a101c839033e0f6c26182028827104c0f34525829e28dc20581208a47102c1f8442f885e1d32249c49312e504b66b0812c8a43201c15f450b8b5a08f2217ca13085d130e45688a70ca903c64fc8809131a03c2096c12d1b6906460c886d6890b263c3f0415b8eb227d40ad80bf018215cc50983fb146e1d8c51a42cb946a0b8426140118816) (ReplayFast.packedGroup 6 0xbb451a840b059200d41f880bf0182004c17f832905b200e4405404183aa1aa415a86d3131e23cc4964031936226ec04680c5018e031471a80ab1caa023464f86730342332c03d8c3d03e602b400589b1137626dc6f488691b8221bc1b4812701520e1464c855b195a17540478293083a05ec18e84d70cca10842e3868b0252035c17680db146a00c418b8d59081604840de803506da0ccc2238dab017e373420283f70ade14e43478703051a02142f1805704c21974128837f101a09ec2de81c70082389407a857309f602c2042ca35006a02fc205812702f62ee420e8bcd0bde332c61e839b04f60e9c2bb808502e60354286809881af21bc43889b701561b32063c3751016263c0bb409982fa09f2042c1bd04b6049c6f48a35010a102c1708e2507e2135407a84a507ee026405840c590d202344dd8369146a102c29682c9075217e41a240ab826a02ac2818a34815728d40468673034226c44dd850105e602fc1e2849d014f09944c7837510160f1a046c08d024e0ae2046c67310e221bc0ea898f0ea101ee03d89bb014d01ee03d8673136e1bc438487eb011a25cc4c7407b80f60b8451a407b8ce628d457a836908160c7c1f88471089210142ce877105ba165403d888904b606f411b85530d39023638486f90de209ac0d08135093a06f4128824b101a02fc1e2808d05e628d2046c48d131e28d44bb84c10119029e34486d90ef1028e0df8626810b046c13480a28103131c015406f84b60f8a02cc75d00b101b649981b480cf0ba4246405d838a09dc0cc40578c4618e2026c65f0fde1442013c7e500da009a025cdd511a6375a018cd6f006100f6232803c808735bc51a84950ac900c63458030807b11a413e40319af61922015ca350816087a012c40f06c60f9a00ecc4f09b2007200fc491011d004612d8382800b0e540128245007a0b8424b8a13131e1b940188807018202d4008835d048e08ec312800506d20d94113835303e203a451b86af05f61c643e385b10c86060403d81e9042a0132002c03d00621b940028a13003e0b844038011048e08ec4c7835d0d5a1acc4fa878b0a1a170439085b10286110c3db82d703520874040874b0056067201ec01f131e1b941248031803e091c008878b05c20d7410d816b07820d741ca8147006100ee09e845a800737546eb85e703f61a64001818e806303140534025806200944c780050022007c01d89f506ba0b8406283f10d5a263c0d9801f05c2091c008892704360f040b681468077284c4fa82970d5a05640f0878b0a86094c10981da806302f440280b5018202fc00f89f50476091c120808b004a263c008835d000a18942608aa708fa0f1427b86ad02b20fc4493892d080a086c49c82db07b600c411d82470482022c122800102ce185c338832100ae28dc1bd877e806300c42f8838d084a1e7432c8a370b560de41bd85a304320792018c9f502b21ab4496893907b60a5c402858d0b76174407b8451022a1b72013c7e50fda2912012c0250436007c3c54025804a13ac0138763146d009e50984dc804b02f450980250f8e009c1b4836506a613ca013c02505c21f0c008835d000a18941d48043076617e4013800500220d741d485f90766009450982e10fd21f1c12289f50786112c1ae81f703c60dec1f84027946e274451b802704fa0ca42d880810cb2067432e862d035602ac34084da804b00f4509802505c200c44e880b5018200441ae8005048e08ec12084ab12fe0ca4025803b05ca01740aa8057044e03ca025c3a3011618bc43781d8804b2744509801106ba0b8402584050049012e31280b51426012c32e86350b32019c06382f880cf2744339869a809702d4312858702b6274439a82e100220d74002824704760214327819f01ee06ac36b832901e6031201ec763146d00c64e8801106ba1014170802587e20da434d401f9426009400f8247006200f4170898f0dca019a01ec031003e00441ae824505da263c11086e50b62201c30b8107041100c6372898f03c20bb400f82c9048e0914403803108e607c430b403180220d7413e85b1007a082200fc005059200441ae846508ce00c4403804b03c2263c37282ed03be09f42d8801f041206640b5825e807b09140838616804b00441ae82ef000a0d8c1f880c1017e0b24123823b004a0bc423284670dca263c0c681b30652037c20a4025800a091c1de801106ba0bbc1b183f1059208ec4c78025002a035c4e8803d146d0096021806f06ba0c2417f830b0c8a06cc0ab805d033a009416c412d888a0702094c5631ade35ea082c267051502c60ba819080ef065c392406f80de01dc1d9401d98b2015200dca35003600741084095826a02f41a6408b837e1d6412840798e5613ba035c801101e2912025ca3508821c4c17b801f044100464fa804b131e284c3728a3505c2001420580bd011607d4403814f0436189409484c10906092409880950096263c50986e5146a0b84002840b092e022c0fa8807029e086c1238245047604142d885ad065609f43d9834306e611fc0bb84fd00d602c42988a670762274403c8051146e185c1db802b00210416025898f017a18944038125020a1b043564095812a16b41a184fd075217e41aa83db02b104a6403812504fa16c408286c10d590256403841f064500ae04a802b02a9012e51a8005017a))) (q (q (ReplayFast.packedGroup 6 0x263c3a981a307aa17e41d683a911b6234c10d80cf07e60f6c0cf80ff0c6e03ec03687f503a20d6450689c6802702240fb8a35146e102c170836513ae00c40e485e3006a0fc405f80c1080a1d842a38013009a22f4460812f03a219f449980b88113022430d836508d6102c51a4089946e275c1b280e30fe6073451a82c905c2102c044803507e203041cb85470962141c37740e3946a0b8420583650a5e18ac164808901fa28dc4eb80310392178c01a83f1018210143b085470c16004c1e68023021204bc071810b04b2167c39384a30b0503f6262827501f9014e02985e503ea05240f641d193a6291433e87f503a107363f9844883971794724857b03ea072a0cbc01d032d072e10281cd039508f61ed83cb033d05ae0b5848a83d3322c06b801d01e2007c248808f022a36ac6b78107038a16e4381828d1c4a1efc2bd80f90c6205cc12a818b04d2073403f85330a4e02743418535040a17940f440c9819228da0f6c1cd040a02720ddca090791034e170840b00560fc416c82ff000d034606880d3081607b420083f0812f025c51b40c9905e235c28e408d99160232049c0c9047901e62d0807880e30d9c0dd8070802b0054097809283eb393c0fa40db9c9a036a12ace4d03e9081672a8204832339540c841cd9caa152a08dc11b039906e61bb81cc82db0fbc2b54139823615aa02ac05508f50236046813882b706e40b6403b82b600ea0fbc8e703ed023600e808c84a728dc4f183ba83330c6c270401383320a9400941ed83da28da0e7c43d039d092601889d114261ae2033c13500cd08b63a387a10459046624e843f0231083638981ce827b202c12d82e1098e09240938001058609440cd817d0b5a083413e40798b5601e2016c7290e5a04f200ec02d0039091e1708246849b051c19a42498452049c12d81230eaa05a4141424780ba0b1c12681c18da204cc09780bf0381073e171844e81bf073c5dc8bcd0cca037a122c9f313a221a41be40798cba0cfc03c41c188160c02030c98f13ea018435685c3038109060ff8201075107060e085d0847f1b84139423d81a607063a381c08477263c1e34237817e0f12066c74713ea03343044231818200d20e0c6ad10160702002c25b000a162a115c6130d81085661e8055191604e2053c689014d06e60b3815a809f096c07a804f058e08441138071033103b607681b909d1029e36c80a682170b242968478808f28d4263804705ea00aa043c53b036209c40858215010d08a609382e1008e0304306406987f201a201cc6ad101600e206cc6ed01b1002e056800a844308840cd42238bda0d52110c83b02f5062639e8188843f04443cf421d83aa1d420b6cbb902d9045e01a80bf022d059e5dc81668427071c02582228423129c108405d817e030402e41ed83da067a0b6cbcd0cca00ea07bc40d02da03da0c1c1830831078e1638198839f078c0e74211837206ec1638409033105260a48e4880bb0b1c02e42038636189a0e7cc4f07ae073c3dd41e3874a1eea0bbce2b03c504e60bb82030272190401f420992fe1b544b9420784b6081a101c18102ed07e6174822882ef327c654879f06e205da00ec0d70039063e4eb874713ea063a0fbc9ef077107d672a845683e73934231402d8bde00b20f8c0a10139077e71481de83d314dc72541e5852a15e20f1c2951c7d078635e857883bf1af471f41db9b9e378a0e6cdcd0ad9002e005855a832339fc2bf40db9cfe153a050ce7f0141024e007809281b32b8c0c8401b803628d201fc055007d02a609780a880ab036406d402d805a01520e2c3770ad5070e00285008383168c22841b793c61cd42a982ea836b0ff41f84061931e0562025c4030096018423b41b3946a06cc1a9840b05c20fe41f841b3942628d451b81b308160014235401b8576006a0d9c36506d207e20d3c36506d21a7a083cd59020d01b64c3897900d9065e0cb8ca88103020451a4139827206020d0c2e1000a00d20cbc5ef047d064637583f482430c6409041079ac2041a094c23f0271041e0838128829f053c26e410382f2040c0cf418f87f600c44e3418d993e1d1c2eb418187261e7a0bdc9f5068d019e24e8066803b036400e8c3c825304a46b78d76824709440918356820b284c26e40d981b201540db876f020905de09c879f01e605b61c9813082cf2f34332829882b717bc1184155824e0ae20a7c9d100621a6a0a1c00504a904f626486048263327c118408d81b608fc61e84d8803f156400f402d811a00b2094cd93064904866c983328237364c1b641158d1604a2083c68b1af903de660830e81e733042e340ad815a325a078c0ad1931002e056800a807f00fc22a40df807e116a06dc03f19290366133845281af099c2a840c7857a28d202ec6d100b9031616982ae814706f405140b385be0a9a055c36509ed02a621d81cc814f1d6c3bc405990e2016204fca1101e1026e00781c28123219c136401f8ab6007c147408d81b21542042c5f713fa1df203dc0ad001632642ad40419426116201cc5ab0e7d00c60188369146a102c002846a806300e401881a7136226ec4348369146a102c28082f3017e030430b83f1078a0b040208a35026a140a020c04105e6102c0e484110f6e0b44048809b013e0e3a020c49d014d00e601889b1137626dc438886f06d201040d380b30d9a) (ReplayFast.packedGroup 6 0x55410c84d500d9026e00180850ec628d2013c5f7100a186404f8041045e284c3ac84c310ee21d44e480d9004e0762049c763146902165dc80d70026322c0568bcd0cca00742488a37010a0414665808f00160a3c61e8045042a04544e888690e5e1c1c6f4848f1b560e9c51a850d097a12546b78d590536041c2fd816d00fe083c381828d0aee064404e80a104aa1efc1738e250d0603d4299816b04d2313c04981730bc203e2042c09b004328dc1b289d110d228344dc872f146a022420281fd06ca102c23885f710160d040668085098603f4010819e813728dc1248a3506ca102c07d8471080a0032049cc3d0bee19945e6801319162ee462780df02e6327c2ee85c50f060f6c1da400d946e274443481fd13fa13843ad81bf00b217dc4c786ad101603343b586c103d604f441d80750331000e51a8763001a37045dc80d70026322c0568bcd0cca007424883a7001628dc6d5810500b2332c6f4808f051e28d424a840b000635bc021803700a2006c20b8d590f4e00242dc8703051a15dc0c8809d014209543df82e71c4a1a0c6e4807f0bf6096c093815501ea129c64f8193049e087a01bc0a713ea263c21386d50d5a202c28682fd0ea2170c2d8819b05ae058c154839f03d5000e6e0800d146a12545dc80d70026322c0568bcd0cca00742488a37020a332c047800b051e37a46d58c3d04b6011410a81151ade041c0dc809302aa014400d8003193e16e42a2803b0e0600dc14680570222026c34140939b822ee406b8013191602b45e68665003a12440068a37020a332c047800b051e30f40228215022a36ac0498a0d141235bc08381b9146a102c24a8de9074e263c356880b0a1a012c2dc8703051a15dc0c8809d0142095417386831b9201fc6ac85fa81371eec131404b8bce012c15482250e35024e0068a37020a096c51a840b00b227444fa855d07f6069c43781bf06360fc403a812704a203fa03ac98f0439000e093825b1bd20e9c712800301c501964c786ad10160494115400d801a1d8c51a4051881637546eb85e700ea237400c82cb0196086c4c781e6801b28dc01889d1075e27d451a840b06ca0f9c1f88471018202fc202800d12fe1dc4080801b01da19340288a0d08921fc432e85a10376029c4bf80590dfe1be420d823506c216a405c4051813628da006ca37006227441d78365146a102c1f8800d024e0a4407f400d80ca28244dc8a0d146e00c400989d1075e332c5e68bb90cca30f4022821504b60d9451a840b07e210142388de9037a01644fa84951b82313c4c7880b0d5a1434028853104821edc1d4839b0192025c2fc86e9001a084c07e81e880a3263c51b8031068217e41d483b109c614b4028823b125a075434c839080cb28dc01889d1075e0d9451a840b07e20194093829101fd019651b8031002627446e08bb901ae322c0568bcd0cca007424883af1996023c005828f187a011410a81151b5635bc08381b904b60d9451a840b07ce02fc0608de9037a12546278d590bf601fc6e481db0e060a34049850701fa031403582c5094a03d428d80a9025e048c29486d700ca043a049c013074e15dc6d58dc10cca2f345dc8e250f7e014c04985270d0609a42f38171095d03b61b2840b07e20fdc1f380bf018206d40de80c5058a12942b9813b01da14a428f82570d5e1284041833b096a12fc0ee821b02c2137c494409b8026096c0938103018a03d4253809b02b9040e0dd80a712fe016432685a10cba11243f886f10dfe1be422f8973083608d44c6836101ba02e605c818709dd040651b81bb014e27444c782090daa1ab44058a0d0ea20fa41cc82b3119e23541a440ff8a1a05a40bf817d049903f6118811680db25fc51a8763146e1b544c7806d01f610144e88771085a0d2c1f4844900f2203437f8475120205340a581ae81f70d9404440138366004a071c13701f502e632e85a90cad02ce09382c706620fb2049ce25074e072a03bc65b0445004e0098763146901ae21c836b0165018609c87850235017671283a701fd015e173857b074e03f2009c057002628dc1164013946a015c009805d08020b84030836908160fc2030c013146e275c13c405d859e1fcc36a8a3713ae178c16e85a10b3a19cc07181790b4a13c4080819f0842234446c815f085614540168a4500d6162202bca370026275c4c785e30d5a09e4405818f00b2024c437836903aa28d4170840b011203ac238840500ae01dc05c874f00ba055403040b993ea05bc0f58185030501de0ea880b0d5a263c0db8701095625442d6875103ae01dc05c40fb8b7215dc38181910f7e03ea080c179020101de03b871881ff07840ef80fd832203ee12a81f081c728344f689c4819f186c235840b1469004e0098a370061033632e83ca8173049c0ab4013802603341b280b90c3611ac2058a3481730d9420e8a3501121014119880b0d5a263c51b85e313c608e412981d50336015c2d6810280af19742d5805701f61c92026c433158a1332009c06d009a121c0098a3706ca263c2f1803113ae27cc51a82e108160fc4202876102f2227445288a106aa133c493408985c21462026c04d00db186c1b2846b081628d2026c155002614c451b80310bc628d420582e1047e0d944eb898f006a0fc42028761009a094c03681d503361d42036ca370bc6094c4eb8179047e)) (q (ReplayFast.packedGroup 6 0x19bc3838c9f01d6370412782430f3e356408385fb037201fc6e481db0e060a340084015801a28dc0828001146a102c093825b04a20022008ca35081600340828003002e37a40d5850d001212fc1ab8079017e03040e3868300ae01740178e34801314340bf8098800328dc51a800d00b227d401a8a09141a00540008dab146e28d424a8003001a04146b7801319162ee45e68665003a06b46658c4f02ce002402c80351412283400a8c3d02e6062c03f825b01ae02b4248808f020e007c0218de90e0a0e9c042848f1c6a07141078d5904d21c0c299828d0d0601740f28191013a028412a817703de091c64f4001800206fc33780eb04860042000ca37146a143420580590d5a263c00180ef04b6006409786e90266070411387510d660e6400080890b6206940cd82d7014e0c1c18281508033003451b810504b628d4205805910161ab44c7800313ea092c0088427014e1cec06e819b0b6200042a18617007a039200ac80b0d5a263c51b805913a227d421380a70daa1cec06e819b0ce60e640af81630a3a07ac49b802c8023004c0068a37020a096c00180ef1ade36ac6658bb901ae322c0568bcd0cca0074248808f035a313c0b38009020e007c0218dc1037228d4286840b00b2202c356898f092a37a40d58c3d0dae05cc02d81a50312062c1cc871b038e01fc37086e703aa16c42dc8dc90ce6000413e87030d06185c011828d00ba117400a400d801a1d8c51a400d883a00340d08a34801b28dc51a80fb080a000c006801706ca102c238877112fe27d44e880ed0c9a10b401c400d901628dc51a80030356102c1b280fb08e2101400682bf13a221a4328400d9b8228d407d840506ca102c238880b131e313c51b8003035627d44e880310a1a002c0ac800d1c6a36ac6b78bb901ae004c64580ad0cca2f3400e84911996023c00181ad02ce00240838a35092a007c2b281b91bd20e9c61e8173031601fc6e481db0e060a342bb801104b606f4283806b0382017a008ce250f7e014c1348526801b263c3b886d507d1002e1b2840b0a5a18ac1d48097019217e411e40098252060409880f28007000c207800700d228da003c0bd0a2e107405e8671069a00940e08a34800701940038a35000638d400484c712fe011c20582c900320ca40d48071005e193403c4009800e28d402c84bd006d001e0038a370ec628d2003c0070012009c12d80031c6a1c1c0df8a350016049c128812704520b242058081097e059412f8147044e0222005cbb901ae004c64580ad179a199400e8491000e00240138ccb011e30f4022821506de35bc14d80590e0e28d424a808d0242123c0498dab00fe083c005828f022a01846f48703051a2744434872f1016313c0df80031c6a0034205825b06c60d9c008400d819e0afc6d58de9187a004c5dc80d100da03e402e817300f9002651a800906ca28d4205800704921d8c01083f108e2101400640098ec628da003cbb901ae004c64580ad179a199400e8491000e00ac1ca8ccb011e002c1478dc1000638d46f48a35092a1d8c2058a371b5601646b78043006e014402380191ab2105c3368071010e1e9c64f8009049e16e43cf87030bf60a3403f8dc90d060174017c33103c500ae01580031c6a28d4263852d06ca102c20a402b800638d42968007146a1b5440582c90b6616c41b2840b079e0b5a003cbb901ae004c64580ad179a199400e8491001630f401f8045005617bc07b8293146a102c24a8de9000e37040018e350ec628dc6d581051996055410a8c9f022a00ec6b780510032041c20b866d0b721eec381818b051a01fc6e4868300ba0cc4027402b946a102c0018e350592001c4c786ad1016096c3b18a3700b2041401a8a0d1412012c01580ab06c60d9c0df8010805737045dc80d70026322c0568bcd0cca00742488763146e0414665808f1ade36ac61e8045042a041c2dc849500160a3c2b281b91bd21c0c146806d00ba1a0c6e4807f1ab217ea008c1c10022185c07486d7005e00ac2398465002900ae356898f0056031c2d881a90b661c6c3a489650c7a20dc05b406d88160f9c1f8825b059203d425382110542070430b815301c20c1c2398328806b27d42ae83fb10de01d418d4007800e186c01a8a34800f001c0188a370ec628d2003c365000638d42968a35059203ec205862b0ec610141d48a37012e17e44e8806d01920b144c7880b019a034c20a8553033e16c4003811d0562240a036c12d02ea0d9429683af052206f412d82c5024e09bc13d850f014a13e414084ff0562020c05784b309460654058815703a60c0c26f40038006019651a8763146d000e054800300da21a400989d10e5e36ac04d8a35092a37a44fe802701462ee406b8c8b015a2f34332801d0922332c047800b051e010c6b7870700b2123c1d3840b006e006c6ac820b0f4e00240b6809f0bf601fc1078703051a015c2bb8683032214cc04e846101421eec12a87bf1c4a02cc1b18367027e019430d834c80cb08a403240b38036082c66587bb146a102c4e889fd10d2028c23883e701820192054c763146902363328bcd00262ee462781671ab202342fd40658026322c12d8155024e02cc1288c9f02b60354032878b02fa110a04fcccb003a1e7c0aa818c80db01b40d08a3480db026c00180130bee27f44c782090d5a202c4dc82cd0f3a) (ReplayFast.packedGroup 5 0x215540064001946a1d8c0028003146e1c1c3ad8869000e0164405800b018202fc0618001146a002424d820d131e1f8428582208017000451a800905d2102c1f34009800200240058207001d00260028a3500121d8c51b400f800606fc0d88592801b00041ff80b5042e0fac1708a3480170d8c1a9836513ea28dc06183df07ca00cc1f083690c2e003c008801306d20d94008800d0066010400540138006001c1ce83d90cde27443ae8073023e28344af8967146a02441018075098216bc3918737041a24b2008c0b5000100360df80aa8017051412e4009848a000a003ca3713a21cba002c005050a28d2002c41d0002000c0028a37146a012400681bd13e6001c0e7898f101a1f84004800b057e186c3d1400d80ee186c0fc4005946a06f40018001083a27cc008861b0026001c0e7880d001a0012009c41d146a004430d803113a2000c2f088c300ee01243b080fa802328d42808000801b073c242400b800618642904009877e000a003c25b026a050c1974005895a0ce2001ca350006000424d80950155000e00180070729000e51a800300020b8c002840b0452002c4fa825b000204ac0038a3505c61ab4405898f0a1a002425f808b00f20432001ca350ec6000c51b89d1000e000409a825b146a0b8c205898f13ea02ec356880b00b20bf42d585ad09121b040068673033605ec2f0808b105a086c27a811311ba07fc10083aa800f001c3b18a34800f19945e68bb901ae00740788c3d00aa01ec0008a35000e1304171833d000628dc00d8111008a00440aa8a13029d004664f8197081a0a4c0218de9074e36ac24e84951ade37040828ccb07a608a43cf81fb033a002c08384170b7201c471a8703086a0a3471285770f7e036c04e80a103e639242f286831b9201fc6ac85fa800b00140aa4007800e1d8c51a4007946e000c02c880b0d5a27d4000849d146a0b8c4c7825b026a102c01a89690b660e642d884890e96001a006c6730ce1002e000849d0282046424f8754800f1ab40008a3505c6039c2e84003800600040e18a348007000c0008a35053a140411482368007000451a85010c3603ec2028763083a000c51b803113a21dc44c786d5009a1ab440589f50a1a002c2e84003800228d43b180fb0a0228dc05f80c1078a019c014830b0002019c09a849d073606f412d806f02a6018c07484ff0a3e11ba000c00105c228d2000c0010ec628d2000ca37000e003451b8105199636ac6f489f50026000c3828bb901ae322c0568bcd0cca0074248801f011e28d424a80011ade010c00a81bf0362)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808a40400500000808000a000000004000000088020000820200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808a40400500000808000a000000004000000088020000820200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808a40400500000808000a000000004000000088020000820200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 59, 77, 87, 91, 122, 157, 159, 175, 183, 204, 206, 218, 226, 229, 231, 235, 243] 0x808a40400500000808000a000000004000000088020000820200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j18.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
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
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
