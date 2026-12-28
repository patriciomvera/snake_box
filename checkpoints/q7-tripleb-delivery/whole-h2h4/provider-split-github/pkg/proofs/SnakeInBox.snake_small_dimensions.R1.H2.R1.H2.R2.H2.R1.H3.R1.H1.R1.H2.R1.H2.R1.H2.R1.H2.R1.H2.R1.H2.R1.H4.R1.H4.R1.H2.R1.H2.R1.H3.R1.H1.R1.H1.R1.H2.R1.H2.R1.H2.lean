import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x14e8ec)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xfe17c2d81f) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1a22c448889) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1a233c6588f)) (.fork (leaf 0xee1d439853) (leaf 0x11f88e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1d22a452889) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d21a432849) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1da39452865)) (.fork (leaf 0x1ba2f45089d) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ba3646a895)) (.fork (leaf 0xfe1ec3983b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x184f022aa)) (leaf 0x18e31461883)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xda19426845))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1d6394718c3)) (.fork (leaf 0x1422644b889) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1a233c48851)) (.fork (leaf 0x1ea1d439835) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1e638c698b3)) (.fork (leaf 0x1822c4578ad) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba334658c5)) (.fork (leaf 0x1da1b43284d) (leaf 0xb5563234))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1e23a4738c9)) (.fork (leaf 0x15a2a4528a3) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19623445883) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x2023fc60881)) (.fork (leaf 0x1822e45b8a9) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 53 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 60 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1776e72a2)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xe619431823) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xcd593242))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x2023c4748b1)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1d633c668cb)) (.fork (leaf 0xe21b435865) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1d239c53867)) (.fork (leaf 0x1822844e899) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1021fc3783f) (leaf 0x129822))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1fe3ec758db)) (.fork (leaf 0x17e2dc4b837) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x2bb)) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ce19c31827) (leaf 0x1d239434865))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1da39471865)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b635469893)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1622b448831) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da3446684d)) (.fork (leaf 0xfe1bc3382f) (leaf 0x11d80a))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f63ac718cb)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1b23544c859)) (.fork (leaf 0x19a2744680d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x610a212422843084)) (.fork (leaf 0x17e2f45d83b) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 56 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(start h 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x150870)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xd619c32863) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1c23746a89d)) (.fork (leaf 0x1a626c49883) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x19e32c6388f)) (.fork (leaf 0xee1cc29833) (leaf 0x120890))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1da394668ad)) (.fork (leaf 0x1da2b45282d) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1b232462889)) (.fork (leaf 0x1d61bc35863) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1f61ec3585b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x2023e4748b9)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1578fe)) (leaf 0x1c634c61883)) (.fork (leaf 0x1ce1bc34867) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1d639c71863)) (.fork (leaf 0x1b22e44c889) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x10e1d1)) (.fork (leaf 0xf21dc33837) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1822c457831) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ba344668c5)) (.fork (leaf 0xe21bc2782f) (leaf 0xb956b236))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19a2744688b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x4e01c)) (.fork (leaf 0x1822e45a8a9) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(pinD h 62 1 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17def42a6)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xda19431825) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x116a2b)) (.fork (leaf 0x16e2644b893) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1a233c66851)) (.fork (leaf 0xf21d439855) (leaf 0xd159b244))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1f63dc79873)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b633c658c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x340380600a113c27048020) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1be35c63897)) (.fork (leaf 0x18628c41803) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x3f43f87e0fb1e43685d07a)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1151c5)) (.fork (leaf 0xd219c32849) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ea3a472865)) (.fork (leaf 0x13a26c4a81d) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e635c69893)) (.fork (leaf 0x1021e43a839) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x109151) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1762d459833) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x108a0f) (leaf 0x11e88c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1b634c6585b)) (.fork (leaf 0x14224447889) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x18620c21803)) (.fork (leaf 0x17e2ec5983b) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 58 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 80 [79, 78, 72, 96, 112, 16] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(low h 125 [126, 127, 121, 109, 93, 61] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x14f8ee)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1021842f851) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1a625449883) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1a233c6384f)) (.fork (leaf 0x1e61d439853) (leaf 0xc758730c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1da3ac6686d)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1a232463889)) (.fork (leaf 0x1d61b435863) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ba2f44e895) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1b235462855)) (.fork (leaf 0xf61cc3583b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1722d452895) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1568fc)) (leaf 0x19631c61883)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1e6394718a3)) (.fork (leaf 0x1722644a889) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c234466891)) (.fork (leaf 0xfa1d42a835) (leaf 0x124818))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1822c4578a9) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ba3346588d)) (.fork (leaf 0xe21bc3584f) (leaf 0x11b806))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1b235c6a899)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x5)) (.fork (leaf 0x1722dc54839) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 54 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x17a6ed2a4)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xe619c31843) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1a233c668c9)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xcf597242))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1ee3d479873)) (.fork (leaf 0x17e2bc5388f) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1d6334658c3)) (.fork (leaf 0xda1ac3284d) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1c22844e891) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ee3646b897)) (.fork (leaf 0x14622c41803) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1f63cc7587b)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1aa33462845)) (.fork (leaf 0x1ce1dc33847) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1da3a4728a5)) (.fork (leaf 0x11519b) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1021e43b875) (leaf 0x12681c))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x19a3144684d)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 57 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x173ee02a0)) (leaf 0x1822f45a89d)) (.fork (leaf 0xe61ac32863) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ba3546685d)) (.fork (leaf 0x16a2644a893) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x19e31c4784f)) (.fork (leaf 0x1e61ec39833) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x2023c4768e9)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d236464889)) (.fork (leaf 0x1d61ac3184b) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1d239c718c7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1fa3ec758db)) (.fork (leaf 0x17e2dc59897) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x2b3)) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ce1a433847) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1762744d88b) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ae35469893)) (.fork (leaf 0x1ee1dc39867) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1e22c4568a9) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1da374688cd)) (.fork (leaf 0xfe1bc3584f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1da3ac7186b)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1b235c4c859)) (.fork (leaf 0x19a2744888d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x6a054)) (.fork (leaf 0x1f22e45a899) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 55 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(start h 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1816fb2a8)) (leaf 0x118a2f)) (.fork (leaf 0xea1a432825) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1c234467891)) (.fork (leaf 0xfa1d439835) (leaf 0x123816))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1f63cc71873)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d633c6588b)) (.fork (leaf 0xe21b42682d) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1c629451883) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x15226444809) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1d21c434865) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1ba2744d81d) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ea354698c5)) (.fork (leaf 0xfa1ec3985b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1762dc59893) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1021c437851) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1722a453889) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1f636c4d85b)) (.fork (leaf 0x16224446889) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x19222424809)) (.fork (leaf 0x1f62ec5989b) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(inc h 59 6 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x16c6d129c)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x10aa13) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x12e25449883) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1be344678c7)) (.fork (leaf 0xea1cc31853) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1d22c454889) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ce35c63847)) (.fork (leaf 0xde1b43584b) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea39452865)) (.fork (leaf 0x17a2744a88d) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xfe1ec3583b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x185703604)) (leaf 0x1a631461883)) (.fork (leaf 0x390360680ca18822024) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1d639471863)) (.fork (leaf 0x1b22644b889) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e2344668c9)) (.fork (leaf 0xfa1d432855) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1e638c59873)) (.fork (leaf 0x1e22c4578ad) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x19a32c6288d)) (.fork (leaf 0x1da1b42682d) (leaf 0xb6565234))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1e23a473869)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19623c45883) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x2023c460881)) (.fork (leaf 0x1822e45b839) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 53 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 60 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x152874)) (leaf 0x17a2b44e83d)) (.fork (leaf 0xd619c31843) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x16a2744c895) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xce595242))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x17e2c45788f) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x19e3346584b)) (.fork (leaf 0xe21b43582d) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ce38c63867)) (.fork (leaf 0x1422744c821) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1f63cc758db)) (.fork (leaf 0x16e29c4b837) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x2bf)) (leaf 0x1ca354648c5)) (.fork (leaf 0xee1bc33827) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x3343685d09e13826c4901a) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e635469893)) (.fork (leaf 0x106a0b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xc214426811) (leaf 0x3e83f07c0f51e43905a074)) (.fork (leaf 0x16e2d4598a3) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1da3346288d)) (.fork (leaf 0xfe1bc2782f) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1d638c6586b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ba36c6585b)) (.fork (leaf 0x15e2444788b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x640a813024043084)) (.fork (leaf 0x17a2ec5983b) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(start h 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(low h 77 [78, 79, 73, 93, 109, 13] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x172ede2a0)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xce19431843) (leaf 0xda19416825))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1be33c6584f)) (.fork (leaf 0x1e61ec39863) (leaf 0xca58d240))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1da3945686d)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b234464889)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x17e2e45b897) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x18c7112ae)) (leaf 0x19a324628c3)) (.fork (leaf 0xee1a433827) (leaf 0x20238440861))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1e639c718a3)) (.fork (leaf 0x1762744d893) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe1dc39837) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1622bc48831) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1a23346288d)) (.fork (leaf 0xde1ac3384f) (leaf 0xba56d236))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1ca2b452825) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1f23646b899)) (.fork (leaf 0x19a2344580d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x5b036)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 55 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 62 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x154878)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xea1b434865) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e2344678c9)) (.fork (leaf 0xfa1d439865) (leaf 0xd259d338))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d636c678cb)) (.fork (leaf 0xe21b43284d) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x14e29451883) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x15224444809) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1161fb)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d21a433865) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1d239462865)) (.fork (leaf 0x1ba2744d88d) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e636c698c3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1e62d459893) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1021c43786d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x15229c52889) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1f636c6585b)) (.fork (leaf 0x1a224447889) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x1322240c809)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x1686c9590)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x16fed829e)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1021842e821) (leaf 0xea1541a815))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1fa3746d89d)) (.fork (leaf 0x16625c49883) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1be3446784f)) (.fork (leaf 0xee1cc31853) (leaf 0xc8589310))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1da2c45682d) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1d232463889)) (.fork (leaf 0x1d61b43584b) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1ea3646a855)) (.fork (leaf 0x1f61ec3985b) (leaf 0x128820))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1722d452835) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x188f0a2ac)) (leaf 0x1a632c61883)) (.fork (leaf 0xee1bc34867) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1d639c718c3)) (.fork (leaf 0x1722844c889) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1a233448851)) (.fork (leaf 0xf21dc39867) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1622bc54831) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1da3346584d)) (.fork (leaf 0xe21bc3384f) (leaf 0xb8569236))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1d239c64869)) (.fork (leaf 0x16a2b4548a5) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1c23646b899)) (.fork (leaf 0x19a2444688b) (leaf 0x12c828))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x7)) (.fork (leaf 0x1722dc4c839) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 54 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 61 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x153876)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe61ac31843) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1aa2744a815) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e2344678cd)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x122894))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1ea3cc71873)) (.fork (leaf 0x15e29c4782f) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b63346588b)) (.fork (leaf 0xfa1b43584d) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1822844e821) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1be35c69897)) (.fork (leaf 0x14624c41803) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ca35462845)) (.fork (leaf 0xe21a433865) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1ba2844e89b) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b635c69853)) (.fork (leaf 0x1021e43b839) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1762d459893) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ba3344684d)) (.fork (leaf 0x10616f) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1f637c6d85b)) (.fork (leaf 0x19e2bc4780f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12620c09803)) (.fork (leaf 0x17e2ec5989b) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x176ee62a2)) (leaf 0x17a2d45689d)) (.fork (leaf 0xd619431823) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ba3544e85d)) (.fork (leaf 0x16a2744a893) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e61cc31833) (leaf 0x121812))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x2023c4768b1)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x19e334658c3)) (.fork (leaf 0x1d61ac2582b) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021fc3b83f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x17e2dc53897) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x2b7)) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b6354698c3)) (.fork (leaf 0xfe1dc33837) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1822c456891) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ba3446684d)) (.fork (leaf 0xde1ac2782f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f63b47586b)) (.fork (leaf 0x1171a5) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1c23646a899)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x72064)) (.fork (leaf 0x17e2f45d8b3) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 56 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(start h 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 93 [94, 95, 89] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x15587a)) (leaf 0x202304588a1)) (.fork (leaf 0xea19422825) (leaf 0x20230440841))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ce394718a3)) (.fork (leaf 0x10d197) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e234467891)) (.fork (leaf 0xea1cc32835) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1f63cc69873)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d636c658c3)) (.fork (leaf 0xfa1b43282d) (leaf 0xb4561234))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1d239c728a9)) (.fork (leaf 0x1c62cc51883) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1922a444809) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ae33c638c3)) (.fork (leaf 0xf21a432829) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1da394628a5)) (.fork (leaf 0x1ba2844e88d) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xfa1ec3585b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1e62dc598a3) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1021c436869) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1622a452889) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1c23746d8d5)) (.fork (leaf 0x16228448889) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xba1340e80d)) (.fork (leaf 0x1f62ec5983b) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x16bed029c)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1be17c2d81f) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x340580a012223846010) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1a233c6584f)) (.fork (leaf 0x1e61ec3a873) (leaf 0xc658523e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1722c454889) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d21a432829) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ea39462865)) (.fork (leaf 0x1ba2844e81d) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ba3646a855)) (.fork (leaf 0xfe1ec3585b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1e62ec59893) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1857032aa)) (leaf 0x19631461883)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1d6394718a3)) (.fork (leaf 0x1722644b889) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21d432835) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1e638c69873)) (.fork (leaf 0x1622bc56891) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1da334658c5)) (.fork (leaf 0xfa1b42682d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1e23a4738a9)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1c23646b8d5)) (.fork (leaf 0x13623c45883) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x2023e460881)) (.fork (leaf 0x1822e45b899) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 53 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 60 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1776e75cc)) (leaf 0x1fa2f45689d)) (.fork (leaf 0xe61ac33863) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1aa25449815) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x2023c4688b1)) (.fork (leaf 0x1622bc5388f) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x19e3346588b)) (.fork (leaf 0xe21b43584d) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1c22844e899) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1021fc2f83f) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x2bd)) (leaf 0x1ca334648c5)) (.fork (leaf 0xee1bc33847) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ca38c52865)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e6354698c3)) (.fork (leaf 0x105177) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ea3545a875)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1a23344684d)) (.fork (leaf 0xde19c2782f) (leaf 0x11d88a))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1be3746d85b)) (.fork (leaf 0x19a2b44680d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x2402803004003004)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x1646c1298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(prev h 56 7 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(start h 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1508f0)) (leaf 0x17a2ec5683d)) (.fork (leaf 0xe619c32863) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1c23746689d)) (.fork (leaf 0x1a62cc49883) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1be33c6588f)) (.fork (leaf 0x1e61dc39853) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1da3946686d)) (.fork (leaf 0x1da2b44682d) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d232462889)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1f61ec3583b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1722dc598a7) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x18bf102ae)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xee1a433847) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1e639c718c3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfe1dc39867) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1e22c457891) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1da344668c5)) (.fork (leaf 0xfe1bc35867) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1b235c64859)) (.fork (leaf 0x19a2b44688b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x5602c)) (.fork (leaf 0x1822e45a899) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 62 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x17e6f52a6)) (leaf 0x17e2ec5783f)) (.fork (leaf 0xca18c22825) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x202384688a1)) (.fork (leaf 0x1ae2644b893) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c2344678c9)) (.fork (leaf 0xf21d439835) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d633c658c3)) (.fork (leaf 0x1da1b43584d) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x10e1a1) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee37c6b897)) (.fork (leaf 0x13224444809) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x10ea1b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ae324638c3)) (.fork (leaf 0xd219c32829) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1d2394628a5)) (.fork (leaf 0x17a2744d88d) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e635c69853)) (.fork (leaf 0x1021e434839) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1e62d4598a3) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x10a16f) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ce2bc53827) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1f636c6985b)) (.fork (leaf 0x16224447889) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x12222408809)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 58 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x16f6d729e)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1021842e851) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ba36c6685d)) (.fork (leaf 0x13625c49883) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1be3446788f)) (.fork (leaf 0x1e61ec3b873) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1da2c4568a5) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1b232463889)) (.fork (leaf 0xda1ac2582b) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ea3646a895)) (.fork (leaf 0xf61cc2d83b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1887092ac)) (leaf 0x1a631c61883)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1b22644a889) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e234466891)) (.fork (leaf 0xea1942a835) (leaf 0x124898))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ba3346584d)) (.fork (leaf 0xe21bc3582f) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23a473869)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1b235c6a859)) (.fork (leaf 0x13a2444688b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x85)) (.fork (leaf 0x1f22e45b899) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 54 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 61 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x17aeee2a4)) (leaf 0x1822fc5b8af)) (.fork (leaf 0xe619c31823) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1aa2d44e895) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1c2344678cd)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x122814))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1f63d479873)) (.fork (leaf 0x17e2bc5382f) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1d636c668cb)) (.fork (leaf 0xda1ac3282d) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x14227448821) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x18622c41803) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ca33462845)) (.fork (leaf 0x1ce1dc33827) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1da3a472865)) (.fork (leaf 0x1422744d88d) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b635c69893)) (.fork (leaf 0x1021e43b869) (leaf 0x12689c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1762d4598a3) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1da3746684d)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16e2bc538a3) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1be36c6585b)) (.fork (leaf 0x19e2bc4788b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x11620c05803)) (.fork (leaf 0x1f62f45d83b) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 57 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1518f2)) (leaf 0x1822f45689d)) (.fork (leaf 0xd619431843) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1aa2644a893) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1be33c4784f)) (.fork (leaf 0x1e61cc31853) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2023c4768d1)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1d239c71867)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021fc3b86f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x16e2cc53897) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x2b5)) (leaf 0x1aa334628c3)) (.fork (leaf 0xde19c31827) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1b62744d88b) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ae35469853)) (.fork (leaf 0x1ee1dc39837) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1622b454831) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ba3446688d)) (.fork (leaf 0xfe1bc3582f) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1161a5) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19a2b44888d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x6b056)) (.fork (leaf 0x1722d44c839) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(start h 2 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x181efc2a8)) (leaf 0x2023045c8b1)) (.fork (leaf 0xd219422825) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ce394718c3)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1c234467851)) (.fork (leaf 0xea1cc32855) (leaf 0x123896))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1f63cc698b3)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d633c6584b)) (.fork (leaf 0xfa1b43284d) (leaf 0x11a804))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1d239c728c9)) (.fork (leaf 0x16629c51883) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x19226444809) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1722dc5a899) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ce35c648c7)) (.fork (leaf 0xf21a432849) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ea3b472865)) (.fork (leaf 0x1422744a88d) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1aa34c62895)) (.fork (leaf 0xfa1ec3983b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1021c437831) (leaf 0xc4581300))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1d22a453889) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1a224446889) (leaf 0x12f82e))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762cc4d83b) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 59 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x16ced229c)) (leaf 0x1822f45d89d)) (.fork (leaf 0x1021842f85d) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x16625449883) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1a233c6388f)) (.fork (leaf 0xea1cc29833) (leaf 0xc758723e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1d22e454889) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x19231c62889)) (.fork (leaf 0x1d61bc3686b) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ca31452865)) (.fork (leaf 0x13a2544681d) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1b235462895)) (.fork (leaf 0xf61cc3585b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x15687c)) (leaf 0x1c631461883)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1e6394718c3)) (.fork (leaf 0x1422644a889) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1a233464851)) (.fork (leaf 0xfa1d432835) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1622bc56831) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x19a32c6284d)) (.fork (leaf 0xe21bc35867) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f23a4738c9)) (.fork (leaf 0x16a2b4528a3) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19626c45883) (leaf 0xf15db256))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x20238460881)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 53 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1528f4)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xd619c31823) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1aa2744c895) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xced96242))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1622bc4782f) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b6334658c3)) (.fork (leaf 0xfa1b435865) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ce38c53867)) (.fork (leaf 0x1822844e891) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1be3646b897)) (.fork (leaf 0x12622c41803) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1ee2dc53837) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x63e)) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ce1dc37867) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1da3a4728c5)) (.fork (leaf 0x10d19b) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b635c698c3)) (.fork (leaf 0x108177) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1181f5)) (.fork (leaf 0x16e2d459893) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1da3346284d)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f63746d85b)) (.fork (leaf 0x19e2444788b) (leaf 0x12e82c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1f62f45d89b) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(finish h)⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(bitC h 57 1 5 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1736df2a0)) (leaf 0x1822f45a8ad)) (.fork (leaf 0xce19431823) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ba3546689d)) (.fork (leaf 0x13a2644a893) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x19e32c4784f)) (.fork (leaf 0x1e61ec39853) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1d234464889)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021f43a83d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1722dc53897) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x18ff1862e)) (leaf 0x1aa324628c3)) (.fork (leaf 0x1ce1dc34867) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1b62744d893) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xee1cc33837) (leaf 0x12581a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1822c4568a9) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1a23346284d)) (.fork (leaf 0xde1ac3382f) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1da3ac718cb)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f23646b859)) (.fork (leaf 0x15a2744888d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x6604c)) (.fork (leaf 0x1722d454839) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 55 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(prev h 63 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1548f8)) (leaf 0x17e2dc5783f)) (.fork (leaf 0xda1a432825) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d639c728e3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1a233c64851)) (.fork (leaf 0xfa1d439855) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b633c6588b)) (.fork (leaf 0xe21b43282d) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16629451883) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x19224444809) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1822e45b8b5) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe21a433849) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1d239452865)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e636c69893)) (.fork (leaf 0xfa1ec3986b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1762dc598a3) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1021c437869) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1622a453889) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1b632c4d85b)) (.fork (leaf 0x14224446889) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x10c15d) (leaf 0x15222414809)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1706d929e)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1021842c851) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1c23746a8cd)) (.fork (leaf 0x16626c49883) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1a233c4784f)) (.fork (leaf 0x1e61dc39863) (leaf 0x120810))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1da2b45288d) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a232462889)) (.fork (leaf 0x1d61b43582b) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ba2744681d) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1b23544a855)) (.fork (leaf 0xf61ac2d83b) (leaf 0x1288a0))) (.fork (.fork (leaf 0xba15422815) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ea2d452835) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x15787e)) (leaf 0x1c632c61883)) (.fork (leaf 0xde1a433827) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1d639c718a3)) (.fork (leaf 0x1b22844c889) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0xf21dc39837) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1822c457891) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x19a32c4684d)) (.fork (leaf 0xe21bc3382f) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1d239c54869)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1c23646b859)) (.fork (leaf 0x15a2744688b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x87)) (.fork (leaf 0x1f22e45b839) (leaf 0x14b866)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 54 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1538f6)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xe61ac31823) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1be35c6785f)) (.fork (leaf 0x1aa2d44a815) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1a233c66891)) (.fork (leaf 0xf21d439865) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ea3cc59873)) (.fork (leaf 0x17e2bc4782f) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d63346588b)) (.fork (leaf 0xfa1b43582d) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1c22844e821) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ae34c63897)) (.fork (leaf 0x18624c41803) (leaf 0x12a824))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xf21a433865) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1422744d81d) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021e43a869) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1da3344684d)) (.fork (leaf 0x10716f) (leaf 0x11e80c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1be36c4d85b)) (.fork (leaf 0x12223c46889) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x14620c11803)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x176ee65ca)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xe619431843) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1fa3746689d)) (.fork (leaf 0x1aa2744a893) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1e61cc29833) (leaf 0x121892))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x2023c4748d1)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1b633c668cb)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ee3a473867)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1021fc3785f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x2b9)) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ce1dc33863) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1da394718c5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ee1dc33837) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1e22c456891) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1da3446688d)) (.fork (leaf 0xfe1bc3384f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1da3ac6586b)) (.fork (leaf 0x15e2a4538a3) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1b235464859)) (.fork (leaf 0x15a2744680d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x2102202402803004)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 56 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(start h 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1558fa)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xba15426845))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e63ac728e3)) (.fork (leaf 0x13225c4a889) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e234467851)) (.fork (leaf 0xea1cc2a835) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1f63cc59873)) (.fork (leaf 0x1622bc568a9) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d636c6588b)) (.fork (leaf 0xda1942682d) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1d239c72869)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x11e23445883) (leaf 0x12b826))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1722dc5a839) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1d21e434865) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1da39462865)) (.fork (leaf 0x1422744681d) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12789e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1e62dc59893) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1be344678cb)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11f80e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1722a452889) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1c23746d89d)) (.fork (leaf 0x1a228448889) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xda1341680d)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe8e26b87308743176c3a1871e873f084c3b986c70d7d0e7613a81d304c90e6e37687308733084c36386be872b071c134438f937a32544dd438d97b6271c5b789b687171f441c3438994a629540fd4387925e24a410143858b1207940c1825e86f722ec48e43738bb624bc47b43718d322f421b7c42306d7155c2904369944628a45f443678ab62e2c5ea435d938a0d721b2c3e307920d861bf838103ed0d7e19c899706bb272410143558d3a2f421a9cbd50aae0d460548234869b1bb452a86be8693040408181fe868f30dc3c8434596c62d54294434396f22f6a1a0c95512b207ea19fcbd5047e307411d433d87c62f4219dc40317b627144df4339932606844cb433786ee0dcc0fb433586fa0dec0fb4333a0ae419a15bc2b71d810cc615b8ebe865f0adc75e432d856e3aea192c2b71d7109061208dd8863f09046eb431b84823752188c2411ba50c2e1208dd084ab09546e5430584aa372217fc2551b8d0bce12a8dc485e309546e1426784ce36b2177c2671b550bb61338da885d7099c6d342e984ce3692173c00b1b390ab61568d5285cb0ab46a842e3855a353a170c2ad1a99095e12b8d3285070a0c69142dd85063482144c2891a29094e1448d1284933414124825319ed0b5e1248cf2809f2f2402742d596aa18ac3c842d396f20b3e4418aa88597255c5ed42c987b60f22025cbd10096035a162c6e70e710af639f86cd0e390aee4318abb11350ae67698ed5110a2f6a15bceb500023ada15ac7b70f721eec3de82031292252c5f442b397aa0a8c37887aa805703d401580fa8563023c04242af94ae29640fd418f831e1c7a145c71d18d61c6a13ccd2b1a5a18b2133cda10426368a12acdbf0de63702126cdaf182e36c2120cdcd044a373a11bcd8f1b1a35a46088d6a8017002c6bf8d8a80170abc15882ad1aaa0a5c6a3828b1a6e0a0c69482790482093412a8267046e002c83290631971002e0058cc6846f08dc66a426784ce337a12ac25519d909361268cfc84830904686427984f2346a158cd571acd0abe156829704ae35ec6be8d691ad6355c6b18d531a8a34cc6958c0b1a5909261248ce1040e338a124c24919c90ab66a4821f1a950a5e12b828b1a69095e14b82ad04ae094c1248d071a12340467a8cf719e233940528ce2855b0a2468b429785063492145c28b051209e468c428b8506349a144cd0f00063442141cd1d0412347a13cc24104ae342a120c24d048233ea126c255049a33aa12ac26704aa3372133c26704f2418c8308cb684f3002c6624267846e334a12bc24104a633e2120c24d048233a2126c255049a336a12ac25504ae418482f8cb484af002c6614255846e3342129c2410492339a120c24d04823362126c24d04a6417c82e8cb284a7002c660424d846e333a124c24119ae0924126905b20b232ba126c00b1979092611b8cca84830904124905d20b632c2124c00b197d09066668237979a3322005cbc9197500260048c69001508be0048c67001508b60048c65001508a60048c630015089e0048c550015001e0048c3d001500160028bf9000d08960028bf7000d087e0028bf5000d000e0028bf3000d00060008bf10005084e0008bef000508260008bed0005081e0008beb0005080e5e78bcb17c907fe5e68bc917c507ee5e58bcf17c107de5e48bcd17bd07be0058bc7001107ae0058bc5001107160058bc3001107060058bc1001106fe5de800a836f2eec00541b5976e002a0d9cb8d001506c6590800a835f2c7c00541ad9636002a0d5ca33001506a644c8006834f225c00341a5912a001a0d1c893000d06864488006833f223c003419b911a001a0ccc88b000d065e4448006832b221c0034193909a000a0c8c8470005062e41e800a83131c1c00341878e0a001a0b2c703000d058e380800682c31bfc003415f8dfa001a0aec6fb000d056e37b800682b31bd400341578d7a000a0aac6bb0005054e35c800282a31adc001414f8d6a000a09ec651000d04e632780068263193400341218c96001a08fc649000d047632380068237191400341198c86001a08bc641000d045631f80068217184c00140f78c22000a077c60f000503ae306800281c7182c00140d18c12000a067c607000503263028002818b180400340c38bfe001a060c5fd000d02fe2fd8006817b17e400340bb8bee001a05cc5f5000d02de2f98006816b17c400340b38bde001a058c5c7000502be2e18002815b170400140a58b7e000a051c0070b7a0012050c0070b76001204fc0070b72001204ec0070b6e001204bc0070b6a001204ac0070b660012045c0030b620002044c0030b5e0002043c0030b5a0002041c0030b560002040c0030b52000203fc0030b4e000203ec5a1001101ee2ce800880f315ac00440778ad2002203ac4f7001101ce206800880e30ae4000406f85620022036c2af001101ae156800880d3058c002406782ba001202cc15b000901360aa80048093047c0004047822e0002022c0b7000901060578004805f01fc000402d80de0012015c069000900a60178000804f00a40004025804e0002011c025000100860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x72c0fb45738692010c06c45718b1e0f2a256c4a3095a2f9a2b7c883137d15b634d8bd081c30d240ff804301c115ae0ed81830b1e0a6c12f4569829608d22b3c1cb0109159645988b903f5158e221856188e211cc0ff455f885e10b40fb455990ce28044af8b51132515464cb8c911331152629d84190a59151e5458bdc87d72f6c4df83eb13691516122823c8a8708d411d804d0a6f091c0ff45318d4e1aa45f4451b957a2ae455b8abb04061a8428cc6a317d1145e7ef8abf1fc11456101861b06ba2662289c74f17d1144610b8c070435143e10180050691142e35686af17d1141e30f86948a0b1d7c3ae8be88047162c0114503914e07ea019c9d913a6080a016c7cb17d1009e5608ac717d1008e0168023004e00cc07e44fd93722f6a262ca4f149a07ea1e0c38711e900e67098e28806f397c1258e60806b21841014033804e00d401b803317a200b401c8003004a008c58383f307da13145e883f3142e2c1c1e08bd4886710cc5ea44fb8d92122c5ee44f988320ef227bc88307b911f6209847c89eb26fc63b89bc87832f6c5c28a2f110606844db8635070e228447a41a197a20f040d0869289e72f44098811f0d2511fe23f8be689e3101c47a44ef853e03fa276c6c90d7d13ae3768aa889d340441149012872b203c412839518620982273c6c903f5131614d80fe87d7046c1f5440b9fbe3f845668acf040503c65ed888316f203c2202c2a501fd0fce407840a81a3080c430899a804f101401a80330072034401b8003004e081c5838bd107e6116c3138861098a080c39f871a898b116c31384c489cb303c07c44c58c3e0ea443081fb0d82080a260c3cb189e0f1a202cb07004a00cc5e884c50816008c0138033007200b401b803501a203e40558c0f17aa20dc001820717a20fcc34a8bd50982101407786f10f65138e7a28f5689bf228423d4191832207ea268cfa7044e3ea2246d031091913160118027006600e40168037006a034407c8003040e02ac6078bd107e6203c34a865510662c1c260cbd50e2e10141d481fb0dd605443d944b9853e03e2259cc510a5112be3d98bd4894b1064291445388a640ea246c45320710e7e376839e8917104c21c447d8a7614aa21dc52b185e1482218c1a3034e23c2204c263185a097a1f8c195032e23c21f7c80f07db1c640af8716878304841e043c5974e2bc21e0c3c104050eb621d8bd483d31b3c1014153944228241e440f1881a26d2068c035006e00cc5e88039004a000c10380ab01e20eb40f480d10b162c1c50b83c508160bec38c815f02a50f16583880f07561c640af815281a3161c5e88a1701a2074c12f40d1960e2f4440787170e32057c5ed8a2f08b60fbc06843c187de069447840d197b6220c1c780d107da0f0420c8bdc82a7228422d88f515de0e1c0a981910c2e07ea1dbc76b0d7d0ece29f852683d30eb407880ab006a00dc01c8033004a081c1d98039006e00cc5e880350b0e285c0128b070006081c1ff81e908460edc5ed8a2f17a2203c1f886950d261c5c38c865502be0f040d08bdd07da21dc43e840903f6054421c8bd5105a1eca1dbc1d304bd07a60198bd1007200d42c38a17004a2c1c5ed8a2f11060f740f48bdb110628bc01a803700662f4401c8003040e203c1f883b7078a1a4c38c8bd502be2e140d089b683d3105412f840b17aa07a422e83be87672c1c4508aef07662c1c5e88a1708b6064421881d304bd10e62ab83bc87db2f6c4de89b707060d9c2908c2f0a550efe5c28438875b00d40128033007202ac0788037040e0eb423e858f17a2285c1f6825f185a098a1d6c3ad0b1e2c1c5d483ae875b02ac078802509162f6c0198bd1040e00341d68b07077d122e12f8c2d04c50fb65ed8a2f160e116c5e88003101e1c5c38c815f07de0fb443b82030c2e0efa1f7c12107dd122641484858e821ce223ecb07114211ee5778cad15d911963a0874517d1117e7ef84751fc11176392871888b723cc64b88f088b327545f44453a06a08b481b44518de22aa2227cc53079d10f63c1878103f510ee5bd84398de21ea2206c971081910de3bf877d03f510d632b8694886705440a787b281ef03dc0fd443197a2203c1d5869502a619540fd442594960b4a1f8ca2f17a2203c34a83ff07e110560ef825e87e31c5c0a7865507e21c62207c14f0e2d10364b781fa87e31c8c1f881fa881720940e98260881304c40b08202880b2f443498717026205841c38404880f24ac4968be8880b080c43088f087e7288450483ca872b20941ca41a182720e1c10181a111e10fc644e887d12390ef60e683bc87df068410143ed97b626f465389b687d706a410143bf91422e9c1578af4876f00cc01c8037006a008c01680f907fe100c10383c5160e161c5e8880f142e1a54349865517b60edc441871907821cfc5ee841907d622740fd8153155207345c383be87d72f6c4418925070e04e41c789b707062e1c0e6852087bb247c64b891c878b00d40198bd107550f0e4338b5115150f0636481fb113a217447943bf88320ef629e8528876f0e2416943b592ee1dfc32b86148767163c2ca83b1960e0ebe4508aec827704ec36a8bdc815702ac5ea863917b50eb64b886550f0618521d5c80f05f50ea644e83a790b623ca17dc5dd160e1c5a17ac2fb05ea07da1d2cbdd08821124033847103fd) (ReplayFast.packedGroup 6 0xcb2268cf9509a2177c7d044d189a23eb231fcf150be30ae4780431b9da20c6a188cecf06210bfe76682fe8bdf3b2417942b9864a17bc2f88ec705723b5a2f8c5f11dc917be2f78ef2856f3a5c15b42eb9d2a0baa170ce9305c117ce74782dc864b1bfc19285f31d1a18fc74e45f38be63aaa37fce770dfb398c37dce4d0df338dc37bce270beb38442eacdfd06170ba46f542f19b2609e2174c5c30baa0c2c1788db31b220ba22eacddb1bb9170e6c083339ab235b2129ccf104a50b966778252855b0ccc15682e520990ab6156905486670ccc2e182e52095170e156905289d313a480785d5200d13a6274901886630cc480685d520090cc62749016865f0cbc2ef8fa4865f13447d8432d865a177c7d1432d89a23eba18dc31b065a0ae476f432d8be23bb218dc5ef1df50c46188831b05723b7218dc5f11dd50c462f78ef885ff0bfc18882b91db50c462f88ee885ff17bc77b42f385e60bfc15c8ed885ff17c477342f38bde3bd215bc2b705e618fc75242f38be63aca175c33105d618fc75142eb8be63ac2170c32f05c218fc75042e18be63aba16ec32d05ba18fc74f42dd8be63ab216bc2d706360a246db82fe85af376c6f0427984f20c4417982eb1b6909e66ed8dde84a70b842e1827905ba094c16b85f48deb28bc5ed4513938e270c289835c8ab7156c2b745438a862f522b3c2090152159a091c21302f6051c09146dd84e604dc10d46db82ea17f2323c3df0c8d1856104861b0c2916d639f85b48db3082404680848dab2c1c1d744038806278c1e645b78426105c09681228b530f8c2d445458e8616da298c2090152021228dcb010daa1c72276c21309d9050e5ea81430a89141e55b8ab90a62146a27fca27145e0f3a030c05d00c21cc2266c21302f20524091447797a2195428343b584120ed2159c29b05650aee00282ba869b084c1a6435b899a08a423b835b09fd1a5e5e8869718e60d5236bc26118460992362c52918a61492272c4e501f90e7e52a839e8d7f1ec45ea46bd8f5a2f5235dc7af17a91ae63d58bd4800f001c41f46b78002214a35aca8d17b908b61168b928d3b001444d4599845e166206dc0db17a11a5634a8bd08d271a4c5e846538d2e2f4210fc21f0ca51a6e4de8bda8d3326dc5ed4691937e2f6a15fc001057d089e1138a34888311045ee468f8426048a346c2250e111a26104808481bf037c5e840d781ae2f4206cc0d917a1037606e8bd08d0f081c018444988922f7221fc43f17b911162228bdc8887110c5ee4447888e2f72342c22909fd1a0e10986be847308e45ea423b84762f5211ec23d17a91a065478bdc8cff2a445ee467795262f72339c22f177119c64dd8bda8cdf26d45ed400980122efa336ca8917b90e3e1c78bda8b4b082430a42ed80121692171cb070e350a2617682e31b2e08dc6cc8d7f1b0635bc6ab828885c735fc171466b838e19a614d826a80673db40198f6e8cc72f44405862b06e119461f48a010795193e70687471c1d0f0e1e18bdc8b0b00242c285a48b93081c45185eb0b910b1639f82c48c9b2bc464c8ae88beb17d468142e385c6361a2e3c5c72055192e2e3902884f309e469745c38b8634f2324c8671432264a10ec21918320872323c3e910ce266a322c13500d2086a1accf2706b23ca2321ce5f0f7e3982320cf6d13963dba0e1c7550386080c00281fe8c7f3a6c1518e988c7b39b47378e5f1cc2394c61c8e4a8c773c9c4988f28867b1ea45ea404b867a012a31ccb0115e116ce1c385b30405188e2c5826a8c27052c4168bd48c230f3462383c68c1f2f74168854b088118364e389c317d1182e4ab895b06d511c65ee82cd08e21112304cbd101be2ff406d460797ba0b4429d84408c0b2f54121823c8c0713740b6849e8c0322bc2ffc5d311e517f613d82608bf7079c0f281f68bf31bc439845f782ea0982173c0bb018623c214bcbdd083212a42204267840e172212bc8a115fe23ea12acbd50dd21ee43d6424d92c225740fd424195fe2914579400b849a17dc1208255050636f4133800b1aae095c6af82e7046e35ca005c2e7046e0a5c6bb8d890016367a2fbcddb1bc909366fc8df70bee379c12645f7850636e4182831f05df376c6f1428385de17dc1718d8905060a5c6bc45f79b360b8c6bf8d8685c70a0c6ba8d57051309246ad42838492095c6b0424985c617dc2fc8283051217d412445f984f234c22fbc5c31a7d17d667f85ed1a0117ce75380071d5117c677080051dc517be77788a51de1177e7cd84031f3917567ff8b092001171e813854120490b96823822f20910ab6827800920a10a5e12b8d65055a170c14b8d4284af0b942e3827904ad171e2e18d4084f334ac13c8bd1013634b211ac23517a917165ea86f1105a1ec22e1cd39015634ea2e0cd8d1b1e1aac35282028b7f173c34a45bd915a28242e888f28b771774504845a8b73087c0ff45b78bae1c7a2dac6e70e6d16ce43088fa8b6328545078be88b5f1eec3dc83868b57000417e85aa8b5b069c10145ab858e0afa2d4cbd107ca189c1b845a79fbe11e47f045a3947e16865808aee8b3f228457f8aee87370e6c0fd459d8e6a15f406282028b372f745478c911521165e1b687d3080d15f6398815b0e690db63ea87d9070d0d8e1b6836303fd08fe11f8bd48af7290452181fa8aef0ffc1e545758392))) (q (q (ReplayFast.packedGroup 6 0x24bc45d49eb8dce2ac40c387389317262c0e98275053609924f4cfc51fa5262e324898b07fe0f1c1868a4b15de2c1a4f1c7cd040523fe47f871a92e717e4378897293c338d471e49df97aa1b9439c8165095d277659a8b3115d1272e5ea86e50d7e059439c498b931624bc45d8bda9317272c4c5864917aa2df45ed498b97aa0f8c4c58b0693b3046410149d7826e08524e9c53d0a59273e497889a939719240e98bd504ea1b5c372873902ca1afc5be8bda937f397c3e68e60937b031c07e49bb826e111a4dcc99b0242264a4dbc85b0d6d26d614982a108d90a06140827b160e0af20eec30f061207da0edc1db03ba07da0e8c1cf03a207da4d7c9211926248a26fcb0709bd262e5ed835d127a1bd464983cd09fa286431a85b2927b24f45ed49859f1e28647c8497d9d8621a4762446f8c6a19c409e86ba88db11bc23649778d22046c33743c397ba28fc57f86d1078509c613f827117cd1b06360868292eb1bc42fc8973816e1ce24a6c7b7129925c610185b310c225be63788f8901b2f543dc880c92bb219c12b462f8c5e18ac06b49518d0607ea4a7c6211329239e14f80f48c9319240e988e711920f8c50c8523109e14f45ee494d8f7a2fa24a5cf651eed252631b81fa928f027404a80b90b39239e3248bdb128e324c47349478c9224bc449493b853e05fc12f46498c920f8c1e4830106060bf42fd85230a7a2f7451b8aef1601192649d81d30c9124fe5ed88770d22069449246498a4614f45ee884704ea098451b859f03060614324493d92620d7433844158536105249dc1d304ea1b5a49cc387040621dc492493197b631dc31a888692330f7c1e449178e2e02f438e490395f62c145f4490196220dca324c5230a7a2f7458888670a822f6c21d8367120202ac36c879f03ee0f240008a190c92191c47980c906ba174c39f81fb0dda1ce2480cbdb12061bd464983cd09fa28644e289c9120223ea481cbdb110619ba480c90b0b390b8e17188ff98f61c62475cfd71fd1239e497889891bb0ffc1e348d791062492469c7010bbe114c32582ef091a0c7a236c46d17cd234643e885d14821ada467c7bb0405233618783090bf5232e5838aec91930f3462483c89177224c64988989137176c44b48998bd2248a44bcb07112b23d464688f6912717a449048918c421692447c11b0c6a156c5ea488d870e080c4318256911718a44ce48898f7618d435d488797b60d7410188770d2122165e885d911ea208c0618c710ad921c630e85a490df151c0b1867690db097c610826482c30584336486b8bb623d4062871890ab1734133485397aa1b943dc86be90a306240ae86be909f2bfc433884d91e602fc47d484b86be0d7431480d090930d7410188611331211e0e988458a7e148a421c4ab0c0521064338b61132520fe2ee8b1111e51326264849e907b2f4450b85dd10772f44315881d0d2920e6101835d0c52266241bc29f01f520ce14d80f49047030c05f865290332d8432448178472306c11d481383c607843cf480d8dd21afa401c1df0f491fb60d68aec8f8f135448e474d870e1f1c3a647e38ba2099a3efc17103ed1f765e885070f5e1f6e2eb86968fb30a6413547d7923a24840cb859c8fa7174c13347d182921a3a3e7c203070e21e449247cb97ba19dc33f88630f8b1b4410147c18cfe068c2a347bf947628f40fd47b3895e320c35d47b183ee15d409147af95762af410147ad8c5a2f423d5cb0115e910fe5ee8137097e0b443078c57087d1ea629e81d70a45051e0a3868e885310ac21481f68f4b0a6413d816904d51e8e01e81810d0d1e7e189831503ed1e6e5238a4903f51d3620387c1070d1c1e43e86b68dff28044c946fd9e9a3d7a37dcf2b1e7d0ae615c8f168df33c0c78b45f39e063c722f7c5f30bdd1bde7328e788d67399473f463f876e393a2face391c9d17c671c8e5486170c2c71442e985d238122eacded1c090c966f68dfe85e70b7431f8f2c85bb0ae42f88f1885730ae416e82f3064a3b2a15cc2b91e090b762e382dd0dfe3a422e3c5c30dfa39ea2e1c5730df6399a2b9c3b70df239421dbc3b70dee38ea1dbc30b0bea38aa185c2f10baa3852178c2e906163802158c20900260cd415842e985e20ba46f7401b803a006c2b98bd08063003c006820700be0bd401840858412023c0ee808483871d340de81c2866728f410986ed0d960eda117c81f045e285458b8b5f17710aae5d986b280a30aac028424984921c1a13cc2491b0609e42e18d9485e3092417883331b0913a627485c68e0713a438147018e021c0a3c9cfdd1fdd1dc67ed8fee8ec33f747f6475f9fb63fb23aecfbd1f991d6e7de8fca8eb33e2c19747559ed23df23a8cf6b1ef51d3e7b48f7a8e8f3d147ac47339e463cda395cf251e6d1ca67928f388e4b0c6c78742b79d0a0ada389ce87056d1c4672e8e708e1f3974739470b9c623912005c00b1c411c260058e1e8e0f360c17842498e0e09246ae47079ab235c2156d03f05590c7e81e82ac860b40fc82142efa07a410a141c2831c110b5e1418e0680170a0c0058e0a85130b5c6f842838e0e0bbc18f830505120a0c6dd470785ae37d2382c2d71be50ab682082ac88a740cc22945c7a046171a381d0210b8d192e80e864a89d33ff427447019ff613a2198cff90661177e7fb8330865f3e64197432d9f2e) (ReplayFast.packedGroup 6 0x2f6c4ab8b7d0ce1313652282029893173c5b54c458d961a0a621c19b0405301604189551102301261fc58b0a4d30f652582d2844f28441134c3b8e861cda61bc29b067d30d65af86728e77030405a873a986321ec4ba82028dbf1b7c3604c2f8a461a2420f4a2b83be28aa5dbc769176d30b654081fa883f107c21081f697db2fb45ee45cb8b96099a5e6c621179930ae1ff83d298470a6c1ff80fa9503021c040876515013086433883e95e715ec57947058e0a1d6a3a9c60d0e721d4c3a5835c983f2f6c3204c0381f6300c07f4c1b946e1eaa60bcf7318272d9c7c184d0902f008400c8bd50a6e029c40b4c1180ca12e22a1c02100322f5414d8542981f2f441b88c6b0ad9281e3a18a06981b1de43bb81fa9817061c1014c099b1e04346c64c0796b619ca602c57b10be1ada600cf27189a3ca24b6c96d17b5140e456850297ff293c5744bfd940a27ea1bdc88306f52fee08486a517a12fe65ea86350f9a2fde35d8c810d792fd65278af097e70a6c07d4bf18cae18743b38bcc97df05bc0b981f681bb03745e84bed8da62c042a34beb868222425f2c5dd104a1c5a022c215008a086a5f1cbd51c92190c7298e68962f177458b4be1944e2f6a29bc2450a6d2f7e1ba853f0a592f66373873697af1cfc372873897a7155c0e686c4877f0efc5ea4bcf92ce25ac0fd4bcd92d618dc2d24a1d894e287231ece6f0c7a39247294bcb8d0e07da5e4c5eb178f173c13349bf849226fc101447f97a228242ee865287133f7c7f085a708fd03de1c480f6973f12040ff8acd173d2f1650f8fc68ab302642ac4bc38c4e080a5e0c6610cbe07ea37fc09901361bfa5dfc63717a92ef6055866e8fa305ec3e84bbb944e19ba5dcc77b176f2df45a346b58d6a2f725dac05b09c91eb6405862b0d29026e04d87ac97671dbc5aa8b468d6b1ad463e867697632f744cc8869025e11025d4c12f04292e7e0018202972f220435b4b93944e13da11ccbd5047a303c11c4b918dea1a425c7c12f08812e364558a6097172c1c57a456f944e15ba5c4c87b09f92dde51c80f796f22d1a020c0f9008203d2058c0b1032603da5bacf2f0c752dce07d84e5014e016c2b04b6d91f621340d28202894312842644059842a016410c4105820a041c5f34127824e05043474b6b8da62c0438b44a58a7612920fcc1fd03f211025b4c53d14552c661128202956f2d5453b498b90d22b6c35b498594e62652469c8d32012262a469cbdd20123f643c98b1911a51d6680488d28e0b26143ac44d1930a13422f7cab70e09170e4be85ee85ff25f417f4253956e094c2e18e7e862325f4188472592fa1c9216bcab705ad0a2655b828885d3094c55b82e885072adc14142dd956e25f412982dc8573094c55b897d057118fe55b82530c7d15ce55b82530ae50bce1298ab712fa0bcc79f45c7956e094c2e34ac784a62adc2e18e7886172adc129830a846f2adc1298236876f2adc12983b71ca91c2e005870a8e03402438044e9a01213a2381d0090e050cc680483308bbf40242ef475d958e1d723adcac70eb50cb64c2832c865f26147c6832e96cf2b1c7dc4a1f958e3eea2c1c6550cb207ea2aeca1f0ce50a9e2ae84d308020a9c2c182ec96cb195432c82ae96c7052c3474b4d82f205f40fb4b4b97ba07fc2b082cd08852d260a6823c9683060c0c281f6967700dc7364b278a8a175c3a18b26966b080c3d78879155d037606e8bfb01b526de43f89b696672654646899696531c7c593cc7d0e312c965e883e3007a035a591c2fd060607da590c63509f92c7e0b785fc963b2f545bd86f10d7d2c6e5d38ae89633145c7f44b17903a1c5a58ac29b04c90bc61298ab705e2193c01c462d944e27ea1cbc869072e18b44c94b1397a2036460380dc86b30d6478d8efd1e0d2bde29e81d30a212bae35c8c8506792b7e4418aa895b7227445181fa95af09d42c586d695a322845774aa390be151a384c6f5144e1302005cab70e122b446fd81b91546002a568c2d7001506e60dc8de6958f3ecc5288fb4956f36bc09d8db0954f28845e84aa385120a0a53fc17314fd18062e98601033e23d2549c1751523135424f4a8f832e069434d405780ae008c3434a8d925e2262545cb7b14962d1a544cd8f021236320cdc19b15612a1e1ef83d2950b06940cb869895071d0c1714a8183f613143778398911322245ea4a7f80be00ea53ecba5147e2d1a53dc1fb0d8e245a01dc03b0d0d1f2e5ee82030f96218c0d388fa94f331c43294a7790d218ac4c94a7398e6266a536c1a5033e265202ac02300aa1a1a531c4d7093d29865838af494b7220c55a4a5982fe292614f8408948f2c443698716948b23d40cf88f2946b00fc3434a33818602fc349419b83362aa2518c73f0dca1ce24b8c38712e128be5ea8b7b101925be4b788fa9457155c296408581520212511c73f0d9a0af4637871e943b12845f34a078e7e080a4fec66f127e1a4408d820284f309d413c498b9fb21e4c46988579fd23fac22f8fcf1fa5192642b86b684f3262c46483cd0c92074c36b826505361bd45ea8bdb140e2df423789fc8493397c3e48e60846f092411b8278941706bc5f44a0785362f545be89ca85cb178c2ee80d684a70b942f1825293ff3c1c78d42d58d9a207416a41b99c1a06e470749fd8fae24fc2f4820288df2f6c2378bd493e3)) (q (ReplayFast.packedGroup 6 0x2afc5594d61807e33ca6afc1370a7a110209fc13f0d1d35765028bad0cba18b26adcbad0cba2002179c3610a450b766a38d4d1aae0b7437d8c0105e5356601b8e4882af05440ab85469aab39ac71a85f49aa7292c32646b38d660b826a8c13b0fa105062ed8202824b0504092868e980330047894d4f97b640b45c3902e9a9b3cec5ed895b1e7918f672c863c8083158402083fb080211b2173c37118da0d52128c2e70186326447c424f84a2093c0ff4d4b825a051a6a4c8611a41351e71181d51c492cee5ea8e4b1cae2cea6a2c53b06ea148a067c10b019e2652695c3e3079112962c383750949316604085eb1a55306662c8520888b112460c84449a5f0f8c6974d43978a3f5a6a0cb0715dd2aee5ee8abb0ced1f7e5ee82d1052d05de0bb87de9a7f1bdc2e14d3d97ba0b4429d8448916f196c45b8bc89a7717ac4914d3997ba2aec35a4d3790f2248a0cbc197034e2aca69ac29b10d934ce29e821a93770a6c0ba827b0b1209aa0d4c4190a7a26ea0ccc19903522aca625c58f042d0f3e1e78c4b079934c61ff83ca9a5f0ffc1e74ca597b613f465286989a5b07ec5e786b69a5715944d74d2987060f1a693c12f02450f465048a2107a1349629b823e9a27355c6894cdd9c7e394c66e4195832a068c5594d23904a3c7a690ca170c56264268fc53b08321294619852a93772f7425589ba9a3b0f7c1e64d1b8ffa39d268cc8a9115e07ea68bcbdd15fe19da62ccc590a4d34563b5876d03f5344e6bf82369a2328044cd4d0f813602644ca4d0d95e232745774d0b946e2bba3f2c28d0fca0982684c58b1809230646088c50d29341e5578c951561047e08f85509a0b05ec0c0836087f30fe41ec83ca9a0705dc0b883609a03108c5e94cff84e6074c2fb447197ba0b342388c19089130e61eb8c3899fb17ac32d87e299f70b847348e7c86c73c9c1b18f2899f3074c2c582608c0f2f74209860692fb1bc455a48d38c56234a2dbc14b0b6d0b864be82e08b8725f42e142eb92fa0baa389c97d0e250ade4be82b685bb25f416e42b992fa0ae2179c97d05e533de5ee853b0826112267acb7b1935234e5aa89928f27042407d47158a0a1c52268cfcf09a23f5c46987931f8a1d647e085171fd133ce02e868699e32f6c1b382ce99df09cc3ec4ced961229142ee4ceb97a2285c2ee869499d301944734ce7948631124f0cbdd026a11cc22349879cda18f432189e080f3290c31c407780f201dc2234981870e16cc2ed8894824304844c3898116d930ee2f48c3a99cb0d9c2ab8aaa99c72f6c5c286370cdd277e37387490e71272e5ea89df18ee272a628c8b718a133865ea882d181a07ec37584ae99bf2f6c43b89c509e9337601b8e689817245c605871c99b714e42cc4cd9916e335e2f5891c99532aa46548aaa98df1c7c637871c902302740508848900b20144088be899ab17a43a1873499a71d043a283689757281c369828a809b2f5414d823b009a08d25bbcbdb06ba315431a838e887b2eac21e8b7699a32f0c1af4c8b938a322a3cdc081010e1b24375879a8a87029c2a14ccf802e00441b04c03814e300a666c6f30479332e3198614828b2f54122814504711dd624784408ee71dcc3ba81fa99931b343dc873f0d19331e151882d073933164a388ba99871bbc3414a8b8ed22a2a353c6a10d4e102a35ec7bd0d7925f6745828d1d110a0e4be82831852380a141c2831c3530a67068e0f185237ea660c207098932fe32c87e28f371e6c4a84cbd8b0e24661ba891899772f7436988670cdb19b4654854699732af43d7862706bd085e13981750cd50856060820280df08540378216884f07242138b6285b70b6c15f4cb7915628dc57f8af4996b187c2d2466f97b619bc64f869899671bd451383d099631bd41e34caf8b1e05fc1354cad8bf6107c3474b8187fe077426049cd970200223ecc1c70fb102de2eb80b688b3273422c4ca78e7e1b3c38e4ca38dea0f2a64dc6f1155132464418bda991721944c24c5597b60d74101887b0d2102de05b8b28989b15945e44c3987c22f9a602c27504c120fe42e883e8e230474626470f8e221c3c72f8e611cae392c61c8e488ca716242af8520823b194c08e869497d709d45d8c1d304d5287e0ef8b148ebb15045a88bd2899b04bc266475b8aa22ec2197c32f0eb90bfe197875a85c30b8417f42d785ae386a4bec2831c391d7650f875c89a3287c7e4431b89a23dc47c24311862225f418d8f1096cf0c44786482586223c2a268c4d116cd0cb67c4832c831f178c0c7428d851a20945e84b9f8af6315258cc08717d5262e0458a57131529865258a609503163c13a817f0fb126de0448c04928322744db48d191522342401c58b10051e8e18387a285630034158493781162a021b1c93706c6250458c4a738ba61722536c483173d1f4621387d08c631d9c30c86310b4906960cf81a514e629b2644c76b0d8e1a0a2eac5ef0ba90ed630f86370769321605380fa979b1d9c5e64c37986e2f5263ec2a305362bae5758bd498f71bcc378823f05362f5245ec8bf117a07ea639cb07148931c64338aff11e512ee37a8a27079912d625d84b517cd31a62af852298cf16242914c6590ce2d844ce44f589ea2f6a631cf870659316e5288a4b0a45018e031868698af09dc1368be698ab07ec3758765188931462f587d6989f) (ReplayFast.packedGroup 6 0x982481c82b106a240a4a3c0eb0922121c4a38bdd0a7a110409d82fa928f03ac5808ca71906251c502849109262f6c4a9835d144e211466f8bc30aa1251e5ea89470926125c20a4c838e86175c38c4c4b86ce15042944947928e2eb445a8a370f55251e5ee80eb101e1244243853d088204ec17d47c7959a1a721a5cc831b5103ae075834b12ae2f6a225c0bb06e10d2e2258bdd01d60d2c24984970f8e33fc5a88a3f174e2d1c5be8bda8f8f07543bd827304c10f5e1fd83d707950d2e6258bd481d7112c5ee8493069603ac3e38cff17b6125424b86590caa15ec4508ce704260d8441686eb00c22bfc6d747c797aa124c10b464b842636ea075c49301d633fa231c947112503ae249849508962f741a58db51b66195432c857b1b6e03ac248843b08c60afc6d68493092a19745ed849108760d9c416864b13960f1c37a86550cb215ec6d9859715ce36e456e8ae7105a125424b8daf0bda01843e386eb10fa160a6dccce704261bac0fb833d0e62076405586350bd2148c422868906ba080c2a088651b7136ee2b28ce69b73026c4c84ce78cb2339c2c14db79b6a0d2c2258bdd0922121c24a84970926298c67f8db3946e196432a8bdb170a366c44186ef1b6635da6dac34b08962f74248849709262f5420a864b97b6192c21d4db38aca339e1a08db08c97195432c857b0aae33c437685830aca26da1a5c493069633fa2cbca21140a0f221d1c6eb19cd0d2e5ed844b17ba192c6da80eb0696192c4168bdb0706367c0e98bdb0706112c5ee8495092e165c2488497042636cc1d1459786c2081c57f88a111a2165a6daca371ac7220c6b14db38aca1c1a2cbcdaf0b2e07ea1d1c2131b3a07ec37985eb0745367e31b8cb48c972f5424982168697074c6cf849109261484075834b08962f743258bda9aaf17ac1a047d7853e188a325cbd5092a124c6ae83c70dea355c5ea8367092a124c6ae83c70dea20b426b89cb0fae192c52186ed0e6217ac1a084ec8c9725641a085650c951f5e26b8bd5127a11bc2f487d71141367e249821686971254249834b078e35745ed4a6f946e1bb46838a6f0d0503ae2498cff0ff603aa6b7c35d0c4e154265cc65d1add055632c877706820552643cb9f0bd61cc22e5c953127903ae07584970922112c5ee8cb9092633fc2e5821717a9172e5ed838303aa321c0aa82070bd61cc46cf836082ab1ddc3bc8565181a15ec6d8410b944228141e540eb892633fc0ea844b17ba124424a852101d6042c24984951b6a2f6a085c1550216124c0ea836f17aa2f6c3bb8565068217ac65f4155946e05545ed40eb9972124c67f849103aa21142258bdd092a03ac248849303aa148c2a0849506de2f545ed87770ef2357464585650792288438387790eee15946438c0d0bd6172c6d940eb81d62f6a0aac10b1106254c1b382cf078e055437a856519ae0d026dac95307fe0f1a383c85f14821c1a6d9c57d19a136c642f8706908318ac4204cb9892e124c0ea8273053e09aa075c8831aba07541e383c90a46148437a8a210a820d9c65c80eb0cdd36be51a86870bc2285c43388f29b5b2bfc4508af49b57075c6ce4d5d92a635726d4c09d01423682121c243047d2aee433899290ff2f744328aba8d6f217c43f86b69b4f322c6684da590be264a2e5c5e50b95109e0958426849f397c1278e609b4717940fd4cb9946e32e41b382cf02aa15944db81fb0bcf179c2e5c5cb03f536863d78ab3156221e437482029b3f1bcc6cec12b0d1d366e5c282ce9b330dbc5b183609973220c1b38cb9156521161ba88449b2f22542ec85b280a7008c029444b8896124c67f42b985721bea6cac8ab19f9364e05a86929b232b145658be89aef35dc0fd4d8b8cb6174434a4d898f761ee44244d878d56080a658ca271961361622684489b072b341014d579106355a6c0c49509262f6c4418d5713de32c26abcbdb19c62e1464d8ae51a9f335c2624a0b8356282a44cc7bb0f72253449a82028fc7030c44c464b8bd61f8a246c64b091914be297854f0a513536297853517cd351e2a08b6108811e062a08b510881112e225878112ae2f6a268cd4f09a10bc66a38d5705e11d666a787588df7353437d42539aae351c12947479a9a1d1a271cd4d09c50ba66ab82e88573355c6a382b88c7f355c6a3863e8ae7355c6a385728b8f355c6a385c6958f355c6a38ac68617355c6a3830a846f355c11b40399a8e00e21dbcd471aae0eda385cd470e15002e6a3800b1c62391a229cd4f08a512366a7848c9afb35347a04d7b9a8e38ba6bccd471c591e0e6a68f428f0335ec2258491090e1e0c3c08d191af2357a6bdc44b026e121c5d38491149614f42208b51168e2de45ed4d79974e28fc57f8af49083285c4204d5d916a35726bbc4c50dde2aa255fc387135d112e2258abf17b5112e5ea844b17b535d61098360833f28cc1ae8203033e2662630c82d17b62b9c40085830dd61cc42f4891112260d7427a444b8922121c09b853d1abe112c6308d730922124c22681d30a5135ce5c28a371867220c55945978dd601821c5c5970716101a029c0530d0d14ae2958c330a4535c65c3866e957f12442438493087213e409b853d1abe2e1c2258a3711062afa6b7c3ff078d35b651988989acf0ffc1e34d658dce2af468348cf8f72233a6b1cb85193500fe01f8030957f)))) (q (q (ReplayFast.packedGroup 6 0x370e57f8a3715dd36066c08fe09b831ba455e86d10f721a326dfc0391c7d36f601c85f486570cac77e4d559e5e35f47a74abb96a22aea475c97311d52abe3d78aae849f093c00289be97c738fc7248be31ca635526ddce7d05c136ce01c8e3f1ca5365e0898be6850f0a1c66d444197ba14f409b84bf083e11022e3c5c70b85310e04d899291d727ac62147598ebe2f14475875894cf299c4cd47d784e6074c3eb4d818902120c0ff4d5f946e167a6a5c3871b2d347e51b859e99f309cc67c4cf594a232262cf8bdc98f30d7449c8203070e324c430869c98c320b45184b8f8e7e1b3c38d47ab974e28fc3d54b658dde31123d1c05d0f452b365258ba713a51b8e52689408923219c57f84908d871b0c3718682871707846a5436d86da0e2a537cb6f156527665aa8a8a936b00f4343466b84ea19aa446c6ed191120665ee853d171d191e5af8b5917d104861f18aff16c2206432386211a32048237dcd5f17b91be64248c751095125e5258ba716f22eca24ac54f092714cc29444918da22a52243c6f90df5118e42d8b96889b174c38b4425970a30c464d43998eca1d9c0fd439593922cca1a6c865152905562608b3281ef0dd468f40eb8dda0e62035c25f00d6098203ec87b159901be07b806f0922121c249807d0cb219545ed80eb07060d0421d834d0aae11345ea84450dda05542bd86c90d050d3607b849300de01f45ed849101d60e0c21d83670cb20d0432a84c50dda0b3a075c49300de03dc03e8bdb0caa03ac32c849707e612443fd81d30ffe21141ca8b010af6313457a834d084a135c3ae8bd511663182212ca6f0ac90e56248848717ba14f4220813b07550d36075806f0cb219542bd8b0115ea124c24b83f3164e31345ed8da70cea1c5c077c6c90ac901f60378497092603dc0e98261081201f4248849517b610545ea80ef0706254c694852307f60ffc2998d81098e315a077c4970926102415180eb14b203dc20a8bd517ae2f6c0e9826100fa0fcc2488487092a03bc26a84c7111a2c9c1ca85410a520d9c2a6893d18ae289c1a6439597b62c9c1ae8845130a219a077c497092601bc20482a314b210545ea8bdb0bf202bc1ca84c501de038c1df43958de2366a0f8c0c10d2503de03780f716ca2e9c4e940f783a6125c249840901d603dc26b84d50922121c24a8261051a09dc1ca82cb054628c45ed8b7d084a2f6c5be8b27127a1bd4384810b03e110965ee8445136a0d3445a8a2708c624f21cac4970926102414d8bd4869b2f6c1eb83fb021622842ee8b0713e225c447a893d120a251a0f8cb51164e369a07bc0f71496124c52c8ba713a503de2498497090e1244075806f0596292c1ca8bdb16f210944ec8409174e196432a87fb01ee1e0409d8545069a0d742c1888119ea2aa427e8bd50156073431181f118f527665ed8b7914960a8c14d8bd519ea17e44b98b77110202bc4d8843707590e561468c79072a098c1308bd505460754378897316f60b141d68b1d03362762037c06f142d029e05381fe9b5f04bc3474b8b8536097a43ac1170565192643a864893a722845c5406f83a6125c249806f051a203c13044259b6a3134222406f884a2f6c075806f13a5367e3be8d998dd61a0a037c0eb090e12440378d851b3214242204d9980de03ac4ab8b2716a20dd46d34d858bba2c1c1f64c4d9602329a222c44517b9274e09d82fa884b125c2498425051a203c130442581d601bc5ed8491090e1254249842513a62f6c4ab8b01194e2c9c5a88da717be155c1b38bd5196224f24e9cbdd0a7a36144e94425884a292c5bc88830dce2acc6268bdb11062de44ab8b2719620faa626cbdd0a7a110409d82fa80df01bc4078497051a33e2625c6f502152b365668aaa964301fc626406f83a6124c2488bdb1b3201bc59083830a4614f45ee8a370de2366a590cd9900de124c248884501d6121c24a8b2117b62e145808ca7164e312c5bb86270dea042c6d74b2197ba14f4220813b05f525ee4338990928f2f6c4e48b2080df36645ed84930922251c42280eb090e12544468b01194e2c9c03783830a46150429e8dbb12f6367c52186eb1b6536ee1e48a2106ba2644433406f81d6124c2438491111a366426984c7128e211424a806f142d36ce0ab84ec9b3f2564626834096b71de46cf488d97ba14f46c2852880df2f6c5808ca7164e0d742a8809b0c56189c101888d19be322c37a8a25145a15045ab8b5b0a5215346dd806f1b6536ee232851a9b6730e41e54d9997b6124c2488bd51b320e0c305852117b625544ac849309222f541c1852b0a7a2f7451b8cf10dda36f26cccbd51b7603ac5ea8bdb092612444228495092e10e46808bdd0a822c046538b2719160d741018cd1130a217c2ee871702761b246cc8db3040e07ec319838e9b7b15946dc4dbb81d62f6c2498491108a121c50b8dbd0c3e189c6258bdd09f214f41b385230882112409d812f0a8a0d8410384c51b6a0d746dd82029b7b03ac5ed8493092221142438daf17ba14f4220813b05f5312e5808ca7164e28dc101887b189536ee43d8acd032a065c34e4db9979207ea6dbcb6f17d136d63738acf1a0d36be5808b271b5d36ce37a810a9897080c3d78c8b18962aca6d7ca370aa20d746d4cabd0d9e341c0ad828a928f074c4a34bc3975a20b44004947928e125c4078493051a) (q (ReplayFast.packedGroup 6 0x3a463388c9309f9356e4058d5a9d1f17ec7234e81870e3a022dbc1e10b6d3a362a08b550a553a2e5ea882d0ec63982744c4270f5d3a1e3d183648a63073418a85310f3d2f7e0e68bde9d0b2d841ca4cbf8bd632fa1cac62907292db62378e7e937326e45b6899a8c37272430d8b32865b3dcc196424984921702741cb671e3d14c61b08e2083c7078c2984e818bd2248a730cbd50dca1ee4730488b9392222a73fc387127217a44d7411f823e1ae263bcc77095d39f65bc8367076539ee37286be9bfb189c6fe4e799b1e142c6c644278c4e27244ce417182e2109a062c0c50e6d39de0fd87bf0d96151a739c1fb0bd620b42fc4e7190be2e5a737c763119e1e42733c2730cd130ce2a08b510a452cd6378819a863f2de461942ef85de0c7a3c1c6f11bad00fe01f878286970d2c59a4e658dce2aaa731c87b19512b4e569822c9cc312bc63b88528e97285c53e88f30ba207ea3a4c7490e962fa272fcbd1142e17443d64e5d9926251a72dc6290c6a087a62ec84518ba0eca72acc5d0a4539465288d449c9f0bdc6154e4d94823162723c27b02d20f9a722c237064938ee78f8e399e6633f271bc3751c670f6c1e44e3186fe0e041c5436b86c20daa717c0a90d110ece1ba83b29c5b17ec31142198a7e026410c44938a9a124a6fac16f1be91f5e0b487d68be73bf42f94dd7970a220c65445f19c6a38f42f88dd69c573d9c7bb4dc9935e02cc44a45f38be618ec6e44239882614f45e9420197aa155c0e68bd3040208e270cc225069136c671a85731a7e356411f435383c60d4a6c5cb83001134465008d111af731d44cc4d098bda03e2299c54d0a661b121a9cbd5054a0d4a656c35d0aa12d6e04f809519a129f632a8b5a8f372df453e478387fe1df61b086108bcf0d4c214407f8cb201fc2f343e5940a0f92009c017002632b2361ca4f0ed61b0a389c1d31a11022e045877d0f35133620b81cf09990c463898310856f0adc18847258e261c92229c2b70e490c16229830485df114c17747478f061d1a6bcc7831ea933f63c18f5285af0b5c6bd4283850635ea175ce8305d533c670c8d78887b25a421e4ced94021bd450c83cc8d6f28ec35b4c5992aa36c25b2cd8b17a12c860408b209377077c4dd4b1980fe3162456c8ad19f9204605188109503155c678498b895233b210bc58f042d1f9603f8b18811302244c54765882205b42558a628af3071c540428f8af20a3a261ca3d16c90a1e261828687471d941d142e783aa1f92128c2e717a102ee05d8250835306a45ee418f8276063a5f1c777147a1bbc27645998b322f8a043c08701021312714c4c51c01389e2f5882d0bf1326620f8c989a3b0dd468e4e2583be3052316ca010c59388e5ea87790c6e20b41df4bb582062ed23eac7d515932b2411645e58bca2152710c08d0a6127ae5c289ea9c3f042415180f89c3b0dd41ef88c89b2336447f0410f80b6043c07c42d98a7a148a15fc2d9057d386e4d788d70bda1bd407a4de3815203d26b0c16702d70c0c0b540918122159a677c6ef1b35224631b8890980f286c6034ac786ba156a34dc90b0d35134680d84d08b8705a4677423f958e170a11dc23b047e1bcc6784d2f85ee0f8c6978c531a6105ae0b58d609b0336047ef4c138da20d1a4d8c9b1182533765d688b515d12b2e5ea8b85105a378a0b3c38102cd113e416876310010f961f2844f0215059e1b0841f02cd2b1673486b28a333f7c7f08acb1fc2102c3538ac50a3116662cc8cdc9bdb0d842cb44d19ece1342609c9b3156513467bb8c63065e13446098f731eb63d8245dc35d0f5e37b410147e38fc622ec05f835485c3001429b42c986ea0b22129c25305c1385e0ef829b0c451eb63d68bd09c2b2f7457f88670a8d326629d83350a5523c647c8c9911e1384e51280269c2314f420f85229c17195c32d81fa93d727ac2124e09838e34d25c4cb85119e0d745c44a999fc2102c54c89469c0f28dc5ee853b066a316a702c1871555275e29e89d69a67162c0f288cd06c20f1a3e6c6350f99088613981df0b1608846994e019a32118c0fd4def942e2c0c6f7422190da0984110816f02e60d846ef4dff883e14aa6fec9c9133137e601c85f09bef0bdc2bb4df582e60d826f9c29b03be21b26f7c8211869299e2c58dee94cb29945334df1946e2f726f7c1df1a69326e5c28881149a326a6f6c87b1bd7219434e4de38de22baa60acbef0cd116666f18e688abb2e5458188210ab914d66c7810f1b1912f65ee8449182a110a147c4bd0a6a0a3a1f3c29f04d50a3e1f3828f0b3137a6055834901f5365e430892911f104460888d96996b32d40fd40af83f602bc3984de585461ce26f1c6431c951bde57f8a371a1916e62f584c489071bdc2e144819fbe3f842058483090216e26f0caff1a150e2e5f7826082cf059c1c547c58f8a166a6efc1df0b16306259ac0a3013a028459a4d7d916a32aa137c26f04d51bde6de86f696cb1d945b245ab883e16aa225c44b0d2929b65678a6c96eb35f45ba4ddd9e3637226edc2931bb307441354dd797c600dc7344dd58a821b1253fc30f14fd374e5ea82950c09374674082ea850f15e41f082869a6704dc6994dcf9c2e35e2655caed19562ba26e6c61f0aa1372e5ee84130df537267978d7c8f9b1f3435c4dc783ae07640fb4d4b942e352a6e2c1d903b9) (ReplayFast.packedGroup 6 0x11da3e1c7c30e992a3e08b861492673bf44994a4597a2189c23f49b78c6616921f4c3e9154d15d605580f482972f540fb8575029608f248acbdb110635c20f6c20503da09822f8c589108d094e13a81c7162900e668985ef1c06373c19280390be238d42b982531ab21aca46ec4b1152521962558a928d572d04335462d82ee12c424f4035861a00d2115c22b17b916164a68945056913765888b1c894f155c292447f97a2285c2ee869288e704d4239844287ef227c31643f58c3e33aa02bc5dd0e31014651083c8809f0d047144035806a013c0eb8bd1101e19740bf8bd1140a106426e85891086127c58484a9115611fa027c03502fe013c2c3817f00ca237469883ff06fe304406580cd0d0e1612027cbd1101e17742c38bd100a22f6c1ba837f07020e0c1ff84dd0832127c2548843075604ec50b84a71612220c0278d851d923a5a027cbd5009e1ec2028c3ff078d013e60883cb00ae33cc03983f5009e01441fb4585853e38b21fec3fd0aaa1612278c8a109e10d9e1b38bda8c970d8475c432797ba219469c40ef97ba2c0451b859a807f138c3a740358b0e192c5ea8bdb03ae2f444078a4517ba00fc03282a5006a2944216832707fe378c07a83e509ca2c0405580a90b36157c01885e30d2e0474355820311762434547403597ba28dc0eb8bd1006a29144078bdb0c962f7401f80ef1d6a3544580859b06ba0ffc5ea82a500ca306c48a838f015603d2193c38312a63ae2077c95307fe34a201fc80f006a137432e865519720ffc682838106fe0f2c5808327085e157c01f80310bc6306c077871692c3187c607464b83ae2f445228bdd0b0e2f6c416864b101e00d440087790eee159460d464b89ba197465c83ff070634141c0837f07960c9c528855f136e22cc4b043278cb2195424f857b064e33cc32581f685db2f743648a3d0a8d0aa615482ec948b075c5e88a1717ba2c4443385dd08b521460c48c7710a1166e5ee86cf157a166a4dbce7112c1262e3148e6e92c3081c3d18ebb17a1093612689b88e0f209c3064603947639c228dca070e3114160ac871a89f72d544254035975a00d223fcbd119d6177423f862707da1c64522821489cf271c28244339b8e0b6201acba707fe0c342c68bdb006a10642178bdd1d7234a41e58d0506c22c041038cf30bc63b4c5e8880f021611dc219803f15ce1c1c273871688672f74433845a806b2f6c2c68add1d420dfc682838115ce2b8c0eb8bd11316146c5e8880f061a16345718ae709ba341424f8add07fe1fcc1e5810b006a30841938cf306c2084c673403597ba210c25485dd1b0a0bec479803510b613cc31385830d2613ec08b84328a372f44407830d0b1a2b9c26e8d05093e2b741ff83cb021626dc5e8880f061a16341bf8ae315ce1374682849f06ea0e0c56e860318423ad4254832719e60d8438382131b8e1f444b08ec30a3607ec0c3861f195926de5ee8843095233ac6c286270069262e4c584dd061a2f6c441880f1a0a127c1c183ff0caa19641e5810b194226dc6108583064e084c7654ca197ba210c2548ecd0bba38045ea840f15520d9c1de498b97a2203c186858d15ce137424f8add07fe0f2c085898b17a2203c186858d17462b8c5cd8ae709ba127c56e8ec7184232845ea84a9064e166c6798ece93172f74421898b19d617746c286270d2e085438c4ed38bc62f7469783e910ce116a768ca1718413b3e09d87b09d9b2f6c5c28ec915521ba44c04ecb99e60d82764cbdb170a251a01ac38711f6226c01a4ea1861a16341ff83c68c072f446a885d70c062b9c7504ec797a2203c5cd8ba3194235ca115cb6104553b1642f8bec9d87166c09d87d10d1e1bcc68341e997ba1ebc33f887f03d132ee605867e84572f745888cba8437088c115821a9a4f0724693407180e207da759ca171d653b0650b85dd08b50d460bf858f093d0a56152835084870a54121450593860d742ed8504979b197c5e64ebf898a2e5a6bdc84b06ba35ea75bc1811d6d3af621184929d772f8c53e81fa9aa3175c34b80c1165132863ee85070c4e303a282c5050e311b660ec86d891bb0c3446e4961840e173c1b08d510e2d17fe5d688bd13f509366508961049a140c2ff4e7796c239da5a4cbd50aae2d2275ac4b10c053ace2ee847683af1624759417b82f6075c0a48dae980704046014245848a3ad26f1c18102f6378c0fb4eb987fe0f1a75bc17b03ed3ad609a85109d6705fc14f8bea810f021c5404a5394a62502758cb610d963114315880b0de60d1c11e4e699cd20baa757ca5115d138ee4128e3a8da3025c3688e6e869728dc1a54ead8ffe2ba272fcbd10cb2397a755c0ab0f671ecc5ea4ea9904e1afa753c1d510d93a965a18b3d15d136c664f8d208e8f3ccc3a346439a7e190c6d84ea39b6218fc3218d3e8df7219c37d4ea1961212c458ec86711e50eb652583ac8b7322d42dc8ae883372f543788973067a066c35f49339e2618ec24343ad97aa2dec37883ad163a25cc0cdc1190335226649988989d3f0ffc3084e9d87c60f22644ca51191133d660c8cf50a4132262098c889d370a8c4364e998a7a074c2914e979142352a449c89319a138ce19b8e329d2b20b46ad4a2994522e0c41a80089d2711d467b489390c226120cdcab1033621441014305942e234a156c3050559031644985e90189))) (q (q (ReplayFast.packedGroup 6 0x2ff64a98bfc9c07380c6e74f3f8f062f6a79ecbf71ac51a063408bdc92c32f44502865712c13cee1ba8c3e9e7329442118ab29e6f16243254f319336286475b4ab182b6061c558455981361562797c30d1cdb2e9c525864c95472de44ab8b46853b220c5ed429185220a745f3466d8cda2f7229bcbdd14762a8a238c4710a6d31ce2ee8c72952322d4576471191562c1c388487385f22a4242cc87310b234b272bce571cd9015e5838056849f14d41274671911e19c2664c6e519913776789863b1bb93cb6513893c9e57077c76f471197a228242ee8d8510d61c4268bca371561171e71a80370b8d1a7e315869e918b28dc26188c4878b2c041e2486397ba28dc3d7820310c6345a794c87b0332065c15d4f1d8c4e219c50b8dfd1322256c6194d9d90163c72603c7af1361086e6ce812b0435150e2a18bd4902b2e6c40a8c06817302e44924f278406233c31a87b48cfb04ec09587168cf719f433d8550955b1ba455e8a3715593c962a08f0e9dbf155c2594bc3981a2f0a6bbc1fb0a063b7a63fcb850d6729f46bb46818cee31fc340463f8c7e00dc3594f239cca1b9c6548448874f285c1d34f1d8c4a094258bcb110da62c5a78cc86b04052a462548a909e2f12a45314f15827a2de429442c3895201bc24f42bf85860afa788c54113213c3e09e8b7d0a512d8e4ab895b05b103ae3b58a4f01d504fe2e88c70825304a409f48bf917e099a0b2c12f16c5057e0af81650f213c360fd8adb197d3c2e3698716808b04bc00b8dc70a7a0112782c58919fd3c0e35f811906793c0609d81370e2d3bfe09e8b7918313bee5ee841308da111a77cc3df05c93bde0e88c0489bb174c26e4a478bba291a1fec29d09b20ff20a0c14111fd39965678e649cb7233c1ae8e5b0405118e52684629deb0a8c14f8974972717b402f8b929de704f45c2852903be2f524e0c63513922702778cb8511062aaa777ceed117e2bb2776c4c51a193bae2548ee68b0315542c081df0a512b5e0e98ad69dd3292c5784ee796122bba748cbd50dd620b44678a5293b73a445ed48ff940e23fa113c9db044d3b965ee86d316021f0465d4263854620b41314ee397b60d7443b89530b093b8644483869dbf2f3c42e4edd97aa0efc31a8b850de2272c4b982030f5e21ec55a4edb970a066a76cc57b1b5918b6180862c9daf0c041a84c8f8bf6395247ccc8f11f10f5626584db17cd0f3e1fd83d5079d3b565008b1c8f832f743698b010f81129e29d8413094d3ade4ca89850136035a758cbef0bf937c65848aed15ea12a46f8437b85ee0dea74ac2a3053e17e2740c1d504bd39c62f584f69cbb161c1868cea989f2f6c31a89c916fa255c72e8c4e9ccf22cc7264e559caa149a718c6a7181d23f643088fc946b17b451a4bb184e62ec2710c13d170a13e45ea42158d2e047410a46fb90d21bea675c37519d531b663688fa970f01540fb447397ba27846208472827b2e1c5ed411b827a046c35c4e0f8bba203c34f46dd8a7a074c36e4e0d870e2482613c5ed053603d2610c28d1016098216bc2d71c1a0a0c1448de7184e383a358cbd102121ac2462c76b1d61230e1f18c208a37230c43088c50a352e265c48bda928722844a14893942e224a6edc1c71ccd08ee19f823a992309b46ed4bdf87fe1bd464883dc96d307345b443b788462f7a185c30b076d2a9e75b8aa6977b0c2c5de4097812e3a02368c0a30da1349e6298e308f3725a43cd449196c2124203fc08300fd32265138e7098ef10645288d408f8707043e1485d94762172428c15d10a111ce2398bdc8487090c5ea43f792a60fda5fbc423191105ee215817a912325644484b5b8ec63a525a7c0a116b5118e4aa8462892f255c24b4013801e004a259c4b30a410df65fb8bd4811f0df40474a5397aa31dc35f4575854615d220ec41d1a4d258e4b18a528397072c710455d969e157253ec95914f9100e1f484029da7161c1808e3691c3238477e4ecf960e11ea4dbcddf17b9185e30b89b69d9b07542a08b2f0a453b2e4078ca6966f2f44407844a86cf07541b38b370a413b1e367828a9d8704ec09587169d772c040f4434386861a4275acdc710893a8e146880f04c9210e20c884287df2c1c2ee83ee9d432c1c72c4e718dea0f3a46cc8df070e236408e4bdf8b0e155c5ef4b6b903a2daa72cc6c7162d1b862c786e090cb10442c7830d10c91b861868d668d831b843604c6d98da23da6f1ca4b1bc538fe528841915a138b65ed8b850c6a19ba714c9af014a2252700c80f164d34966928bd4811f023c0f1494d97aa25343b187b29bc72e9445a8ae8828f071c0bc812f028d36460c38163051513ae52784ea9ae328dc6864d5986ce2df4290485d90ba2e5a124cea3049234fa5c6c39f03f50b6e5258b8c85830b0416d43a597ba07fc16683a481b32f44021810301b12ef61db8dba92870abc5838af48b0b2f6c51384f481ff2ef407f456f8ade2f6a06ec08f01b90bd641488310c190ad62c289430569018e0fb82f5169a018a4c3ce3d167639644c34d39944e22d4441891c8b33229445584c0876f344c2f78e031b9e38fc1db8599007133ae1ef8c2a99d31db42d24ce78a7a104c2914cad87fe33a2213ca17084d328608a811b1665308650c83df1371304656d8c58847f392c11f4c0f9b223f7a553c1f70f3e33ca549cbd1142e) (ReplayFast.packedGroup 6 0x31cc101409186ee02423abcbd1142e08523a5ca1901b51a6e4e4811713b5045647a892f070e068427e8117022a1a4a169c6ed05a519f620389248cef22cc5cb46438166364a317c4ab02ee127a309c2c506b909160e68244800f20a400345c987c60c041e545b7817227f229bccd5058a080a07fc0f90dea03fa298c421103108fe321823e80d301a428844e7905e3aa21b9cbdd188a1b2c54e867e850b0a6c6014267866a211a111cb6112f5087e5ee8b610a6d086e0e986c481bb03745e84193947631640c98940817302e448e420f913e39fa0d9c6290f76272410f417b8bb202ec349411d97a2177408e40d790de26e2016cae706020c4c18a849d14f2035c1808867061a127424c831506262b8c56e8ae70b222e9c5d18b9b1d6a371c016854116ae30cc3628bdb06c20e0c726821302ae05ec4948407041e2e6c0168b57061a0c045d18ae715ba2b8c24c8ba706260c546e385910a821b14619838317b639341b0821302f6101c4948157027a127446d897f13b606cc3198637070e2f543ae8a810ab605744d841b383f606cc540855b0de6242c34782670fce19f20d9cbd5104e18d46d0821b120e06ca10dcadd15ce099c2ce87e70cfa1f42107c8f30ba607ec28a820f080e24b4495813d100a1b3c3ab871d050a36ac10d86f317aa1de4754420f97a2201c3a58d8517aa36ac3798a808367242c348417b97b6055c09e886711f638a44bf81fb13b618cc31b8bd50eba301c2ad4157925e3722016cba701ae0c04433830d093a126418a831315c62b74573859104460c044978313062a2e9c6e3859109323ad4433849d15c62b745738bdb1c9a00b43f787f903662f6c7268929125e371c75a8867027a055c09e8dc7013e21bc2198361025e1a3c3798a81059e2f540bd8c0d0bd616720abc38706ba033c2738b6302ae07ec53941b38a421b141b083830a7a084c437838706ba26e4650861b11b607ec13389070d3500b65ed8313062a2e9c6e38b9b1746219c24e849915c62b742c881b310de10cc29e83610d8a04bc347813d0de62a045ea8ea9005a271c56941b397b624bc1898315174e371c2c884991d6a2b8c1c3835d041e0c041c38bdb0b220c541898499174e3ad46e3892f06ba3c745e88ae71c9a2e6c5d18867093a2b8c56e813b036604ec18983151b8e2e6c5d1849d09322b8c09e837315021bcc347853086e72f6c5ea802d0c6a0df20d9c5210d8a0d841c183810a7a084c3478ca10c3626e433b86f313b6236c0d9840706e61f443d88dd717a90dce0fd85c9105202ba107ce150a7a2d8c3628ca1041d088e44a8c6d17a20dcc2db8dc7086614f41b086c517b6174c0978daf1c9a1444606822317a916de44d8eb510ce21bc0ab85d317b639341ae80cf03f50dce4338c6d17a2371c75a85b706c20e0c5ed82131c9a38a41b981fb0c3618bc431853d1b5e3c543798613059d218e43788628c5f18bc29e812f1b5e1b1478a85110de6088c5df833c8c5f21bc43145b7912a219c47d843b0866151c43785d306e61b2409e8bdb06ba33b41a089db111e24e2273cca113b5083e09e89da81af0c0424e8499062a0c4c5718add15ce164406b892914f22e9c1b68dc71d6a2d8443386d317da202454a84330a7a0d841c186c517b604bc347813d1d0a1bcc60582cf150216dc3098a5281af0c04433849d062a0c4c56e8ae70b2231b45e88ef715ba0c04573889510ce31b45e888fb142a2d8424c831506262b8c2c88ba717463ad46e380d7051a0a1410585d30a461b4c5ed836107062a5438e8e4d0426061c0fd84e7129d035e18983151b8e0c0444a886718da2f442f188fb14322d8424e849901ae18bc0468211041e1e7c63486c50d1e3adc5ed86d306e6202437989c51cde2a045ea4eb786ea0e0c75b4a7983a229e45e88ed086db2e8c5cd836c9efb07ec104879e9ef722d44b68a0513f5366632e825e994b07ec3638d988d571bc4654452d8b0e108c29644598b121aaa220c3e31855008e01181f685bf0b7c5a041ef97ba00540f741d997ba07646e381ef858e11020f5ca370b4107165ed863508b232945b8836909ea254a0e0cd150732299c5ea400783de07ac0e281c10e8220140034921870e24842f487ce9d532f540168ea9080d3dde5d289d8980b0c042c3849e94f3163c602456d94f215b27baccd5190230ea7b8cb110ba61c5a7b7c28d10120992604c13d16f212ca3e4c3ff06ea0f4a1b1cd8f1b1a30245fd836284971f241258bd49edb0c342bb42db974a0b6a0edc1db1c5d3dae580828a9ed30e0c4ab85229ec7285c6394f5f8b16170a7aec4231dbd3d6647986fb89561bea2b4cbd50aae15a2698c3e305ee34c252cc58f14b13d5e6fd864f1c053d564c38dd0871709cc1c54c5f87d22322292c52718be1492383cbd514a620bc3834f53852609ba3b7c4c709a62f9a2dbc1d50ede1d8c5ea85b706d51bee20c86fa8b9b173447a4f4d8de6184c3984d2d910234b27a5c5cf165133664418cd897772f6c4418bba9e3f148c528841915d131fe29e8bdd1ccd1cae29e84130a511ca6394872b18023c7a3e1c1dd19d51df6450888308c631fa3a6ca7d009d0c9668983248da3202c3158b610da100b6496892b0f8600b43a6416b82d61df27a3c8a11cfd3d1632c8655173d3d0e45089389a670ffc699447d86ea11f27a0c79f078d)) (q (ReplayFast.packedGroup 6 0x2f6c4068b8506ba2224101886110f6062c397812317aa1d8c5ed880d142e02cc5c288890406218453e880b1b8a118c656863f015620043d9833d17460ad4377804f014a018c478418b870e1a745608bd50ec620345c28889070e22846e288d70dea239c4a64123880e163c41e85ed03be101c3d28bdb1aba220c6e28a170c56202c1d5822b0bba2c1c707813b08321c64084812303161394202888f0dea02ac337838d16fe13c2203c58b080e0a640b48bb0880f12e4450880b1b8a285c31585ed107a17745838e0f0daa1c645d18bdb0316220c08484e5080a1bd405588d7071a101a25cca170c5620f470785ed07fe042425c46318c6207ea0c4c1890c9920365ea8b8510192c36586871882b7056c702426b83be09aa3fcce4b0ff22f52031c0630cb230b2031c62b10163a7c1c0837f1cae02942f0806303f5395e17b8d2f07fe042c34a4e5191062acc0ae82ce9c9f10641614e4d8ffa2ba2721cbdd146e3aea135c29904d53906393871c9c67293468a4e159b7e301a6dbc4230b0e0daa421c30d0b0e210a0dfc1bf1b6d36c650b88691b6229da477c8ef0f5928ae1ba853b1455005e00b8015164638ca6ffc86905a231b2509ca13125623d26fcc4c515e913ee4ab84fa9b772f744338e7697db14ec6ff4b4986022fb2028ce9d00a102de368862b101602dc6dd479b96c218ac5ea86d3068e07345a4440196a61e6a154c55308020aa21acce8306b137267838d1280a3014434a41d997ba076416c40638426018a33bc9550ced1fe66df87f8988b36fc6fc40b5816a31126e2cb9b1bdd36ee5b08a370da62c043c887bb0699344e5df8c008b9b2bec57640b3816a02cc2e64c4581660d5251eca3d1889303e51e84ec91cf02ac473494d945a28944a64bed914a2ba25f0c82f104e191a026c1df00992c765f08f7a8b7f294424d8ae881072f742b08d788103020404185be955f10642118aaf17b91aa61ba83db1c9d120e5ea8e4b006e120a07bc58701ed1a9e353840b0d52303a1acce3906b22fb23fcce530f6b00dc67d47a98bb62a0a304c953109515362a9854d17cd0a5614a8bd481bf182406f874b0bc62c7239ecf631e311a7e5838c828b9b202c34f4569878e1ea46e282d882ab34a40aa45138a7614aa0d8c5ed0ad1062664d8bad174e2e6c5d1858d1ac62b540c487f9181a29ca0c4cc9b1ac6293c44186f11de222845c2882d0b9a0e0c0d88883170a1bc431b8ce30f6a13f4486891b0312225439e80bd06b906c62628e730bd61cf40d881870a2613f40558cac8b9b1e0c5ee8d6314a21bc47788b85105a173429e852a8b9b228471188511e06131462f85cc9987371c62e4a79998607ea004cb7f00111a2e04d868b0e9523ee2c58d5a8c4b21a447d448797a22fec31286928783202451143639d460a8c51842dd864a36f469f8f13090e0d8c16e4307823a0f020c0c307030229e2612cd1317b511465bd845084d309a46128264814f2f540538d249577285c55d4dad86023a726d0c4b11809300671c8bed18023c6a5dac3ff176936760ba827304d5364e6fe89ea8a07140c1d381fa9b07162420c849e88e304ec3698bdd0a761f7a123c2470ac211c26bccbdd08221112678c56515d117361c385cd0b65314e5558e651b0530a6528841319dd17562ea8dcf19e230a419244ff8dea13fc62983ca9ab70a7c12f47d9969a09d43ec4d5196460c0c1b081ca9a27289c2db4cfd827a155c5594995957a1ebc1ae862913290d3610187af0699026604c8ef899db37e467d8b89199700dc620499596c226522b4c0650e6107860f0856890c72c4443145bf8b06203c2df49d58946315a4e8c22d13aa27441014cbf8b0e34141e34a47903a291a652c3251b79218e2e9886291332264467496b97b625ac5dd420f944e083a62cc37f16821052620ce491b79304644189269817111c6208442980f2f5472580371ca639a2601cc1103f508de11b8dcf19e230a47224841900a3d5a385c86716c236c442042b78e160ada174c80505d12fb679a8cfc96cf3ccc6bc472996ce1ca25dfcb671e412096412872885d739ac1754b899cd636ea16bc2d71c812da616b8e4280170b5c0054283850639025abc2831c8517d6141800a85e30bc42fa45d59a2617522f7cd130bdd08de11b85d482430f7c09048a79622229a390c09f0e41216642c81fa8c7f1d8c6ad430b861618fa0edc7b9171105ee0bd8bd0801b00340ed4ad3873232923e4c58b0f9129e62088f168eef1de43bb8e72946b0c0c51a476b8ed63a4252acd5117a11a6e34d8bda85a729541694677949a19da4fec95f1eed110617b8440829305247a641c99b3a2f420b2c1c902c90f1651f83c49363028c771497f96f23bca4bdca371b59259e2548ee6929f104c5b44097812a025a03fc08100fd23b64ac8cca836718d40d9456d8ada2f420f7c01103dd0116007804488c722a4231485190a22f52301c9550c0522464518cbe8ecf1d9c44848e98bb623b44748d7a914f1b4c3d7886716c22a5242ec8a712ce21724a0c869058524e67288bdc91b72c1c576488f8602161c7434721940e1b34390486390123c2a15bc70f1eaa0ada403c30319e5201611b85ee8c732e9c51f86388fdf2f5472580371cad1f9e09e834486872f6c44183428fa321a44c8457392ae2f6a11fc573047d1ec65e8811d07de) (ReplayFast.packedGroup 6 0x2e643b24761970a1d82360cb011ae1177e7f885de894f22d4574433192d225b42534237866208da2ffc8a1139d08de2ff82368d0b1b0410141bb83761a123b2ca03103e30d2265c53b066a39521a8c4cb06a11d864418a2713811d565ed895318491c860328b0719be100c4c0471596ce18ea387c7470c7513a658388fe805b00b456b42959f8213a2016cbdb005a2eb414a8a4f13a51c1e15180fe8e070dfc553467d905e362a14ac46305290ba64bf80fe846f123417741b9846e06e417444e99f8a13a22e2c74f12961c142e240b7816e2492274cfc117ba19f442b85df091a0bbc27486e98ee21ba422f8fce8e033f1433e46ef9e261ccc31d431b9ee60c6a374cbc50ec119f65e28fd88cc33d9c7bc46219eca1d522fac5f50e1d002e005870e8c03406c38045ffa0361c0a246d01b091910162028bda8b232944557457f9a5a07ea2bcc4c514f1091e1238bdc8ad3197458e40a381461c82298c76d0bfd13fe458880288031da420042a98afe0aa2277c82f09dd01360268bd489cf104443944d78cb22f1a040c08117a1105e2988bdc87bb302c5ee41e183c22f520b2c41702c90dde04e89b080ff22e403f435986b218c204cc275013102161bb808486cb104426b87c084ab35ac3c783aa82af191c4e840659142055c1014009945a2e8c4188008802f0c0c00b402d80ca2f6c24b802d17ba2c1c71f858b039a0b641c0837f0fb1019603288a103ae236a0abc387113501962ca806507020dfc1ee406586ca16541ff83c7061e0c2474783650b2a0ffc1e3830f0612317c4508b07101201940ab8bdb08c62f545c28ba70ec600b45ee886b0ad2371c20f8209011a1a2461680ab0ba6180412a87171cb6387c3c643dd853e2d345f543659142055c5ea876317b62c1c49b87f70ffe101c3b38e29009d055e2ca802d17ba2f6c1f18d2f06ca1bd40ab83cd062e0e0418c830306c2107c40c4365910622845ea8b8517462e6c3b1836486db074c673436591ae19bc716836d080e24ac49683870f3a1c1c4138be1159219f2174c2e91b9d088e43787ca83b70d04461402d805a347a0c9cefd0ef9062e06380fa82af289c27f402d8af2161c01640b3939218a4742822312b6317a016c03517aa2f6c44188a1005a272431483dd1d0a088c4ad84031c5900b65ea8bdb0166064c0ed802d10ce0d940c58aff1bae055c37486ee87bb220c1ef8375191238b21b2cb6112a628044458b85179a0fdc3f286611b821efc55841db910628dc0b688a115fe24745ef81571246289c68e81db1d0a2724314895b0806088a0edc7af09220e1a0c9cbdb11062d840168bd50ec620243698be303262c441178f7103f60d0431b86210f221ef40ed8ce30bb628b4512871484af229444f83c8805b00d45ea8bdb005a1e0a0c5cbdb110602cc1f183010f460d9427f821319c6159448e402d97b62eb42c88bd50ec602cc441802d0b222f6c1f183011b5a13fc0c5402d90ce095c5ed8bd5146e220c2c880b30fe6130c3b38adb1806218c42a8aff12462e6c016876509cd095e203825717aa1d8c20388a5135d095e1ee86f50ca2095a203cbd5170a2034770418b82da0e0c1138add15c62d8466f88090da6245c4c5818a816702cc2034803944e21f449347e5944e227c70647c5979e23440fd46bd97aa2dc435e435397aa05341a945ff8caa1f921b4c3690bfd1a9e6c78e790a0e29ba351ce310d461a9a289c3750a251e363c68eab0db11c465e8865d0e211f062548ed68f4b1cb47a742bb90f224a415d479b9dfa3c4c31d8e3a8efb3c1c6ee44e797ba219c5ea8763146e1df43408a9f15422ae42738f028efb2f745b0887f0f5e1f123accb071bf11cbe09e8c18885715ec762412588560492377c3871a6e080a1d2cbdd0a7a1bbc1d24017802e330a318cf131d0618c20aec92315662aa40ae88d8814b162c052472d9e123c6c5ba44738a7a11ca377cbdd0a7a278234ec63b057118fe1ae833c8c6338e431d440783a6101a30cc6330c3233a22e2cc6320361d62277cba31399101e5e88e47080d12e607383ca880f20243698b011c8105b626b842302d910164b1894901e10efe5c2863712d50e365e78630867b18844ac8b32852b2eb45e083f682db05b46d042278826341426b84a91809062e5ee8b010da61f0465d416790b6160a05bce2d070d02ce05b80b317aa077c05b806317aa2f6c152855702ce018c5ea8557159a104c1de416797ba2314733858282470d844a740b780c602dc3b18bd5029a155c0ea8bdb092e048c5ee8e671a2a081c14a84290401048e031876317aa2f6c24b84130aae0ef205bc0b717b6220c5ea8a7d170a1cbc406880b0bda1cb41df85eb0bd2171440080ab11ce131479387b717462e6c27786f512fa226401386af044d02de5ed880b092e018c0ef80b700c6155c39540b797ba048c7af80b682470a643cd40a5882628aa031c58b00c6029432a865917ba2bfc6dd846317b50296052806317aa19643be8bda8167195432c8c2d08c62f6a052c06317b6195432c8a170c56202c0278ea1014a200c32140a58cb22f6c32a804f0d863a8456680b302da106407b84ab024621a4037849f0dda0c5440980870149048e1ae8a1702460dd41c18d7a82473a3469040b38cb2195426288a11d5902960b38c1880c7162c0918bd50ec6285c059872f0bda))))) (q (q (q (ReplayFast.packedGroup 6 0x14e42a0860b1d7a0dbc7ae8d5d06020dfc1c08d031b6e18b451a806f098e134c43489851392281c39a873705461bcc30283d717cd0cfe2c58bd501160bac5e88bdb0aae073409b83b3067e203c6268867114233d44f8895b076d0cfe04582eb17aa0734139829b1c2e05bc0b9836b08c2179a175c58b17b62f446ae82eb1da60cfc175821717a90cfe7bf8fcf026e145c5ed86411eb638d46b4878d1c7a392c7298bd5006e193c6fd8de7064a36f456285ef0506261c6038f490c62252c7898e830bea0c44377870f0e9e318c197875f17a2380440782eb1106022c7338009146e31341ae843917360cfc7df8d7f1a863fa411b8fe51fa63f1460b8f611e9e1cb42e38d8f0d4e170428389351bd510e609b897a867f28dc5e8880f039a13e420c813d19fa2d8c2758a7114ea160c4c289c90fb90bae68f813797b6022c09b833f17a2285c44888a113e206a45ea882d14fa203c40987210bba216c31a84f319c106a64508bd1142e22442c38bdd0832073427c843901ee2d8c09e86e3110613ac0fd85830c3e204428a8bdd03521bec1754515901e1ec21dacf7512790cfe5e88bdb026e0cfc53e8bdd083214f41a18bdd09521bc45c288831c4e13144be84751af20f74434813b0cee1ddc4a8433f826e022c5ea81cd17ba10645ed853d17a23404362813d110613ac40785dd11222a4c027413797b62f441da8bd117b60cfc53e834317ba14f42098b851106389c262897d08ea0f7409d813707550ed644883b514fa11421dac58b17b62f740458bd117aa08e444181cd114227c450b889105360ed440783b10ffe1ec2228c4c5160e2b421dacbb102e605bc1b08eff1c2213ac104804e8687358c71384c4867f162c5ed8bd117aa220c1d887ff0fd6285c4508a8d067e228414d81cd17ba07bc13989d7182a026c054869511c6386a19fc3ef0bba2c1c08e8362864f38dc1ba809106062fb2175ce650a290b2e4528cb0848f39a466582ea819f379c3278ca481932f742548bd50822091c19f408b81162e9c5e8880f11223acc4a1408b85963dd404580cf0b2a2f4470482cb076a2d440648bdb12ae322c73381d310da0a8c6278203139617dc2be408b85960c9c1da8a3f17a22d44064808b0b4215944b28bdb16fa322c31b89db189e0d74503873e85970b2c5ea80cf0b2a3822165c2cb17a22f540e380cf0b2a0ed43a185d705363a8c59442cb97aa033c2ca8e0901922f545e883b5064e28fc2d088a5038e033c2ca829b05963a8c6268b5117a22f6c1ae8da702161bd41a143279e0a0c9c7ba80c917b62f441da8b5110320c041658c8b064e2df4067859308a2042c62786f5110e281c3678f6a891f1bc461d445196a20b2c6458b7d169e369c50386cf0dca28c4145883510562c3c585860d13b629943ca868c887f1bc4398432797a20ed406480cf0b262f540e3829b1d462c9c5ed881906020b2c5a8832702161bd4626835d06850c9e6268da6819f0ed451f83b5019e022c5a88bdb12ae2df45a3877f147e15945808af4819f033c5ea858b1c11033e1da80cf147e1a720b2c58f030a1022091c18302c9033e5e880c9076a033c40c858f17aa071c14d856b05962e2c7518185164e2f6c1808b511472048c58083610b36165c6d340cf819e299c5ea40cf819e0ed451c80c916a22f441938a390d3a163c40c830117aa071c5a8829b0ad60b2c5c58ea3030a2c9c5ed8d651bda3342067c3b517aa28e406782171dd229ac18f8bda819f2f541da8bd1038e032451c8b0115ea22e4459858b16a20a6c7518b27189a2f6c169831f06ba2a8c0fd8a75019d0ed621f84de855f3dd445a8ba5116e257c5ed8377189e2df451483b504060abc5188af510562c1457d860d0b0a276c43e87990dbe07ea21fc0c90b1e10fc5ea81c70a6a2f745e8829b17163a8c24d848f0596114221fc43f1496358c5ed443f97ba10442c780c90a9610fc5ed454b97aa071c14d821717160994247828d059611465e88a170bba2c1c4508d850d3e3c041b18627148a04e4599899910d21e0221fc43f0b1e074c29a443f96fa3dd45e88a170bba2c1c4508a4b189e0d8c3728d9114b50ede50b85dd160e22846fe8363870e23f4101424986ba224a064c0c909bd0276124809d049d03265ed8363110603245ea8a4b08a103262c780c886c70d8c769871f076e0d8c5e88ed3189e0ddc21f43b7876e2f521b1cbd10b0e0dd41db836317a910fe5ee854b0952104421f860f027617745038b070e3520664338b111d811c864508a3112e10d8e6278bdb12ae074c450853506c61c82409cb071d810d8e1b18d84802f005c71b480d8b1638da401c4650e711f965b68bda8e7f1b3c7b542dd9bf6193c16e435581860d5238fca3f116a2e945808af48d3b2c0457846719e261a722fbc5eb086d15c61fd8570834304f45ed8bd10bba2c1c34f8d851e8e068433845f18bd6135a29ac2730bed141639f85050e6d0ae629a82b8866f0c04164416397ba10641ba85f082a71b9c39f8aab02c61c7a064c1c717a21774169829b08123a8c0c1818517a2024419b879f1682054c65880011ce207ec07880c901c7038c34a47d9910617a404b84f7114a1c223e5c6af004d093e71a8d3f049e08fa3e0c403034625ba3d1c58b06d91e7632a84c48f1b17bc7ab477d96d22cea3b6c65b17f91d864a987608ecb) (q (ReplayFast.packedGroup 6 0x74c0f78c5d005e22ac5e881ef01222c1c5768d0d154a27b467188ad098900be7e08bdd09be07bc7ad8bdb0c823d242f78e3505061e344c381d91cea374415b8e3d0916392472981d319ce3fc401780cf17121ca4271874f1efe1c146f3864f082614f4048872b002e37ec22b8d7f00f23c24689894b18c60a5460b8f611e9e17cc6fb832306521122017c1d317ba09cc13089d702de05cc0c6802f00e2372a0f7c1ef09be2f7400b81d307fe21142cc8c7683df2f445ed809103de076426f8bdb0c823d240488b850de23f3c6b485ef1c6a0a0c3c689871cea374415b8ff11f822f7471e8dfb17a23dfc1108de70c9e2c1c1928ced1eb61ca4271874f0e0a08fc0ec8bdd17b6137c0488221002e0ffc5e88df705ee0c8c1948d29082e192c1038b07142e1bc47ba8d631de2220c2628d911d920ae211fcefd1e0e37244a585c518c63f7c7f0829500fa364460b85c11ec23d3c2f98d7f047d0ae630f88488443074c5c286f10a7a088413986dd10da0a8c6938c5b0f9a27aa0f7c8b703dd0a9e2ba853683b302445e88bdb14fa2244228409197ba137c5ea81cd002e076404888ab18ee2112048c513012210845c041d997ba137c5ea853d17b62c1c15381d912a622ac63b8aed12fe0ae20eccf491c6a1e3471e85ef0506261c60385f50622392c7298bd5006e0a9c73a8cfb0e52138c14d8bd1160e193c5ed864117ba137c2458fcf039a3fc47e080171bf63dfc1ff822103b23d6c2418ea31e12320c5df8c010b8a102c2408a4517f6016c27242b985362c1c5e88a17039a08844f689f91d4604746418d8518a90a9e5e885dd142e203c23b8287960e22442628ad0849f3464767405790361d0402b41f5929e071c1398ddb13ae00bc5f740cf9bf6033a0ecc3251c12379a00fcbd50536071c00f80210a86307405341718e1a379443641638bda0e6a04ecfc11e920d647a786211ec21c143308c63052a305c60f40799c6a35a41928dbd013a2f4200bc58b002e058c7ba807917b62f4440c8301110628dc5c2817112f906866b7820281170dbc5c5838106fe2d0200bc0170116058c03c8bdb17a220645ea829b03a605941808b8b0ad609a41b0849b0a5610ec65881f5122a28dc055823a82e31ebc7168ec9070632c20b1c079146e167a03cc1d917b6005c32085ef1c6a0a0c3c689871cea374478980791dfa348c15b86ef0c761d1c5e88a1701162f7429e8fc103a638f46fd88a113e23d6c3a7817112b60dd41bf83811e920e2c3cd8de71296193c2ee8f63160e31dc19282ff19da26fc2948f0f03263d3c7b08163065a39246de8d3f12661bf418d82951fe22d041f981a11b0a324c08a417183a60db40b882d883b32f6c00b807901162f745ea822102c7074c5e8829b1d4604de4418bd10bba285c29e81d311422c1c6c28c7716c625fc08a407997a22f6c03c808b17ba14f400b81d3026e058c20c8c6706022d8c1bf83811eea2d04161825f10d20a8c5eb83b6826f01e45ed801717a2022c5ee853d03a607647ba8137144e254c45b81ef08263c3c49e8a3105463a8c6c241379e2635a42f78e3505061e344c380171cea374471e8dfb01162f6c03c81d91bce0c943278ced1d060adc377870f1eea3fc43208fc103a63dfc7ad824f17b601e404580171eb63dfc7f886411f822f742f78e3505061e3473a82b7130e374437781d31c7a37ec1108239064e379c7e78d631e92193c2478325170a29442718ced16c604da127ce491b7a1d3c382828718ba3d24318894b18c60a5460b8d7f1ec2093c3d242879eb619047e08bdd1f9e358c5c28a51108a2d8c7a4813683df358c1df84c483b32f740e981ef19f20e2c0b9838103b20db40b8ca511ac504de3188a990b8901e6045801717ba2f5429e81d300f21064633837f07022d045c540799f823c4c6b485ef1c6a0a0c3c68987002e39d46e88e3d1c96394c5ea803719f63a0c15b86ef0e1e2f6c3208dfb17a2022c5ee82211bce0c9432784830e5a1c543a881d31eb6252c17f823911063fc409b8f7f140a289c4a988b511ae02e46bf829b1d4605c445a8883108a39f4528807882e33d247a78f61065a0a5418d86fd05ba19c44708d8f1b1a17746c28bfb06c504de7f88bd517ba08e47e78f5b1e2617bc71a82830f1a261c6e88e3d1c96394c01b8cfb1d060adc377870f1bf60c94241872d0e2a1d447e085c509a218ec45089f109023d446bf82b880f33944612401797a204dc40c813717a22f6c0b88a7d002e16342c38cab00f2159200bc28702e2318409b8bd11c022f6c3c1882d0116399c6ae8017054e108c19f836a854f04dc5ed817117a229f4153433f86ba1e0c0e6860b0eba322c6d382031422286c31a89db16e22e0c3d38802850f022c5e88bdb1aba0a1c19f8301096204dc0b887830846161c0e98ebd02ea0f5c7a9876f18090dae4168a370eee3b7219fc13717b605c45e88a7d054d0bae1398c14854f399c4168883146e1bc45c28e7312ea17e43bb868314b629a43d78d0b122638b20b8c2eb01162f445ed833f0b0e2f540e68f5d02e2203c09b8e010846182c2ab85290a82322c75e836f1aba3134180837f07020d7466882a7130a2884434806f168215c433489d5093d05c65ed8bd105d6022c5ea81cd067e161c211860b026e3d742ab85290a82322c5ea81710b0e155c0e684230a52) (ReplayFast.packedGroup 6 0x2f545e88bdb1aba0c9c7a48d7f1efe19044418f5b1ad217bc71a82830fde392c7e7853d1f82020c2938c5b031a3bfc54085550a9e33f47288ff10de601cc30881b90dea0fec1ff8e3d122a301c05583110dde090c27184b51c6a06e471e8e53006e170c6f382f1158a18c42e285a70712315c61c8cda821b175c1f5407d8b160664015815102f204340bc81990056054403e410d97ba2f44407853d02fa0e0c1c0837f17b6220c53e8ec9042a29445268a4f098a160c2b282070b9e135c0fb86970bda0a7c5a6812f039e0ba41ee86f3021a07d210ac17d17b629f45c2888306fe0e042b483831692366c6778e510de633c42b284191a0a07bc6d782c303e62a9a0faca6d1de107ce19083ca82fb14f42918c5b02fa106466e41ef8dea0ffc2db417d8a7a2f6c53e817c80fb2f745d68bd1101e14f43ff829f0fae2f6c4418b8514fa05f41c1838106fe3b245a681ef14a22b54262820700fe173c0fb83ed025e36bc10183dd0de601f20f7cbd114fa2e144418d9b19de3944379856503de10846d741ef87020e0c5c28bd106c22c8c1038cf300ba1acc2f080ff0c92361c34b417d97b62e14441852318b607cc3084179833200ac5ee815103de08545ee802b033205440fa89ed033200ac5ee88b50b1614f447d817d02f20d8461f8c5b027a2f6c48a88831ca202ac6568754842b07bc2c5853d11f607d40be8179116a0d8478f41ef97aa0a642c5853d11f605f40bc86d706c2384462d801503dd07d62c5853d11f605f40bc8bdb06c238444418b850a46316c308820903e72acc6148e510dea0ffc2b28e2d11ae02e42d640a7899a2d345918b8681230b1c20d82c280ab2f745ea81470a7a2f6c14f82c7059a01540be825906c2024465880a700060faa02ac29f0c4607bc02e880700aa03fc19084b91a4907be5ea81f706c202a42b381f30475073e09781cf0d1d0666566802b14b222840cc41d984722f545838bd10bba104c29e88a104361e8c09e8383142e17fc09b893d120a04520c6c587083214aa04ec1930139054601587d702a222845ee802b031a06545e883ef0bba203c5838ad1149e29342c18307142d054601587d717a2285c0c6858717ba00ac0ca85dd101e11dc45083ab07de2c1c39e83070752291427981170cb2160c3ac840f02a21fcc257808709f1065629e858b03a62924583817d02f238fc179418d831a22840ca4199960e11ea0cacb0708f506360158a59159904de2ee8896824722a41d3410f960e361439e40f9822e0e3a048cbdd026a19141ee402b8b1600aa041c2830be901ce6c78d8d0b821ab43e54071898a1932017c199032a01c2015c02b005e2f7403981d3094901ce16d8017005e0c3401583ff0981016e0f7810f03fd00ae015805b17ba01cc0178bdb06da2f4400b886507020dfc5a083f3026d01ce5ee802b00b600bc00b84e706da060c0c2836080b700ac0178bdd17b6020c07c8bd500b63c143788bd10bba01cc50284190a7a25fc0e98c6711562c1c09188f310d202441468261030606141b0405b810601cc5ee802f00b503e60418073005600bc5ee853d0832074c633816517ba016c0174091960e2f442ee8bdd1e021dd4048408381f22f54041802f00562f745ed801717a201cc50284190a7a074c63386f117ba106417c81d316c614f44bf838106fe2d041618221081221a41518ef51bfa0b1439c835d140e266403e861f07ba33040978360810703e45ea86f1005e2f74015841900e6074c5ed853d12fe319c41682c50e7225cc5ea882d17a2197440786f1140a2f7429e8c9b1786081c2e78361010604bc03e83dc81f300ac07c802f17ba14f420c81d318ce05961c08c5881f300bc015807303a62f445ee84190a7a319c5d6856880e700bc5ee802b083214f45ed897f03a614a4633801717a23db41c0837f07d22d041f9807317ba106418684a11eda12a41618c05064213640188f37192204bc03b8c3880e717745838f0102ca1064186853d03a6319c1c0837f168212841ff8f6d0a5214bc14d83fd1c2e315c03980fb01f208c402f80131e6d05965ea86f1024605945ea86f1105a25cc16280830e710596782813682470fc42188aaa8107080c10a87fb1e05016e5e885dd140a203c38888ab160e3d62015cbd100b6005c01781d9055e2f445ee8bd5039a253c66781f50536048c751808317ba00ac273408386c21c440b2405b802e2f7401781d917a2016c432818d160e020a02dc01707fe00bc1868bd117ba076420884d517aa07344a78ccf070218bc02d801717ba00bc0ec802b09cd016e583829b16823a8c20a8ba700b6274a0c6c30d09ce03260c181851e6d020e2ee8a17189e228474b88f5121e141202dcbdd17a217747808a1708222b941f688f30e7a21a4522853d0d4a2dcc221402b861a2f5426a83ff0536020c015805b06ae02a416f834e81072f5414d8bdd0952071c00f80c9031a020a0ecca4b03b10886161825f10d20a8c6c941d9805e2f6c0ec82da83df043464241d983a62de44ab801717a23db437083e9199e0e045a08acd082a097c5ea82a30de223ac0cd8b2f169d063605482c71681059e5e886a30fb6120208ecbd1101e37f40b3811c819f2f4432b83f481232f442ee83ed0e32320c5e885dd140a080c3ab84f3148a21d46cc407988ca2c345f4407190f6065c3e3402f89be))) (q (q (ReplayFast.packedGroup 6 0x2a4c29888df01560a6c70d40b78c56285c4088bd51d161dac53e8d7b10b63c32045c80b0c9a1e7422740539142162c1d8811300ba033c252893b0106022c5ed8883012e2f4450b85dd1b2e3f3c789863b1cea3bf46b485ef1bce17545ab85f508a61ccc7a484e30c8237ec192864f1b7e18f46e8879b0ea235fc3858fc1103a18ac23f822f13a6288c08e81690b823dfc08b8bbd0e0a064c7a78e2b18c6350c3b88f5b1ec2305c7e288571fa608dc7f28fe10a322a5c029408b9142162c1d8811300ba020c5ed808b17aa2f4450b85dd1b2e220c04b88cf170a08bc40e89d3160e288c02b88131536045405b8979145a2744278411d97a220742ee8a0902a618ac5b2819882273c141d8409d9e260272067cbd117ba2062057c3a317e236543e24083815e0174041849717b5020e02e80af1cbe2f444058a170106177423b80bb8bba3a84583812303f5020e05d80af00ba397c5e8880b0106285c315858b17b6118c067811d095610640ba830d07fa1294264852f03762044434817b107219a4361827d0b06013c0b386630a62044c0558c22823b033c2c58bdb023a14ec1ba8c5b0c99047672f84631a2a2f446f7880b142e18ac40883ff00e2195423b85310cc6112c0558833184632b408e8a8f040617b43578b590dce200439b88310e9104764c988c111ca2bb2067c58b17b62f441c180cf08320c342528e8d1b6206ea067ce5f17b62564262864c817701740578e5f17a2202c5ed8bdd10ce2d845e88a170c562bfc231817b146e1a046dd89591d1102be02e80af0b16020c20a8bd10bba207450b862b1d422c1c05d8037019e2d9428140bb815e01745e8881d0b162c1c6418d8505f63a8441e8bdb07fe2bb42cc80b10f1e0922057ca67010701740418bd516aa15cc545408397aa01745e8811d16b6017441e805d023a2f4432d8657033201740418bdd017602bc5ed41bb82ea12ac0378d82817704745ea8bd100ba2d6c2c5805d017620f20dcc647132d02ee08e805d17a2196c32b819900ba2f5443682a301762f6a0cccea10bba2c1c281411d81062f745ea8bd1142e017431583b10b0e0c3425281991016397c3b18035105a113c65c865507062f6c40881b90bba2c1c38c8e59023a281a0dccbd510ca131476d419980ba20f402e8bd517ba12942c3841917a2285c3158bdb015e20742ee86e1006e0e0c12f8b0710220a8c38b86cd150623fc12485410f0e3c3c44440af8b0e2f54421886510da326c1518b850de22bac31a8637015e293c4f5418f8f4609cc69340bb853e2e1423186f118fa18dc3268a4f015d020e5ea80bb031e161c05d8bdb12a6219c5e8805d16c2109c5ea8bf10e16063c2528083094a0dd4186886716c2285c4fb87c907262bfc291884d14a2088a0c7cbd1142e017431588ab109e063c5ed89530e162fc40418bfd18ca0dd429d858b06ba26944d18e551559063e43388ab15fe16f432b8af2817701740cc818e8107219c5b08bd1142e18ac57f80bb0106151c43786cb06ba34644ce8c710ba20d020ccc30d0b0e2f445ed870b07fe13020c7cbd100ba162c5ed870b06ea23241c98523114209020bccabd092105a62ee8c7309d102ee5e885d9017615b20acc15917a1059e148826f17cd05662ec8885104623e20a9cbd10c3a10d20a8c4291dbd050e6b38df5014d04fe139816904d5043612589e2819315cc55d40a784e619a2041ca171482290c0fd8d19027d01f609e8f3880bb00ac5e8881880830a344078260806f0c34064402b83a62f6c2c58151033200dc0158bdd0a7a104c36285530a662f446738073101e35745ee837f0702104c29e84cd053e029c5a68b2306c20f5c67983e700ba09b413b8c57008212d477d84cf0892063c18e81ba80e70dfc1c08b4d11f501565d68568806f162c01b405183f61594324403797a206640158bdd02a205e403e8bd517b6220c407853d00a20e041bf8d6100aa2944362813d006e051c5a68361164633cc2f08152806f2f740cc853d00aa2944362813d00fa2f54015815100a200dc5e8817917b6357444186d514a20dfc1c0838306023414572841d154e0b0c0f781f280ab00dc4e94053945a19ba028c03702a206645ee807d17aa2f440bc8bdb1aba220c29e85230a4e316c0c68eff084233f45a48e51078e1bd40298bdb101e082432a861f12b22c8c086805080a713ac678403797ba066403e8bd517b6220c015815102f214f45e880731ac200dc5288ae115aa1b1409e805302b6364414581591555014e5e8802b17ba05445ea838317b6220c40781ef037100de03e8bd5005605445ee80731ac205e45e883ef005601f40cc807300aa143440b8bd5054a050c1c0815117ba1084591837f08323fc420f85ef1c6a0a0c3f780831ac2379c2ea8e3d180e0c440bc8bd117b635741938f491afe19047ad80371c963f3c7e08d690baa38f47298b9b17463dfc5e8880f0ffe2d34679805302ce07fc00285c105e22b1439484e30b8a3724318832b1bed06e6528837f07022f440a38b4d06c22c8c679820707ca178423b84c480ab01f45ea802b02a22f740cc807302f22f445ed8d5d110614f43628495027a2a042aa8cfd1ca21bcc02a417d960e2b4202ac37f07020e0c5ea8bdd0a7a051c5a68b230cd201541eb826d18ae12d423c844880e706640158bdd02a205e45cd8ba300fa) (ReplayFast.packedGroup 6 0x227456d8f290576345430e89a113521692078c05717ba2f4402e865506663c3456d8a17107d038e029858d17ba2f4402e8bdb0e1621145ee805d00ae02ec03580530b1a2f445ed870b06ea0dbc1998a47061a0ffc1e88cb9101629442168eb9185627d44f689f310ba056407182031e5204f429283911c5e157c0bb820717261a1c0fd85e102a5038e0e4813901f102ee5ea8bdd01c602ec02b8053174e163462e40e38f062f6a05dcbdd00ba2f443858bda80d7015c029858d174e01ac05d8d4514a205f205dcbdd11423782035c05700a62f4402e880b0b1a18ac50b8e5f17b6118c68a806b149e1314528858311da112c061406b817601ac02b805317b6017472f8bd1142e18ac40580e300ae1ffc02940e38f5a112c0788b9b17462f4450b86630f5a397c5d6880b0b1a0ffc5e8862b142e112c0718bd10c56285c22588a5118234a46bd40e395de239408780e31af5043e1ff835d142e2be44728d7b1a4234a45ac81dd0a1602a461140f191422b4444188d911ca24946bd89ab09d60d02071c213068102ee035805700a62e9c11c8bd100ba2f743858bda814b2f442ee880b142e397c23b80ba813b18340dc406b80ae01745ea876300a62e9c5e8880b0b1a1fdc3ff806b013a29446a2862b142e112c5ed80c3111214f4787409d80ae01ac02987ff0fee01745ea8763174e2f44405858d013a351429d84131e7604f40cd8bdb00c602945ea818917b50276035805300ae1ffc3fb805d17aa1d8c5d38bd1101616343158a170cc6112c04e854101c60e0c5ed8d89109218d43d940e380ae017472f8bd500a62e9c2c68bd10a462f6c614874c81870d7450b862b1092080c08a8f68814b104c4508e3f1106057204eca170c562f543b1809d119e080c09c8117132e1aec1c1872e813b285c31583391a92327c5ed406b97ba22846f0405780ae01745e8806b00a6163469a809c80d720745114057821e2f4407885dd00ba2074071809d00a6015c5988b39167a2cac2c68bdb00d6017402980e3014a060c0c283610259029604e80530b1a1052035c963082a060c0c2836101860294169888315661f641f586f5080632c4450879f00d602a42438bf281872f4440e830502f60e543158a1708fe030c321851b135d04b641e89f90dc1043e5e8805d01e22c5c5ee40f1813a014c2c68d3481c7014c02b8b39160e2b4204ec09d00a62b9c02e80e317b62f44029805716622cfc03c8169142d038e782809d80ae137a041c84d0445015e041805700a6163404e841902ca0b6204ec09d00ba2f4458b8bdc8107015c071841900ba2f44029858d1276020c151838504be06141b082d88107020c5ed40e3813a01745e88b1717b9033e03c8202813b3c1402b408397aa2b7457186f1170a296c57587390c6a061c74b405780ba2f4402b8ea1103a17745838083141216ec0a98d9503223432041ce751dfa35a42f780571bce17545ab85f508a62c1c5e885dd00ba20744508ff100a616347bf8a4717ba3f040418fcf17b6220c04e8bd100ba015c523819517b902766fd8a831a82193c5118c77064a00cc6a28dbf1e9218f43158a1708fe04dc7b1810f1ba235fc08b85c1104a2ef42718f5b1b9202742e2890d1fc22a5c337408397a2017402b8a4717ba207451181d880af2f6c45080530b1a01745e88d3517aa21b4151829f0106063c02b40839ac62e143788ad51de231f439c81870c6a352a02bcbdb17a201745ee870b00a6163469a8bd518ba1e0a029c05300ae2b32038cc53088d015e02e805707622f442c5816500a60e7c2ee881d17b6298445288a315b632c450b80f10c3a038a035c883070e248469d8f7d1961015e2c5805300ba2f543b48057145e0a8c74d819904c9015e0298bd500ae033c2c58bdb05a601ac45288a3080a1c24096406b80ba033c04180530b16015c5ed8bd50ed22dec03c83870de23bc44418e7f012e04b410183750f81015e029805d17aa1da42c5805717b639841518e9b0332099202bc19302ce020c02e8bd5019e014c2c58bd100e22f6c035812d06ea015a0ccc28d144501e65ea86350f760df202bc5dd103a2f545be87690aba228402b8b0713a6284c5a18199190220d422e8079157e18d435e4199914222243f2840302d104b65e8805d00a63dd40bd406b97aa2df44b184230ed2162c0ba8e9b095621b4035826111122284150827d070e39fc10789af0bd217ac0bd83750a761c241e7846d1df612f409d812d1bfe1e7c56c82091b3e07ea0bdca1709f501c65ea87690b16291c0388e9b06ea152409e8bdb11120e1c0bd419382ce2f4402e8bdd1e0a291a0bdcb53074628fc58c840d176d059e6a98052819f0ec42c5893a8193292c72840718c560322029c58b1142020c0298bdb00e2033c252805d02ce3a2c441809717a21c2c0d4416797b6020c441809700a62f4403880cf094a01743858e5f083206a405b4123970a1bc44168f26823b2f442528a1700ba18ac20c85570c160d144088cd1125e17a44d740b786ba02dc1a08f690ed604562a08d4882272f4403184a5142e18ac20c880b135e0e1c7108b631bfa1a6c46a8692819f25ec5ee408b9106025c19988911242080c04582bb14761efc4d3899f1a2a160c438408b9106025c49087af04062acc4d282ba80e32f6c5e8805d00a6202c04188a111222bb4045807117aa)) (q (ReplayFast.packedGroup 6 0x1bc45c28d631d26296a137c17103122f6c00f805317a22fc40cd8ba50b7234e2120ca2719b1030e32d80c2831305c45ed8b85003e014c1ed818906ea162c406819b02ba0f3445286f511ae220c05c825917ba14ec62d824104de2f444418b85167a07bc08e426f848e2acc72881a7040618d43374259946e1682123c53b0b160dd4029847d191e00462348010805f36d4017820284830dd462d8ae8846f39444bb888682e3007c5ea81710d822f7411b824714a20902123c1710d822f740298247193a007c5ed8bd503be2ebc11b8bd1116e289c441826b0336220c5ea8bdd0a76077c12c8413049e04f479d426b86f20cc45e78eff09d509664418f2b1812093e72885b6848f08dc00f81710d822f745ea824714a20902123c4a702e109062c58512846f378c0b8cbd5003e014c1ed858b046e09040b88513114a31da120c8a11d9d08fe2898bdc846f007c0298bdd146e1684452880c82e30dd42c583c882bb0c0c1e441138d5a282a00fc58b003d03e65ee8c9b082622045c2805312ce2e5c4be886908ea1112045c93717a2281470580c31859007e0e98bd1046e28145ed801f126e2fc4089893717a22fc445e8b850d822f744a98a05103a18ac0298ae912ce27e44f680c3089630b42bf8c9b11021924434841312fa27041018acf0889007e5ed823702e22f544a98bd1140a20743158a2702ba022c5288a4f149a03e456a801f057a08fa045c95317a22814045423f958e0d120b8c23717b6254c5e88df310da2f54151829f1dea1bc45c28bf1058a05c45bb89ed1ddd08de5ed80530b1608dc49b823f070625641a086110dea0ffc441824081172f4440e805301161a7c6bd88c71a8108fe5e88a1717a22f6c11b88831d9208fc3158b07011620440a0423f91063b242c581d3047d090e37a81ef19c6159211fcb85126e1bc443681b9053e31f474a85370c6e17ac02842378b16014c5ed82370706256430886f507fe220c0be8a4f047d08de5e88237142d09062b28cd6846f2f6c5ea8a670b160a6c0ef826500a62f4440e813717ba09046fb8237160e022c5f2869f064635ec19488c718ee04ec6a342418daa2f545338bdb17a22074315888304822f6c44186d517aa299c14d858b17a22074315817d14a22b8456a8d6d003e0af42a0835d12fe13f40558633033e386a120c17d098a2b8456a85cf163217ac00f86930e3206ac48e8b5f16b228b4232423f8aca353a11bcbd1103a007c583422f8da63daa089ca4d02261312111c5eb073107665ee8fc103b108860298bd1140a28642c58df683b31c0437481c905de12340e781d908be3f3c4f4421589d60d02107cb6b0cea04da0d7c1af0c1907d65808baa83072d740c141f3940e3b1c10141658bae173c40e83a3189a0d040b241f18af60052037cc45048d0056606806e8023004400a85aa83b33fac2ef41cf9fd2177a0e4cff10c01048e3b18122814f071c0534051898a01420ddcc0d0af1060e5cc81828183162406041b9905a3a6a0d4cb791c41066e2c586a883332e845144195960a1d920c9c4e10551003600a800c83230c44377418f97b6289c49f8bd5184a080c43e839900f106260f281e7164620320c1ca0d15fa19ca0a8c35302a105ee5f88953140a20743158b6101e22c040b48c8b0af62d3c1cc81fb14f61a120bbc9531a51030e0618bd082d32d846d2410f901e2c9c6538da681f322d408780f9179d01be03781fa8183108c06041678ae628fc5a88ba7177105961ae8b61191619ec72d415d97a220742a285e91466112c36384ff1c1505667338c86817b02f40f840bb974602ea0a9c58903be0a6c2ab816504ca082c29641398682160c65a413796022d8400f412d80a62f4450b88ee823b1da43dc82d4803f18ac15e8c8306bd006600c801e822b2c044ab8b51191618ac40e86d316d61c7448b867511a6334442f877302bd044e70580c2821f281451388b51c1627ea07cca270ed903c640e8c4881c73dd466482028187173c41d40c185f2237205dca2d0cf902de04b897080a7074c02940a58e921ce2051c8a1070e386a045c5dd103a2c1c051406f8dd613b2035c7f7184e15f202ec58f1ab5015e1cf824e80a7015c02e80530b1a01bc0458ba71cbe01ac5ed8e8b07821b0c027820905b20dfc175408b80de294420c817c80df2f745e8805d17b61c2c035805700a616340378bdd17a21c2c5288d650b1a2e9c62e406f974e2112035c05700a62e9c02e805300ae01ac0458bdb08322f44405858d094a18ac50b80a500a602dc5e8806b142e0174315805717b602ec40587f30182015c029805d00d6022c03780e2818303040d440a58896094406182d90706212c3f3869a80df01bc05b805300d6022c5ed858d15ce0472037c05d107a014c2c6805700d6022c20c84a5006a01745ed830d17a2285c315880b0fe632e41c1838106fe03045e88a171af621a4037862f014903065e885d90c861a4c060873481c7163401a8bdb15ce044a05bc05d00a6015c035808b17b6129472f8bd1142e18ac20c880b0b1a02dc3ff844a817701ac0458bd100ba015c0298ba7094a1c2c5ed408b80a6015c5d38bdd17a201745ed870b00a616344228bdb17ba038c05d806b00a616345e8805d0e160dd41b7805701e2220c52887d909321c2404581c90272045c73e869881172244199808b0406) (ReplayFast.packedGroup 6 0x1d8c02982cf14b6104c23a81871e4e068c33b81bb027614f41ee409d8c8602f439b408b97a2399c19985828103180c0fd406b816a247c05f83548013007c029858b17b601ac16488a506ea0f6c30886f506f617ac040815d092e00244ac8171068213145ea84c319de091c5ee400980d60dd42c58bdb00a60f6c46482c90c221bd41bd85eb114a220c05c82fd02ba17ec00486f11c5a033a004cbdb003e125c2f580810bda162c5e88bd5011600243fb8cab1d5e08fa004cbd505362f6c00f80091106056c37a858b013a2f4400f815b0dea162c5ed880b10022e6c73e80ff03de1a4435686e70ea502763318883130639f4348408b97aa054403140819c663932035c01f0b162f6c5e8862b092e01ac41687630de22e1453e808112b6327c4aa809d0cb21ffc0ad80b11e8a13140dd88a517ea2f742cb8b0902e2022c52d8c290d7e11d43c58112813b014c2c5895b0c221bd42778b850de21d8c4168bd10c56202c2278b9b013a2f44405844f12aa327c4ad8a7d170a18ac02988a515c2165c3d6844b015a0d040dd8b9f0d8604ec5ee812310f62cd44be841308ea068c78883dc813b3a7c04e811111ae226435f408197a2007c03580810cb2056c00f8bdb17a229f44598c2c81032f4400f880b17b618ac0358081013a2e143788883128e033c2f841138fa2111207cc4c501f207ea067cbdb17a2007c53e8b85098a2bbc1678a5b16121ebc5ee841308ea1114434867718590276225822104f902065e88a7d116622e4616406b97b6162c029806b05ee02044ad8d668103033c04e806b003e2f4431582210101033e5ed88a1149a2e5c42d409d803e162c5ed805300d60bdc450815b17aa077c24b8bd105360ffc1108d67013a198c1c080ab0286308c07a8bdd0d5a017c29e841f0a5e16040898ba31736033a089caed0259027668a8bd10a6204e4262888c80d7007c450815b17aa2f6c0888bd1003e22842f8806b17a2007c4058bdb0c56228413e8bd5053602745ee8113149a2e5c42d411397aa125c02981130606051c10986ed06c2021c6ef414780a60c0c5ea81fb04122c8c20f814682272f445ea8883092e162c029811307ca1bd448e848b00c5044e68a8bd1101618ac0048883092e162c02986630f5a14f42f08189027a155c34d806309d624744d781390dea067c05589a702aa1b9c41b8b5916be044c672415b97a2196432a84c51d59044644184970b16014c4ad89550c221bd448e85eb1a2a05c204ecbd503be2f6c00f8bd1146e0ccc3018e4d045101ae5ed888311422f540ef801f092e162c029826f17ba0444623806b12b612ec10a406b97a2007c45085f117a2014c0888c47060609bc5ee801f10162f6c31588a104fa220c5ea81df092e162c0358a4d172e3bac434848b082e0d8425d8eff046d01ae5e8806b14362844088826f17ba007c4058bdb0c56228413e8bd5053600244418d15013a1fdc4148aed17fe07ec09c88ed0156386c0d682f5037e191c34881a51216056c101409d9a2a2f540ef829b0012125c2c58bd1013a294452784c5027223b40558e1b02be309c1dc82d882bf2f442ce8735034a2d64232409d91062f540ef858b013a1bd41dc8ddf1dfe155c127409d80a60c0c5ea858b17a218441b0821303f604e447680ab1c36309c0f0837b0b3a26cc0cb406b97a2007c450806b17b622845268b9710b501ae2f8801f0cc604441378bdd17a2202c5ed862b11422f540ef829b0012125c2c58d150a7a01ac3fb882917fe3c7c0fd8139077223b40558c271c3606ac3f6819f0c8e056a035c01f0cc62f444058bdb0c5622841378bdd1a2a14f40888bd503be0a6c2c58801013a293c62d8139077201aa04ec8a117aa2f6c00f809d15dd056e0af8bd8822309bc5ee8bdb110622845ea81df003e125c2c5811112b632c410a411197a2007c45085f104de2f745e8801f10162f6c31588a104fa2f5414d80091106125c029815b0fee1fc44148aed17fe2ba46f88eaf149a131409c88ed0156386c0d681111422286c1f281bf05ea2e42088c88303be2f44315858b1016044429e819f036a14a44bf8a770aae3c8a0adcbdb1142056c5268b9710b5056e00f8bdb17aa09bc5ee8bd111420a6c44184971a2a0a2c5288a4f098a04e447680ab1c36285c0ef8bd10c56162c405819f0a7a1b9c362897f0e72155c0ad428b803e2284577812c842b377c77f891d0aae17ac10a409d97a2202c68a880117360024315866305161bd446b81ad035602744ef86a1033d0a2e68a829b17a218ac405806b02722232035c0ab022e386c035819e84fb220c3f1426f914207aa114cb610c56202c1a0813903f6322c05588ed0406304c11d418983be377c362838106fe107c5a688068287162c1ff8d290442077c5e8880b028604da0b8c95b0682293c3768a3d150226da088c1df0b1614bc41488830cc614f4362897f0b02033c37a88870ab61b9c17a8ac319c9033e5e8862b00a60f2c5f983e10d5e0444114809c8117220c2758564803f06245ed8bd102e22fc400f8053011613140cd82408117007c029828b17ba06245ed817117a22fc413e8937117a09bc5748eeb175e033c64d808a8517062436040cf97a220740298bdd05a22e14209860719ee3cac09d845708ea1514259897d1992075443d80ce84fb014c00f817117b62f7416884bf17ba)))) (q (q (ReplayFast.packedGroup 6 0x1c0f5817d076207645278c171ec235544ff805b061639d468d8d6b0ffe3a5c4768f0c800f0214115802d18ee2c1c2ff8bdb144e28b437a829b1ede02e44418007045631dc5b78eff01f20e041bf8c79040625c45a08a9d158216c42448414800f001c1c1860b1a5212ec60c84eb093a0d0433485d3019a034c38b8bf3001a04ec11880131e81001e5ed835d045631dc5168a250dea0a6c44180ad09fa0e041bf80ab1682386c3c980a3082a24b41ca8119000e191a09bc1eb17ba2f5409e83bc810f2f5404280b917b6220c48e85eb124208ac63b808701f304f477f834507060e52043c5b707060d0460c86ed010d02e65ed8883005a292c5bc857301723dd437889d9189e24f44be808b172a2e747098202817322845ea8bdb092e2e2c09b8ece810b2f6c44183df06ea228425d891d124a02e42f58147010a24dc5c285b7179e246449089290b5e18d409182b304be12740f58154810b22840ad8bd5010a03e20adc1eb02ab24e40be414797b6220c48e85eb073e2de40a34137893a04da0a9c37707c634ac1e583830dea337a0a8c6f5144e172209bc8a113e213ec5aa89570ca20e5437a8f42812f1d8c3788b8511062b2c529840700f2025c3db87bd124a3c9c63c8a25145a26b456086470b62212a07bc57316aa0e541c38e7f135e17a42f584fb0c7e07ec6ba8402818718a44e48990815b3a34201884a810b20245ea81df0b1e0f7c06180f706ea2f743698c6f015a0c545ed8883097613dc3918085026e32a2056c6d310120e8443183c106660dd42c78cbd150e227c37a87cf17b602b432f8d76828f10342db413992d2309209bc13d0ca504b6628818e815b218c05640d981b20e92062ccc519020312094ca270b95047631a86b8822b22ac46540ff960e1ea4053405b9c962f5402d87b481f3077c2c482751629038e45a819503320ddc5138953170a1d8437888d70ade038c04581ae81df246c39840cf996e2f72061c1df1eb902fe51b8178815b2f3c30c8d76814f2804304409d960e3bb2048cbd5170a1bc431a807918fa3a9a038cbd5170a02440388140812300b414082630589022e415848480eb074c130407197aa1eec31a807905663a0202dc8411bf6379c3278e451b6500c61ec8570805f2f6c004805317a201d45c2803116b616240e980710a7e3c1440e84710a8a024402d8bdd0fbe12a420c812f03da34f40c28267066a381c3b4854900f2115c017407197b600c4004807517a22fc45ad89531e0a05ec49b80c3117a03e202dcbdb17a22fc40048b5b1e0a24dc45e8199146e0274078822f10b22b4c3a0874503ea22040e24031806200242c78053060238da018c05b0012163c03a81d3006201c45ed86f1001206e40968e2302b101c65ed8bd102ca2daa02dc0090b1e01d45ed81d317ba10645b18053095214f418086f1170a220c0568ec91876016c49b8bdb11062f44315805300120c045c28b55023a090c1f2835e80b70b6410d837f07022d046c181ed08ce01c2018c07517b61bc4004803100b630f424b815280eb01d4045809117a9022e03a808b17a90246029800908e200242c480a7038e2f6c0298e7d033602440948bdc814f00240ba80a6811700245ed858912a62f445028217103a04dc5ee853d011600245ed858917ba06a44a98a4b028e2e945d9408b831a0dfc1c08b411aba105203ac07517aa033c018805a80eb014c76980088063002410b803080b700242c780530602071c5ed8bd111060a6c1eb805b00ea2f440048217103a163c5ed8883041e03c4045895b068205c40a9813880eb2f7429e8239083206a40c68b6309d60dfc1c08b4108120b0c32a85830cb221a42b28ebe80b72f44004881d0b1e071c14d862b00a60c045ed805b017e14f425484f9083206342aa854f16c60dfc1c08b411b06188c161820518ae21a403a844716c228dc3698b0101fd02fe5e88b2117b600245ee80ef06ba04544ad834106661bb404380bf0a4104565ee8b6117a218ac59940ff932a2a52067cbdb092e2f540a38bdb092e00242c78bd1019e33fc0788114819f2f445ed895716aa322c24b8bdb17a2299c07881f5019e185c07f414797ba14f45ed89570012163c0298301038e2f4420a829b0ad606141348361040a165c55b82968287163c01b8414825300240ef841917b614ec4bf8053095204a40488d3c82532f6c441824112fe014c1688009095222d41358c250dce2b3c7918ab514963caa04ec821030502465ed800917a228dc69c871f1ed63d7439182ce80d700240298bd105a2393a02dcbdb11062f442258c4b00d500c60048bd117b62074110858900a60be41ff8177026e2f7420c862b006e15dc04882c3064221a453b8031133237f45ac8f370bf6270c4e28a07013a2f6c0298bd10012106417c858905860b341ff822105361054094805b06e21a4c3fa85d70c2502765ea86f1013a1ce41ae8903057904e627580bf06cd02b63788bdb1c4e20b44b980ad0e7104b6139817504c1008e0118aa6822718ac2c1810b02d10246004805301222f42061cbd1140a030a088ca511472211a07fc9631719033e4b18772817f126c20a400b85ae002a05ecb69001502d602980090602128c1a840b1988a1ed46208b88803f30c44be4009801200ac57f8a3715a1002600f800917b62f446ae40ad97ba2f4453e84c5170a) (q (ReplayFast.packedGroup 6 0x2f543b4803300ea39840b981b90bf60f0c466851d057d0136003827b00922f6c016804d1be6001a026cbd50ed22df403c804d17ba27f402b8a510a3a104c0dc842480af074c003827b00921da44ab81b9114209e2028cdf3000d013601b8957080223241d18120806f00dc5ed80511d1622840288bd5006e20b4026837517b6025a028c007009a0dfc1c08bef04f6385a026c8a1006e001c13d8bdb009a3a2c70b89bb00a22f7402b89dd129e032202bce8b1bbe04f42ab8e5114a23a62026cbdb114200dc003827b009a015c70b8bd5105a025a02bcbdb009a228401b800702ea05cc12d825d00e220b402b8096810f2f6c5be8ea51279015e01688a1006e20b4662804d00ae33d411980a30142048a038c03704ba096c003817302ea2f6c02688a117aa27c41ae805100ae33d409e8557110613ac03886f5097602147088bdc810b078c054818a80e3156c738834080af2c6c52b80f680a305d44508dc2809b22840168037000e09ec1ef84bb009a385c5ea80c51e8e0284091404d87be12ec4508037000e05d40b7817304ba01345ea87631e8e01e409e8b7d19e901366e18bdd1cda023c64c4037800e00dc1c0837f03a63ac201bc03717aa2f6c02881d3009a021c02685230a82001c13d8071010a2f6c450802d13e200dc5ea83a30e16219c02b89590682056458c85eb0dca24a40098e5b01860424108874a80af01c45ed8e67010a015c450803717aa00b474282790446004a043ce9917b90216151839c80e30134423405797b6254c5ed803717aa014402b802d006e2f545ed88a1144e0314026807100ae00b401b8bd517b6228451380c5009a001c13d81d51d9a0d9c2fe8b1f04ca148c0b9808517aa2f6c0008241073102160fb8085014e0e5450086e518a22bac0e080ab10b6310c344407180e204f421d408587be0ac429d80e517ba02bc06e407197b6398451380790259015e151839c80a3294479e404d805a001c13d8049114201344ee803717aa1da40288853075a3a945ed8cc51112080c43b813904f22fda028c2a307390136003817504f601d2024c51f1a4d00de6f98006802722842be8abe800f001c009802d14623184151839c80671da43dc82251cc22df4151837d07fe37a2009c02d000e2f540ef83c10502099415182c4800f001c0098049045601341ff8033070615cc69488a1061e0c2463b8432806700b40098007160e1ea4024804d126e2f6c2318d3106ba1bc40458b8516ee00dc0198bdb160e1ea40038013009200dc0288b550c7e015a028c3ff06ba08ac5c286f100a20a6c0ef83ff072a06cc2a081090f261394054823300be107c2944051828221ec27e80ab0f4206c4419403380660e5403c878507321e1c2264033828221ec43084fd1af618dc50a8a0f1a32013c46585d3036e23dc0198027128a0ad40ab8464806f001c0098b070f5201245ed83ff009a0c3401b86511af62184091814300e101365ed8463160e1ea45c2893701fe254c0ca8a0116b231d45bb884913de334c1c685d3006501265838e1d06ea33ac18688cd0d8234345ee853b18b500ce58382e28027004c11580330706228463b8e9880672f6c0168b070f52001c0098bd500a2021c70e8d311bce0a247ab8dfb1afe077c14d8f6f04562ed42408a89050a02147e08f7f009200cc5ea8013114204f41158c77077900ce4508efd160e1ea45ed835d04563d240198f5b0c9e35044658c77036e027431f884b072a2ccc2628c8d142a283c0a085d311ee1c5c38c81a70f1208b4232404997b62c1c3d48bd507fe0d741c780ab1066017c0568bd5053608ac58381df027a3bfc026823506c207fc024800501f20502056c8830d2102763be80bd0e4a379c7228e15104a00fc3828e4b17aa0d142ab8fcf0ebe0724177848d039e350c631894b1b921fe418582551ce9021e58387a903be2f6c37b81151a1a2f744f389f913da27cc5288d4501fe0d7463a8e8d071e21241dd80ab0c6620cc04e85ed0ba622fa028cbd50026077c003830d07fa01441fc822b083214bc01b8669094209c2042ca370166229a028cbd5000e004c1fe830d160e1ea40ef8bdb11560144003830d07be1f22028c0ff12a608ac2318a010a8231d463b818d109214bc1c0837f07762d045c5866909420a6c0758bad15ea2f0430c827f020a131468487d280272f6c0038b070f520b6c70e84fb16aa0fa431f8f6d00ad001e0168bdb000e07540ef81e503ce2f547ba86f1170a022c03c88a104062f6c0438a25145a016c5918152800f2f6c441802d000e3dd449b86f1170a038c1ae808b010a004c37a8a25145a01441c189ad12b225541a084bb0c2231f4739805b04ca29cc0d980d50cca1ac4155866680a300b45ed8883000e24dc5c28f7506ba251c27e82030c6e014471385eb1d2a0e72043cbdb170a220c48e8925150a17ac0d38637098a25f2042cbdb117215941a0863709f9016e63c820312e22854013401397b624746ab893c800f22840168de705123d5c6fd877d1c962f5404280b917b619047a48f5b1e2602f43278d7f1512391470a83110dde00fc0438a271efe001c5ed8087144e28b451286f517aa0a6c7b780850172220c1f181510c220f2c0f583831aa22f742108137160e1ea4474835d0e3213f43a287410156191c65080a2800f3bf43cd8b070c76118c4a58c63065e) (ReplayFast.packedGroup 6 0x2f6c5f5829f0e26388c038403d801e2f5400381d304ea14f409780570a22026c4088849021a0472009c58b17d60a7c3358bd50e262f6c03a88a106c2081c2c58beb053e19ac5ea82a30e260e041c181d3002607743cf8bdb13e228c41d884df1a820d743fe87ff007a18d430a89db0af604f4037403d93e22a6c63c40138b162fac1b0803d160e0a7c0e988a1040e19ac5ea82a30e262f6c1ba838107060dfc7ba8a3117ee0d7403b8a311eea081c5ed8375070617b402f8061002601b43758f0f0a8231fc30d81fa80ef2f2c2f18895070e313c31a89db027a3c3c395854118fe2f7430d81f080eb388c038cbdb06861c4a037c72b17b900f638983e3007a26d407480f3162601541e5406d97b60d7449e89db0dea324c31a8651016d01a677a8bd48083010459340678056002400880170dc200bc3d78bdb00a6030410b8bd5170a1bc468b402f812a00ba031c5871b4e06842a08c3310f601f461f405783a22ea40fb404d87d20f7c02640518b1e0c54189849d1bb101365ee886701ad012671a8805050621044c38dfb1bce193c722806e80772df45ed403780ce01a2015c011005500561c1805300120c042118011005628dc5ed8bd102da34141138e0114c62c044418d5d002a155c0a681cd092a1d740c981e91d92374c1eb84ac802b00440158bd517c62f6c7118bd11cce159400a8583179100ce3ae8e42805f2f6c4a98bd1140a00440158027813e02840d0402397aa0a9400881cd00562f6c0048bd1004e1ebc101802319fa322c2178dd4804f00445ea81cd00562f6c3d7820305c200da008c009005e296456680090076009c21180530066089c0c0843b002210ca019c03317a2196401d802717ba28dc5b086d3160219fc10f8aa10b063454607403b8b1e0022013c00900a6012418083d7005e074c0bf8a59053e32bc566820504da09dc1058027095210646c1804d0012014c5e880330caa19642628acd101600ec5ed88831cce160c36584c3035214f45ea8ab3031a29d453583831ac2245c4ca404d843601dc1ea4027805e00cc0048a590ff62f4432c865502fe074c610829f0c562f6c4418bdd00a22d843df86d30f22009c0198bd10cb219543df8bdb11062e14337879715bd009e0138b010b060dcc026405180662f4432c865517ba1efc01d8b6110160024029804906022f6c37a8d2907ca044c5a7821302d63b92026c66f01560b3c11d814f068d00ee024800900a6161c19b40338066002452c802e806700bc0048bdb0066108c24b804d00a60024019816d17b61d9c49b856500760d945ee404d97aa053410040338066002402980490602161c0268bdd08322f440318bdb110601445ed8049009a2f7424b8053001212a420c85870602074c0bf8e171b0602d424a83d709b6315a028cbd50ece24dc2b2891d09ae1bd46168677197e2502026cb6117a218ac4058bdb1106399c0288009009a161c09f405197aa2e143688d7301760d2c359807f1cde396c53488150a0d01365ed8e67146e2d845e8862b001201242c3880b00a60c0407886d3160234543c8834716d629546d485e1069a1eec476813117aa0a940fd85a9039a08ec10983c901521c0a024c00900922f6c6ae8bd08093296401740379a0e33f46664033806600da01dcbdb17a203c40404037801200d4017403380122964017402d913e289c1c38c10804f2f745b0842a801b0bbc2ca82ac800f162c0168007006e00cc006804907060dd41c0837f17b62fbc0268bd51d161d8c5658e230bf225d43788b850246118c05585ed06ba294c002887b10c200ec1ff80fd0f6e35ec68885fb06c20d241f48a15141e3db409288a1160e2aac5768ba3004d013e1ae8203166600141a4868a809b001c024837f070209ec712403b861e081c0b1803a80932f6c0168037009a23241ec800d0066001c13d84970092014401b804d009e001a028cbd51d162b2c2fc89750de2048c05585ed0e72001453f83ff1a6603d407e8c1904b601b403d80cb018e0d246178133037a353425b819c809f232413d83ff1c2e0a6c6b3816f00a1012601b804d11920f8c62f804900662f7451b833316c202fc57f8867016604841a088af010501365ed804914020034016803312a6013c0198497175a22ac026800704f6077c70b85bf05b1013e5ea8e8b159625d431a86f8809b00cc5d680ce809300cc01b8e1d175a22ac65b8bdd0a76012418688cd1e5e3abc2914049806e0f7c615400d806600dc003827b054620b45ea8a7f07fe385c0b78bdb06c200344a98d2900a22322006c037000e00cc53f882d17aa09ec70b816f06c222843fa89bb0fee077c5ed804d00922ffc2df8e8d10622bb457c88291606183419e804f0bca3bfc1ff8b33013600340ee83c70ca20da43ea80a680a302140ee404d811e1f0a024cbdd1bc100ce0e9805117aa01340198037000e09ec58f82651a4e30640dc813d00ae00b40038bdb006601340288b1f0bfa05cc024827b1a4e306409e8bd503720994147803707fe0a4c04886f112ea06c439c8c7d015603f408081c300e2041c60c8e550a9a150425b835b1c32029a038c9eb14a20b6202bc8c907fe359c0ee86f1036231f405589bd0d1101265ea81b909960122028cdf3000d01360e98bdd000e1b6c4508de080933514528809113d500ce5ed8037000e09ec024804d00a2))) (q (q (ReplayFast.packedGroup 6 0x2c009888306fe0e040018b41169a0f8c1c1800703a622846af8025069200341e58bdf03de17b438382c4801b2c8c18c8317082d002e2c580131a623c4c7bf837f0702000c5a08b4d001e3f3c0038e351bf60b5c5f78de70512193c701898700162f6c1ba86411eb63d241c18a89003a008400283b109be357c5ee8fc11afe36047228049032200fc382875f0392003424681cf1a86318c4a58359016200e473a8d1b1ad61fdc14387ff0c2e14da009c37f0702000c5a08b4d17b60e0c2c583bb0d822f7429e897f144e220c2b78977138a004c2f685b5005900965ee8037026a0f72009cbdb144e220c5dd8977054d003e001837f0702004c0078b410d81003e13a858b001e287c5ea839d0546004c001837f07022d345ed838303a62f7429e8f0f0061003e009800f06fe0e040038275004a004c1bf838100062d04360402597ba14f402b80551649004e012837f0702000c5a0858b03a6004c007802506fe0e040018b4d1682162c1f18383000e074c13a8d1f17ba14f402b805f0052328a009c39d002622945918047008a2c04685401387c6162c00983ca804b0dfc1c080031682137a007c58b03a6003c00d8cc7001e000c1bf83811682009401e800f044a2f6c001837f07022d340e9801b1eea0d741f183830b16229445a83cb0dea13d448886f10e6100f65808d0a804b11cc5ee401b97aa155c0a2400f800e0dfc1c08003169a2d040e982750b16003c4528b23008e01841bf838100062d040078b23008e0c0c1dc88a5000e024c1f18bdb06ea0e0c0e982750b16096c0128509174e18e423d8b1b0a2217345a58b09160a2d1459681f90086006c43483971d4619e479882f510010096001825b06fe0e045a68bdb070600944168a311eea0d7401e8b8513b501861ce8a1f05462f5466a8a3100c20dd45ed835d0426024c04d83e30706142423d85a313ba021c2888b091696276c64981f90eb6006c31b80890cf236e2030c259008b2f7429e872b08ae0f7201ec0ab0c6a143c07d402587020dfc5ea855717a607f40a5400f81260f8c1bf838100062d345f78b4117b60e0c0e982750b1600f41ce800f0dea011429e850103fa2f74580802517b620b45188f7512620d741c74025829630dc11e80250156039c3798b1318763b2c1ae838e808b0dfc1c08003169a2d042c5827503a60f8c049803d073a003c37a838300c20f145e980450a5101861bf838100062d345a0858b04ea074c1f18093007a0e7400786f507062f7426f805f89161cac022cbd5027a20b451883b4801f2f6c1e58bad008a026c1c18375105a017c29e8bdd1602003a02fc3cb17b60e0c7878030808b2f54022853d1afa2f72022cbd3078a2a446ae8b0901b100f6001837f07022d045a683750706074c2c582a305362f54009809b07c6003c583403197b628c47ba8f2c80270dfc1c08003169a0a6c5ea82a317b60e0c37a8a311eea2e1449e400f97b60f2c5188f75001e04a4792835e801f279c4f28aec8007162c5f5829f000601843358bd505462f6c1c1815314623dd4101835d0c6a2e144ed4003960e001c13a801300be0e040078429000601142c58beb053e0184018866b17aa0a8c3898bdb0706074c01e8a19142e194450a8a0f0dea03b406d806d0a820834687868f1392271c37980bb014a3d1a036c00704ea004c02f8381001e10a40018045007a286450b858b17d6018432880ed1626178c1c1866b17aa1bd466f82a317b6074c787806d027604ac761871b05ce11bc503406d83a6162c3358bd50702004c007805f08522f6c787868f00c2162c00382750026017c1c0800f0852000c022803d0ca21bd45f5829f0cd62f543898383029217a449e8c60808b21a44338bdd0a7a01140978562807b162c5f5829f0026017c03080310cd62f5415181d3114221341c0800f08522f6c1ba8383146201b479289b88063000c03083810026003c02f84290b16001c5f5829f0cd62f54151838304ea0ffc4508651006225745ee853d008a04bc2b08443160e1892018cbdb12522434484890f09ea27242ce40038702004c007805f0852074c2c580770926000c0308beb0cd62f5415082930e262f6c018800300c2074c0098381001e017c21481270426162c5f5829f0cd62f543898bdb06ea0e0c13a886715fe00f429e8f0f00f2318201ec0610702004c007805f0852162c57f837510ce074c093821317d60a7c3358bd505461c4c5ed838304ea00f4787854100de162c3358bd50702004c007805f0852084c38987fd0ef22b6c0388ed880df01bc372885102c2294a037c8670206000c5ed835d00de09246878adb01bd00f600182130cd62f5413a807918c100c65ee853d025e36bc3958f0f08aa00f42238b070ffa1fec1d78a1d07ee00c203ccbdb06ba01bc49e89db15b61bd431a86510b6501de001858b0cd62f543898bdb00761dec01e816717b900f603083810026003c02f8429000e162c3358bd517d60a8c5ed837507060dfc0e9812f1b5e2bdc3798a5304960434094803d10ee0cec50c83ca80c3074c009805f0b162fac14f866b00c21c4a03ac89518da178c589407183a617ac0a48dab0d1e04ec3e987e91ee101be5ed835d0c6e276c78785411336186c0274061914a0e04007842904262f545ed83831c4639cc35b8bdd0a7a36bc235852912c5017e2c5866b17aa) (ReplayFast.packedGroup 6 0x2d042c58bd107e6001c1c1837500a60c04450802b0c4e2724013810b0dea0e3c08b8c1b0ffe0942005c00103a600140088003002e01cc450802b0b161eac00a400380020024002837f07022d042c58bd1001a0fcc003838306ea22840158bdb03a6014c110801904be002c0018027003a007c2c5800103a60014004837f07022d04003800d0032097c1108bd107060dd40158bdb002632542c8801a80070ffc5e883f306ea00ac5ed800900a60c045ea8b850de220b4001800e803f108c2738032803b180c37686e70b060d742a8861f03f62f1c3918f4a803725fc5808541021d003e3d7800e80330004029822107fe0034004800506fe0e045a0858b17a20fcc003837517b600ac18082a3053e0a6c5ea8b850de2000c3d7800e802700ac5ed8bd11602398c0f9400f970a28dc626801e801b00141ba800100562f6c0e9800900a60c04008858b0fae085c6ce801717aa0a8c1ff822101822e143788003146e27aa003c001001200141bf8381168200ac0e98bd10b16001c00081d3005600245e8858b1c02085c0348d9c800f3c1402040058b1600040028009000e1b8402986110022005c0bf87d703a6017414f8bd11d462f6c44186f50022005c004805306022f442cb88a10056180c2f8891d0e4e2c047008ecb0e3a0d7436483411b9a07ea003c001114200ac5ed860303a600245e8858b000e2964782800f00263a8c63582a305362f54378800d0e861cec38d80190e69003600780010012001c782802b17a2004c6358b8f17b6254c002802f00a60c042c5859703a6003200cc9610d92368a009c00f000200240038f0517b6254c002802f00a60c045e8858b0b2e074c0158c83194e00363d7800c801f0004580802a801b018c5a88da6800f001c0008bdb12a60014017800900a60c045e8858b0b2e00ac005800d1c021ebc0098b0b161e003c52f8a5d130a369c17a82c4801f000401588a1001d004e000802b17a23804002800900a60c042c5859703a62f6c0878ecb16a2018a007cbad16022bd2006c0050002074c004858b042e36740338bd5054625ca005c001001200d2003c00100122f445ed81d30022005c0bf8d5d00b90016000800900a60c045e8858b0b2e074c015801117b60cdc0cd83db1cfa044414e8953002e32cc2b7897702fe017414f898d1312263c0358d990d6a2cdc3d740018002001c5ee88a11bc1000e08d8bd502ee18d408f4001801e00140038bdd0002219c0068b110006074c2c580190792286422d85db0ba6004c64b889d003615046198e55085a3cfc0058bd48037006c5ed40138002001c5ee8b1110ce162c001800d00320f2450c845b0ba62f6c4b780130a8219b417686cf03b5006e5ee8867162219b417686cf03f60d0430d88ba8033003c0038bdd0002219c500889f12de004c2a08bdd162219b417686cf0499004e00281d7000e2f7400181d30b1639546338c3f085a04f40058bd5198e17e448386aa801f0034000800717ba2c442c589190132227c76a4005914215cc0038bdd16a200040068b11000609d42c5800514720132002c867162200141e4400d97b6000c189800b17aa003401d81d70b16331c51888a50002001c5ee8b1103a61e0c2118867186615cc48088c3191224f2006c003000222940038bdd162209d4006808d0db2206406f80e500a100365ed81d70b16000c189800b17aa331c5188315114a00040038bdd1622074c3cf855f18d2084c75a854110ce003c2c581d300060c541898b41001a075c0058bd5198e28c4329813d0abe001c5ee88a50002219c4808bdb0e261e7c1098403127a01c41a0400f937213741a0400d80060c4c0058bd5000e3cfc5ee400b83961162000c3010006162c1f183d31b5a11040eb800717ba074c13a80010b16074c5ed8003000e2f740eb8f3f084635646d68953198e00c2000cbd504a6072c4dd8459000210b4005801900360dbc16080e10ab1002e6198bdb12a61bd44418241087a148c290813d122a32a44bb833b01561b9c4438a070a6e31ec70087e103fa012c5944007801a162c0058bd50006074c20c82d903ae331c4b18007086e17ac21f400780160034003858b0006074c20c82d917aa075c2c58cc71462000c7ba8bdb0076162c2b98129127a0b2c13c400797b60034001858b03a6106416c8007165a2cac4e940078006162c00381d3001a106416c800b17aa075c66382750026000c2c581d3001a106416c800b17aa1dec01d81d717f2003c1ef8e5d18c2322412b8920801f002c001858b000e074c00681d704ea106416c857317aa00ec3bd8bf9198e14f4630801d17aa00ec3bd8f75001d0076599809b00b23dd402780d08027086410e809b0ae62ccc4e489c5140e31841ae85e90e69003e4e28bd5021a39ec1ae400d8a7a000c0e9858b18b622846a0400b8a7a000c0e9858b0016000c29e818d0b16094c566400b98b622846a040058dfe0b9476a400386fe0e04001800b169a0e0c2c585ff11420014663800c800b002c1bf838100062d045a683b111422c1c5688bdb000e162c5ea82530fee1ff43ff8a731a160b142628bdd11da14f4122806513020e1c002886114320d2403a400d97b62f5c1ae88830de23b2427a808b01de2894516805a80170dfc1c080031682002c528817c80170dfc1c080031682002c29e8bdd1abd002e5ed858b12fe)) (q (ReplayFast.packedGroup 1 0x5c002837f07020dd41c18007001a002c004802b0f5e2f6c4418bd1146e2c046b98da90045002600080110006005c0e9800500e62f6c004837f0702) (ReplayFast.packedGroup 0 0x117b600ac003800b00121ebc0018a3f063d000e00080110006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x48800020a0000000a4004000000000080000084000000820000084000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x48800020a0000000a4004000000000080000084000000820000084000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x48800020a0000000a4004000000000080000084000000820000084000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 31, 53, 59, 86, 91, 115, 158, 170, 173, 175, 205, 207, 213, 231, 235, 238] 0x48800020a0000000a4004000000000080000084000000820000084000000 hsat ?_ (by rfl)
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 119 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 54) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 54 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
