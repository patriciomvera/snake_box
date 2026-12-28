import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1be35c4f85f)) (.fork (leaf 0x15a2444688b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xca15422843) (leaf 0x2023e440879)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1d22a452889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xdb5af24a)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x124e42274))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xbd5732e4)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x2023c460881)) (.fork (leaf 0x1622bc48831) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1e61d439853) (leaf 0xf45e1258)) (leaf 0x1ee3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1aa2d44a893) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1822f45d8ad) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x15e2ac5382f) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xe65c5388)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1de33c5786f)) (.fork (leaf 0x15629c51883) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xce19431823) (leaf 0x121812)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xba1540e815)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0x101dfc260)) (leaf 0x1ba36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 12 3 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(prev h 3 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(inc h 19 4 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(prev h 15 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(inc h 23 3 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e639c718c3)) (.fork (leaf 0x16224447889) (leaf 0x11161b434))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1de39c578a7)) (.fork (leaf 0x1f62ec598ab) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ea3545a875)) (.fork (leaf 0x1da2b45282d) (leaf 0x144681286))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe0dba24c)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13c848))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xc4d82302)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2402803004003004)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0xfbdf03de)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1de39c638a7)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x138840))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xb4561234)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1161fb)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0xecdd2254)) (leaf 0x1b23544a855)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ee3cc69873)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x123896)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x14624c41803) (leaf 0x107607262)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 13 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 5 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 21 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 1 2 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 17 3 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 24 7 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x202384688a1)) (.fork (leaf 0x19e2bc4888f) (leaf 0x134838))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1be35c4f897)) (.fork (leaf 0x17a2ec5583b) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x15e2b45582b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xdd5b3364)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1be2844f897) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xc157b2f4)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x5b036)) (.fork (leaf 0x1e22c456831) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xf85e925a)) (leaf 0x3d86f0d81ae3484b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1de3a4738a7)) (.fork (leaf 0x16e27c4c897) (leaf 0x118e2a452))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1ee3cc738e3)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1de2bc5388f) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x1298a2)) (leaf 0x1ea354698c5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13666527e))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x122894)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x14227c1081f)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1021fc3b85f) (leaf 0x103e003fe)) (leaf 0x1f636c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(prev h 12 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 4 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 20 5 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 63 [64, 59, 47] (by decide)),(prev h 23 7 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ea394718c5)) (.fork (leaf 0x340580a012223846010) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1622bc5388f) (leaf 0x146685508))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xe3dc024e)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1822844f891) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x10115f) (leaf 0xc8589310)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x12222408809)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14b866))) (.fork (.fork (leaf 0xf21dc33837) (leaf 0xff5f725e)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1722844c889) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xb8569236)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14785e))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0xf05d9256)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16e2bc53827) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xd219422825) (leaf 0x124898)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xde1ac2784b)) (.fork (leaf 0x1722dc5a839) (leaf 0x150870))) (.fork (.fork (leaf 0x1922a444809) (leaf 0x109e0c416)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 14 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(bitC h 46 0 0 (by decide)),(prev h 6 7 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 22 5 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 2 3 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 18 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(prev h 25 5 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2023846e8d9)) (.fork (leaf 0x19a2b44680d) (leaf 0x10de14266))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1f22e45a839) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x142854))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xdc5b1360)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1f23a473869)) (.fork (leaf 0x11519b) (leaf 0x125e44486))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xbf57723a)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x87)) (.fork (leaf 0x1822c456891) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x12d82a)) (leaf 0x1ee35c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1de3a4738e3)) (.fork (leaf 0x111195) (leaf 0x117e2844e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1ee3cc6b8d3)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x2023e4748b9)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1458da))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xe75c738c)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xce595242)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x102dfe3fa)) (leaf 0x1b634c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 12 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 4 3 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 15 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 8 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 23 5 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1d2394718a5)) (.fork (leaf 0x1a224446889) (leaf 0x1358ba))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1f62ec5589b) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x145683504))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xe2dbe24e)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1da3946686d)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xc6d8623e)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x11620c05803)) (.fork (leaf 0x1e62d459893) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x12f82e)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1b22644b889) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xb6565234)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023f47a8ed)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0xee5d53a8)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f63cc59873)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xd5da4246)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xea1942a845)) (.fork (leaf 0x1822e45b8b5) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x15224444809) (leaf 0x108e0a264)) (leaf 0x1c237c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 14 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 6 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 1 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(prev h 17 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 10 6 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 25 3 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ce394718a3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x110619430))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1762bc5588b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xdf5b736c)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1f23a472869)) (.fork (leaf 0x13e26c4b81f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xc357f23c)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x73066)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xf21d439865) (leaf 0xfadee25c)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ee39c71867)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xb255d2b8)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1de2fc5782f) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xeadce252)) (leaf 0x1ba3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xd1d9c336)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x16e29c4b837) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x105e04262)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 13 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 5 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 21 3 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 0 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 16 6 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 9 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 24 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d239462865)) (.fork (leaf 0x16625c49883) (leaf 0x11562326a))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1be35c678c7)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1de2c45788f) (leaf 0x148689288))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x128820)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1c22844f821) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xca58d240)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17a2e45a8b3) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1ee1dc39867) (leaf 0x1005f925e)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d239c728c9)) (.fork (leaf 0x17627c4d893) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xba56d236)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023fc78881)) (.fork (leaf 0x1622bc54831) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x108a0f) (leaf 0xf25dd256)) (leaf 0x1ee37c6c8d7)))) (.fork (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1722a453889) (leaf 0x141852))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xd95ab248)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xea1cc32863)) (.fork (leaf 0x1f22e45b899) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x15623c45883) (leaf 0x10ae0e41a)) (leaf 0x1fe37c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 7 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 90 [89, 92, 94] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 123] (by decide)),(inc h 22 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 2 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 18 7 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 11 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(prev h 25 7 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x116a2b)) (.fork (leaf 0x19a2b44688b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xca15424845) (leaf 0x2023fc4087f)) (.fork (leaf 0x1f22e45a899) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1d22c454889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xdbdb035e)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x125643484))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x11d80a)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x85)) (.fork (leaf 0x1822c4568a9) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0xf55e3258)) (leaf 0x1ee35c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11762744c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1de2fc578ab) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xe6dc638a)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x2023c4778d1)) (.fork (leaf 0x1c62cc51883) (leaf 0x133e604be))) (.fork (.fork (leaf 0xd619431843) (leaf 0xcd593242)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x13e25c0f817)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x1025fd3f8)) (leaf 0x1be36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(conC h 10 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 12 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 19 6 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 15 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 8 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(prev h 23 4 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ce38c51863)) (.fork (leaf 0x14224446889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1622bc568ab)) (.fork (leaf 0x1f62ec5989b) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12789e)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x11f88e)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0xfcdf225c)) (leaf 0x1c23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ee39c63867)) (.fork (leaf 0x1422644b889) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xb5563234)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023f47d8dd)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0xeddd4254)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1408d0))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xd4da2246)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1722dc1c837)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x18628c41803) (leaf 0x132834)) (leaf 0x3b83f0700dd1b43504e05c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(inc h 21 7 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 1 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 17 5 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 10 4 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 25 0 (by decide))⟩,(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e639c728e3)) (.fork (leaf 0x19e27c4788b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x101147) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1762b45588b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xdedb624c)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x11e88c)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x6a054)) (.fork (leaf 0x16e2d4598a3) (leaf 0x159eac556))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xf95eb25a)) (leaf 0x3d86f0d81ae34863056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1de39c718a7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1378be))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xb155b2b4)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1de2bc5382f) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xe9dcc252)) (leaf 0x1aa34c4a855)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ea3cc71873)) (.fork (leaf 0x16a2b4548a5) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xd159b244)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x15a29416825)) (.fork (leaf 0x17e2dc4b837) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1021fc3783f) (leaf 0x1318b2)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 13 3 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 20 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 0 3 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 16 4 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 9 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ca38c62865)) (.fork (leaf 0x13625449883) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ba354668c5)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17e2c45788f) (leaf 0x1448d8))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xe45c124e)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e23bc678af)) (.fork (leaf 0x14227c48821) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x120890)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x15222414809)) (.fork (leaf 0x1e62ec598a3) (leaf 0x160eba296))) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0xffdf825e)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b22e44c889) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xb956b236)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1822c4578a9) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xf15db256)) (leaf 0x1b235c698c7)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15229c52889) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xd85a9248)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822e45b899) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x13623445883) (leaf 0x10a60d418)) (leaf 0x1fe37c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 14 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 22 6 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 2 5 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 18 5 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 11 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(prev h 25 6 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2023846c8d1)) (.fork (leaf 0x15e27c4888f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x102145) (leaf 0x1de33c5788f)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1762bc568ab) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xdcdb2362)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1d239c54869)) (.fork (leaf 0x14227c4d81f) (leaf 0x126645488))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xc05792f0)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x4f01e)) (.fork (leaf 0x1e22c456891) (leaf 0x149862))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0xf75e725a)) (leaf 0x3d86f0d81ae3184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d239c718a7)) (.fork (leaf 0x16e2644b893) (leaf 0x118629450))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1d239c728e3)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1de2fc578a7) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xe7dc838e)) (leaf 0x1ba35469895)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe619431823) (leaf 0xcf597242)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x104a07) (leaf 0x1035ff3fc)) (leaf 0x1f636c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 12 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(prev h 33 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 4 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 20 3 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 15 7 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 8 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(conC h 1 (by decide)),(prev h 23 6 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1da394718a5)) (.fork (leaf 0x1a228448889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1f62ec5583b) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x145e84506))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xe35bf24e)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1c22844f899) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xc758730c)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x14620c11803)) (.fork (leaf 0x1762dc59893) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xf21dc39867) (leaf 0xfedf625e)) (leaf 0x1f23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1722644a889) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11b806)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822c4578ad) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x12b826)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1e638c59873)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xd65a5348)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xda1ac2684b)) (.fork (leaf 0x1722dc5a899) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x15226444809) (leaf 0x10960b414)) (leaf 0x1c237c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 14 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 6 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 22 4 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 10 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(prev h 25 4 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e6394718c3)) (.fork (leaf 0x12223c46889) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1622b45588d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe05b924c)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1d239454869)) (.fork (leaf 0x1be27c4b81f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xc3d802fe)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2102202402803004)) (.fork (leaf 0x1762d4598a3) (leaf 0x14a864))) (.fork (.fork (leaf 0xfa1d439865) (leaf 0xfb5ef3dc)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ce38c63867)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xb355f2bc)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14685c))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x12a824)) (leaf 0x1b235462855)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f63dc79873)) (.fork (leaf 0x16a2b452825) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xd2d9e33a)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1622b41882d)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x14e86c))) (.fork (.fork (leaf 0x14622c41803) (leaf 0x106605262)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 13 6 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 5 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(prev h 21 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 0 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(prev h 9 7 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 24 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13683c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1de2c45782f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xe5dc4250)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1de39c6786f)) (.fork (leaf 0x1121a1) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xcb58f240)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x130830)) (leaf 0x1f63746d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1d239c72869)) (.fork (leaf 0x17627c4d88b) (leaf 0x13a844))) (.fork (.fork (leaf 0x102159) (leaf 0xbc5712e0)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023f478881)) (.fork (leaf 0x1822c457831) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12c8a8)) (leaf 0x1ee3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1622a452889) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x12581a)) (leaf 0x1de33c658c7))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0xee1cc33863)) (.fork (leaf 0x1822e45a899) (leaf 0x1518f2))) (.fork (.fork (leaf 0x19626c45883) (leaf 0x1338b6)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 15 3 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(bitC h 15 1 2 (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 7 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(prev h 3 4 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 103 [101, 99, 119] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fe37c6789f)) (.fork (leaf 0x19a2444688b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023f44087d)) (.fork (leaf 0x1722d454839) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1722c454889) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xdbdb024a)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e23a473869)) (.fork (leaf 0x1b62ec4d893) (leaf 0x125643274))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xbdd742e6)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x5)) (.fork (leaf 0x1e22c457831) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0xf4de2258)) (leaf 0x1be35c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x112a23)) (.fork (leaf 0x17e2bc5588f) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xe6dc6250)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x2023c4778e9)) (.fork (leaf 0x1c629c51883) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x121892)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17a2d452895) (leaf 0x14c868))) (.fork (.fork (leaf 0x108177) (leaf 0x1025fd260)) (leaf 0x1f637c6d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 12 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 3 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 19 5 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 15 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(bitC h 58 0 3 (by decide)),(inc h 23 4 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e639c718a3)) (.fork (leaf 0x1a224447889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1762cc5583b) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x144e82286))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x12781e)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x11f80e)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x640a813024043084)) (.fork (leaf 0x1762d459833) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0xfc5f13e0)) (leaf 0x1c23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1de39c53867)) (.fork (leaf 0x13225c4a889) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xb4d62234)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x2023f47d8ed)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xed5d3254)) (leaf 0x1ba3544a855)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16e2bc548a7) (leaf 0x140850))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xd45a1246)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xee1cc1b833)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x18624c41803) (leaf 0x10760740c)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(prev h 21 6 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 1 3 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 17 4 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 10 3 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(prev h 24 7 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x15e27c4788b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1f62f45d89b) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1762b4558a3) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x12689c)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e23a472869)) (.fork (leaf 0x1be2844f81f) (leaf 0x13b846))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x11e80c)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x5d03a)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xf8dea25a)) (leaf 0x3786c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1de3a473867)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13783e))) (.fork (.fork (leaf 0xba15429845) (leaf 0xb0d5a2b2)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x15e29c4782f) (leaf 0x14c691520))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0xe95cb252)) (leaf 0x1aa34c62895)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f63d479873)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xd0d9a244)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xda19416825)) (.fork (leaf 0x1722dc4b837) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1021fc3b83f) (leaf 0x131832)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 20 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(prev h 0 2 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 16 3 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 9 3 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ca38c628a5)) (.fork (leaf 0x12e25449883) (leaf 0x114621440))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1de2c4578a7) (leaf 0x144858))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xe3dc037e)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e23bc738af)) (.fork (leaf 0x1c22844f891) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x10c15f) (leaf 0x120810)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1322240c809)) (.fork (leaf 0x1e62dc59893) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0xff5f73ec)) (leaf 0x1f23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1b22844c889) (leaf 0x12163b272))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xb8d6a236)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1622bc56831) (leaf 0x1478de))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0xf0dda256)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xd7da8248)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1822e45b8a9) (leaf 0x1508f0))) (.fork (.fork (leaf 0x11e23445883) (leaf 0x10a60d264)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 14 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(pinD h 7 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(prev h 22 5 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 2 4 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 18 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 11 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 25 6 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2023846e8a1)) (.fork (leaf 0x19e2444788b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17e2f45d89b) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xdcdb224a)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1d239c64869)) (.fork (leaf 0x14227c4d897) (leaf 0x126645274))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xbfd782ee)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x4e01c)) (.fork (leaf 0x1822c456831) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x12d8aa)) (leaf 0x3d86f0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1d239c718c7)) (.fork (leaf 0x13e2644b893) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1f63cc6d8d3)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x2023e46c8b9)) (.fork (leaf 0x17e2bc5388f) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xe7dc8250)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x16a2a4528a3) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe619431843) (leaf 0xced96242)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xba16c0e81b)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x102a03) (leaf 0x1035ff260)) (leaf 0x1f636c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 12 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 4 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 15 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 8 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(conC h 0 (by decide)),(inc h 23 6 (by decide))⟩,(up h 109 [101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d239471865)) (.fork (leaf 0x16228448889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1762ac4d83b) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x145e84286))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xe2dbe37a)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1da3945686d)) (.fork (leaf 0x1822844f899) (leaf 0x12d653278))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xc758723e)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x12620c09803)) (.fork (leaf 0x1762dc598a3) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0xfe5f525e)) (leaf 0x1f23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1422644a889) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb6d66234)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1622bc568a9) (leaf 0x150699530))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0xeedd63aa)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e638c69873)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xd5da4346)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xde19c27847)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x19224444809) (leaf 0x10960b264)) (leaf 0x1c237c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 14 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 6 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 22 3 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 1 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 45 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(prev h 17 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 10 6 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(inc h 25 4 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ce39471863)) (.fork (leaf 0x19e2bc4780f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1da394568a5)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1762bc5582b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xdfdb824c)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1d239464869)) (.fork (leaf 0x17e27c4b81f) (leaf 0x12964b276))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xc357f2fc)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x79072)) (.fork (leaf 0x16e2d459833) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xf21d439855) (leaf 0xfb5ef25c)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xea15429815) (leaf 0xb2d5e2ba)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14d693524))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xeb5cf252)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xd259d338)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x12622c41803) (leaf 0x105e04406)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 13 5 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 5 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 21 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(prev h 0 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 16 7 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 9 6 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(prev h 24 4 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ea39462865)) (.fork (leaf 0x1a626c49883) (leaf 0x115623444))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1de39c678c7)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1622bc4782f) (leaf 0x148689510))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x1288a0)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1de39c678af)) (.fork (leaf 0x3403805089e13826048020) (leaf 0x13e84c))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xcad8e240)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xba1340e80d)) (.fork (leaf 0x1ea2d459895) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x1005f93f0)) (leaf 0x1be3746d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1d239c728a9)) (.fork (leaf 0x1b627c4d893) (leaf 0x12363f272))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xbbd702de)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x2023fc60881)) (.fork (leaf 0x1822c457891) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1021c437869) (leaf 0x12c828)) (leaf 0x1be3646b897)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1d22a453889) (leaf 0x1418d2))) (.fork (.fork (leaf 0xda19422825) (leaf 0xd9dac248)) (leaf 0x1de344678c7))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xde1ac33863)) (.fork (leaf 0x1822e45a8a9) (leaf 0x151872))) (.fork (.fork (leaf 0x15626c45883) (leaf 0x133836)) (leaf 0x1fe37c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 80 [79, 78, 76, 72, 112, 16] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 7 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(prev h 22 7 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(prev h 3 3 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 11 7 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2023846f8d9)) (.fork (leaf 0x19a2b44888d) (leaf 0x10d613424))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1da3345688d)) (.fork (leaf 0x1722d44c839) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1d22e454889) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xdc5b124a)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3343685d09e13826c4901a) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x11d88a)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x7)) (.fork (leaf 0x1e22c4568a9) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0xf5de4258)) (leaf 0x1ae34c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x2023e4748d9)) (.fork (leaf 0x15e2ac4782f) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xe75c7250)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x2023c4748d1)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13466127c))) (.fork (.fork (leaf 0xd619431823) (leaf 0xcdd94242)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x4207c0e81b)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x102dfe260)) (leaf 0x1f636c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 12 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 77 [78, 79, 73, 93, 109, 13] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(inc h 19 7 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 15 6 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 8 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 23 5 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d2394718c5)) (.fork (leaf 0x16224446889) (leaf 0x13583a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1762cc4d83b) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x145683286))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe25bd24e)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1da394668ad)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x12c651278))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xc658523e)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16a2cc51833) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xf21d432855) (leaf 0xfcdf23e2)) (leaf 0x1f23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1722644b889) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb5d64234)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023f47d8bd)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0xee5d5254)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xd55a3246)) (leaf 0x1da3746688d))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x20230440841)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x14f86e))) (.fork (.fork (leaf 0x13224444809) (leaf 0x1328b4)) (leaf 0x1151dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 14 3 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 6 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(prev h 21 7 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 1 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 17 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 10 5 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 25 1 (by decide))⟩,(bitC h 45 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ce394718c3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x110619268))) (.fork (.fork (leaf 0x107147) (leaf 0x1f636c5d89b)) (.fork (leaf 0x17e2ec5589b) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1762bc558a3) (leaf 0x14267d284))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0xdf5b724c)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1be27c4d897) (leaf 0x128649276))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xc2d7e23c)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x72064)) (.fork (leaf 0x16e2d459893) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12e82c)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1de39c71867)) (.fork (leaf 0x16e27c4b893) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xb1d5c2b6)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xea5cd252)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xd1d9c244)) (leaf 0x1ba3346588d))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xee19c1b827)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1021fc2f83f) (leaf 0x105603262)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(inc h 13 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 5 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 0 4 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 16 5 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 9 5 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 63 [64, 47, 31] (by decide)),(inc h 24 3 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1da3a472865)) (.fork (leaf 0x13625c49883) (leaf 0x114e22442))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1da394668c5)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1de2fc588af) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xe45c1380)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1822844f821) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xc9d8c240)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x19222424809)) (.fork (leaf 0x1e62ec59893) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xee1cc33837) (leaf 0xffdf83ee)) (leaf 0x1f23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xb9d6c236)) (leaf 0x2023045c8a1))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1e22c4578a9) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x10416f) (leaf 0xf1ddc256)) (leaf 0x1ee3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1622a453889) (leaf 0x13be704de))) (.fork (.fork (leaf 0xea1b432825) (leaf 0xd8daa248)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x20238440861)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x13623c45883) (leaf 0x10ae0e264)) (leaf 0x1be36c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 14 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 7 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(prev h 22 6 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 2 6 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(bitC h 54 0 1 (by decide)),(inc h 18 6 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(inc h 11 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(inc h 25 7 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2023846c8a1)) (.fork (leaf 0x19e27c4888f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x103145) (leaf 0x1ea3545a895)) (.fork (leaf 0x1f62f45d8ab) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x15e2b45588b) (leaf 0x14167b284))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xdd5b324a)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e23a4728c9)) (.fork (leaf 0x14227c4b88f) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xc0d7a2f2)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x5a034)) (.fork (leaf 0x1622b448831) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0xf7de825a)) (leaf 0x3d86c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1d239c71867)) (.fork (leaf 0x1ae2644b893) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1ea3cc728e3)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1fa3ec798db)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xda1ac2582b) (leaf 0x129822)) (leaf 0x1ba35469855)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f63d4798e3)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13f84e))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x122814)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x103e00260)) (leaf 0x1b632c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 93 [94, 85, 125] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 12 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 4 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 20 4 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 21] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 23 7 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1da39471865)) (.fork (leaf 0x1a22c448889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x146685286))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xe35bf37c)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1da3345686d)) (.fork (leaf 0x14227c4c821) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xc7d8830e)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x18620c21803)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xf21dc39837) (leaf 0xfedf63ea)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1b22644a889) (leaf 0x139842))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb7d68236)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1622bc56891) (leaf 0x150e9a532))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x12b8a6)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x124818)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xbe16c2784b)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x19226444809) (leaf 0x109e0c264)) (leaf 0x1be36c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 14 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(prev h 6 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(prev h 22 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 45 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 25 5 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e6394718a3)) (.fork (leaf 0x14224447889) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd212423809) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ea3945a875)) (.fork (leaf 0x1622b45282d) (leaf 0x143856))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe05b9370)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xc4581300)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x610a212422843084)) (.fork (leaf 0x1762d459893) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0xfbdf025c)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1ce38c53867)) (.fork (leaf 0x1ae27c4b817) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x11a804)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3f43f87e0fb1d43685d07a)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1468dc))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x12a8a4)) (leaf 0x1ea3646a855)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ca2d452825) (leaf 0x13866927e))) (.fork (.fork (leaf 0xd219431845) (leaf 0x123816)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1622bc1882f)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x18622c41803) (leaf 0x106e06262)) (leaf 0x1c23746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 13 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 5 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 21 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(low h 125 [126, 127, 117, 109, 93, 61] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 24 6 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16a2644a893) (leaf 0x1368bc))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1a233c668cb)) (.fork (leaf 0x1822f45d8b5) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1de2bc558a7) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xe65c5250)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1fe3bc678af)) (.fork (leaf 0x14e29451883) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xce19431843) (leaf 0xcbd9031e)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17a2e45a895) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x1308b0)) (leaf 0x1f63746d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xbcd722e2)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2023e478881)) (.fork (leaf 0x1e22c457891) (leaf 0x148860))) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0xf3de0258)) (leaf 0x1b235c63897)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1722a452889) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x12589a)) (leaf 0x1de33c6388f))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023c440871)) (.fork (leaf 0x1822e45a839) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10c611266)) (leaf 0x1be35c6785f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 15 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 7 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(prev h 3 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(inc h 19 3 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 26 3 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x121e4cc844d07ad11d60e0899288e71d2417943c986860f2202ec05d132111c616483d6888b0bdc22486a30e11014e0298445132911be203856f0a590a2e3c5828b0f2111b618a85a5099e131a235c10d063911a62c28589086d119e275855c88cb1e4c51e879088c724c4396878a88c3253c48288ad12d911762fd844888b7192432589a688af1c1451d870888ab242c487826688a323dc52588f2889b208441182f288931c5438782f6888f101c38a86f287771e4c3c88a3d0776266415e839687770eec4c844378f3610da21dc7db0faa269a124c24904960bba21cc2930eda10de3cf82f6886b26441db843380b6066a217c4eb1046131a216c56714421582215c0d101a60bd20d2c72b0e5e0bca0d0c991034a275c0d04293932a1da4149876c874b0e942e34429848208f41774427809a029a122c247048a0bba212ce371c8d0e4e1c98c7a88470e4c63c4421872631da20fc39318e910761c98c72817f02fc5c3440d817e2e121fec0bf17050fee05f8b8087f302fc5bf437b86f62de21fbc37b16ed0fd61bd8b7487e70dec5b943f186f62dc21bfc37f16b50fbe1bf8b5887db0dfc5ab43eb86fe2d521f4c37f16a50f9e1e18af887cb0f0c57b43e387862bd21f0c3c315e50f7e1c78ad6872b0e5456343dd872a2b121d1c3a315710f1e1d18ab687132aa41e3838915350f6e1e38a968427261c10943d7933224c4357886687ab159c506856487a713942b243d18ad6135429543c5896212cc4d343b9819226321c9cc6f000231c21c8cb5d09ba2d7a013c98d018a009c065438d809a011a1bfcb4f062a2d421bdcb6d16de043e2798991021e26621bccb5d13aa2d7a1a9cb890a222e2a05fcb7b06322df205acb23016a2c92005c00b166a2c8c592835300160f041e18b35017e2ba457c8b0b00162cdc5898b1c86a72bf44e78afe817f2c945918adf138a2b82005c3d1017e0f0c57d83c115da0ee456e8395159a0dec1bc837f071a0e441a9800b1c8a390c52e400b801629aa1a9c35314f10e461c88a82871b0e34548437f86fe2a821bcc37915610dee1c98abe817f0f0c1e0838f072a0e8c5878b1115fa2bfc57c8ae915d62b7c5708ad9158e2ae405f838906f62a6454d8a951512054454340bf95522a8c55280bf07890f465898b20878f0f1c5428301150d0f1e1bd8a88878b12544c643c395de0c5c57843c1871e0ee456d438f87820f0c1c7838906f62aac5568aa515322a6c54a8a89024a2a1a1e1c3a315750f061ca8ac887730ee41d1839315790ee61ca8aca87472acc0018ab4872b2b041818ac287270de41c78aae86f30dfc1bc8a9e86ff0e341bf8a8e871b0e441c68a8087230e441c98e431c82296a1c9c00b14d10e461a98a76871f0de41c48a9c86f30dfc1bc8a8c86ff0e341bf8a7e871b0e341c78e411c7e29621c7c00b14cd0e361a98a7487130de41bd8a8a86f30dfc1bc8a7c86ff0dfc1c48e3f1c7a295a1c4c00b14c90dfe1a98a7286f70de453d837b06fe38ec71c8a5286ff002c530437b86a629ba1bcc37906f638f471d8a5486f7002c531437994e20d4e4c38a6c8017260c52f40098012281400543498012280c005434380122804005433d801227fc005431f801227dc00540078012279c0054005800a26dc0034319800a26d40034317800a26cc0034003800a26c40034001800226bc0014315800226b40014303800226ac0014301800226a400142f7931226144d142f5930e260c4d042f3930a26244cf42ef9306261c4ce42e792ea002a171c94b00150b864a4800a8597251c00542b7918e002a15ac8c500150ace408800a8563203c00542af8d82001a150c6bf000d0a6e35e8006852f1aec00342938d72001a145c6b7000d0a1e35a800684fb1a0c001427b8d02000a139c67f0005098633e800284bf19d400542558ce2002a126c507000d08ee28280068457140c00342258a02001a111c4ff000d088627e8006843f13ec003421d89f2001a10dc4f7000d086627a8006842f12fc00141ff88ea001a0fec473000d07d6238800683e711bc00341e388da001a0eec46b000d074e2348006839b119c00341bd88ca001a0ddc463000d06e621d8002836710dc00141b1886a000a0ccc4330005065e2178006832b10ac00341918852001a0c6c427000d062e2118006830b1074003416387fa000a0b0c3fb0005055e1fb800282a30fd4001412587e6000a090c00707e2001208bc00707de001208ac00707da0012089c00707d60012088c00707d20012076c00707ce0012075c00307ca0002063c00307c60002061c00307c2000205dc00307be000205bc00307ba0002058c00307b60002048c3d7001102361ea800880f30f1c004407386f60022038c2b7001101be15a800880db088c002406b84420012034c21f0009019e10e800480cb086c002406384320012030c1ff0001017e08b800480ab0454002404f82260012022c0eb0001010e0398004808301bc002403d80da001201dc069000900e60338004806f018c0024035808a0002019c041000100c601e8004805f00dc002402d806a0012013c031000900860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e0028017000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2652218c00308611bb618f8812860b0c144cb46e1862a03ba134c269132909be137899485730c7c15c426d84da2652284c3190a111afe1818046815f02bc4c540a7814e262a054c0a9131502b6056898a8c770c344cb43098612265a183c307132d0c2e1858996864f0c9c4cc4325864a2662191c3231331046618c811886fb0cf41be403f800600fa263c315098d067e0cf8990833b06744c841a38346264231cc843132d18d642289968c630d244b645c78c72264a2d9c5c7131d129e41e8996818b03144c641c7838e264a0e4c1c9132510f6181843c893f127c4c644a3894e2632250c4a113190fb631d899287c7128c4c643d98c6a264a1d1c63113250ce600483d886670ccc19c89a480ff0fb403f8b43168a2cec59c8b13131603645918b29162e0e8c57e808b15fd01fe1f18b230d7e262c5898b1707462bf403f8afe892307a40e542319a6616cc69a422d932618cc5148636812708b411882ee811f024c04782ee88c71abc2314489977a15cc5df43ff8912265a018c2c705dd00b6018802d0921032e065898c86030c04364841707fd0f4e2b583d28dab1ec43db89a68d031a0455343e387c62cb2279c4f31c191b062798e0a8d7f0f8c59746718ce22b4a333c66715c51af64ca86990fc61da235dc995053e1ae634c87708d6f0d7c1b882bb06a91ad669987a11a691ace2c0817305ee1a8600282f48d3f31540f68c528d3b30846028bfc8d17338c38b8ce4814b262c05389c701491a2632f86308d0b120431846838c8618ca1b8c8bd06e22662331c10d064919661248396840f081c4ca43e59322068c0cd8325007217aa1efc2d306de0dfa1e1c70908ae1ac419143c18892196417b438f920a24044d3437f93da0d521bdc79d0f32269a101c99704060cb418441ed8cc6264c0f6899086f3264c0e881c28643060c0c082ee817f09d43d08994816b0c844cc40b386020ffa04dc7370e660bca005c3790d0602fc1bd839516d60dfc1f283df00160e3c1e083c316962ce45a68afd162602cc57e8b39159e026c4c540b395ae2bac05a8aff15fa2cec59c8adf15c202cc245898c816b2be45738af7161a2c7405a8b3087bf0f7c5838b1316350f9658983e5163a2ccc0058b4c8d070d4c5ca4379974e2e943418379172d1a0e1ca8b6707ee10341f7c35317250e561f7868307c62ccc1ca83e5163d1a0e5a483e3165a2c8c5928b471676274459c43e3872a2c4c58d43a387122c0a1cac38907be2c221c4c3e30d061a141ca83a30d020e22342c67115a91a0e3338ae48d032a8c20d8aa48cff31840038c628cfb32840028ca28cf71b2c65746778cee26346b882ad1ae519de6b888011ae519d633a89971bbe22a46ee46759bba0d846ef44f389e638242f88e0689e7265c27946739c4e0d2471443e79c5e002471843e587be2c341f3866707822ba21efc3e50ce619c41ef46738cce2b9a338cacf131e2b44029898a8cdf324c3588c948337066c4c8466b931e2424334c4db0b8d199e56f805d15c1197618b82f48cb713942b146598d261bda32ac7e10fbe269a327c98f09b6263c484864d0b9919062e6898e8c53136c2e646238e360bda310c98f043a08642e44221931e065c17b82210456172230bc5610bf2065c17b4611931a074c0fe84a08bfb17dc2fe84c48b8b17144c745f98aba086c2b045f78c02181422445f59822304c304898e8be7197c24f45f1923e263a0e0c99302ea04dc0f481c08bdf042c0cd45ed80fa26322f5c32d0bd30cbc17a45e78102021417742d985b60b6417745e586b20d8c4d245e3900226320dec98d094606f424f45e18ed226522efc3a105860e5a2eec83f132d176e3ca84b30f1517666e1887d1b89175e3da87b905ed175607d84bc8ba727c41aa45c3932e0cbc07d830a835f30440d78c128b2316342c489a68b17162c2c889a688e71d2c23945bd8d9a0bca2dbc881134d13ce7038e0909e624344ca45b38f5e1ea417b45b189ae211a2d7c87f110a269a29fc7f90a7d16b65e18bd88b571fdc3e945a78f2a28443c740cd819a26322cdc9930a1a18ea2ccc7711329165e35788bb091d070e0e1899289a3144c26884c68a7f19b429f45959be20cf46f9459393c2070a259c1d30965163e6e18dc51116223417b45038d5e24c428140cf931a07dc0674583819e26322bec2f70d261dc2232c7f308c903264c689c30191117e4798a3311f1017602e845f131915a66838d1a8aa335fc18f8d808a93384c2a4454f931a07bc06444e989d238722a4c4e91c3509ae13589948a8721dc43a89a68a83142c275846c8a7f25544bb451d8cbe19bc2718990894b129450484a68413082434e89968a0f26644348a5110d9141611582230a4513be49884ee8a07137c3c545018d461e4a27fc59d098d13f6354879289f7383c1df8e1084d709ac4f4826c89f31434328856d0ac913de2b68571134d13d66e183311b8913ce70383ab1c1113c63858a0d0e1113be357878a89db1bbc51f86ec89d3385c1a18e1889bf1d1426f44e78c6a28cc31d41b983720bca271c99302f211d226fc74305e513163888713134d130e2928a250a451306492892d134d12fe3548700897b0c244f4830a89771e4c524878c89670abc17b44b19822069c6094491821a0dbc0b2448f8e0628fc38044898d32241c41f41c5838a264a21cc4391329) (ReplayFast.packedGroup 6 0x1c0438282870c2d214628a851305e5213620280b2857f0b0415f82ee908b0bdc22486a50e15210e4cb86350c721a5426c82f6852f18e414b85dc9033205c40c82f290831a3c393483f932a110c2e581ff0df520f609886430a220fb241bc3ab074223d208ec089023920d60ba80ee906721e443d82f690630b2415d82cf132e2424478482d83da079c31b482b875623c2018c2c5006120a60bf817d05dd209e08386e0904b059c0b482f490370b342f8c3a1072d04760f381d1023a072a1d5c5f10756265a409c47908790a9615287e313292046119823505dd203e40e881f05e5203640e87b58d521c9a325c9930a1a190c2e344618fba0d24325846087eb262c05789c101510f863a787b5183a1d4c1c98c3107c219ec3dc8c0907ea33143ad87c7183e19fc67787670ad230d46818d1507d60fec6638cdb19e2341468b87db1a5a1fa46a087f11aaa1fe421088091b3213a46d4840d1b760f9c6e585490ce21dd2405c05101551dc66d08db4883f364c6b1841e8edf34e46a6476d883a34a23b5cd0f1a511da66878d228ecf33a467f475b997e334a33fccbf19b10fd633f83f48cf719fc33d4753982e30b23a8cc17186513fe27f8c008e9f2fac600474d97d6301a1fcc3f917b10d4e1a98bb28d672e6c5d9468386a62eb2340cb9b175919be33787711a7519be20e876f1a49107620e876d1a2110761f9876b1a010fce1ee876919d50f761ee876719a90f7633783dd07e61074642466f8cde33021eec67507ba1d6c62246758ce61d4c61746738b2a1d4460c459589fe1d3c60144ff89fe1d345f644ff87f21a045ed43f987e20fe45e243f186a60fc45d7438d86060044122838c86a70fa41a98b9c810304c44c981350d05011e1818081009a05dc02344d18af205c435943cd8a2e206418a84eb09a613fa1e5c315103e16d426843c78c960d243f088ad123625b21bbc3cd06ed08361e5820c87130e2459483c70cea2d021f4c38907d219cc59544f38b2a13ca33bc67709e51dde2ca8776901319dc3bb48079b823742402cdbf1ba120066e08dce8ff336fc6e747f59b3636ba3f8cd9b1b591fa66ac84228fcf34c46a347e59a5e351a3edcd311a891f566978d448f97341c68e47c799be33d23decce119e91eee6708cf68f730ff4665475f8ebe332a1c9cc3907251ede61d83928f6b303461147b1981e30923d1cbe117ed0f6e1ed8bd08f430f6c5e7400b979e002c5dc43898f420e2458247a196022c621f3ce2107cd1e1670f83e6881b388471243f79c3e389203fc07f176d0fbe03f8bb487b701fc0058bba872b0f6c5cf407f8f0a0fbc20683f700fe0e545b4478587b62e8a3c1c3db17410f9e71183e689d3385427444f39c0a13ca3bbce0309e51b0670086c08eeb37fc36045959bb6165233bcdd90b2919c66eb86708ccf375433344239ada108a210cd69084115466b385510cee35e22a8c5511b0d1dc6690876f9a1a1db667e876b99ce1da666887678cde32f21fecc8f07f91d7e64883fc87f7322c1fd43f599120fd233ecc8707e919ee64183f28cdf107433d867d190219bc64b467d8cfa329233dc67b19610e4e627839287d7312c1f543e198920f8234fcc4707c119fe62183dc883b1d6c20e867f18821a7c62b467f8cfe31923adcc2b0ea730543a8cbff0e9f2fa43a6cbd70d032f041fccbab07e30d4c5cc43e9967e0f1a1a9c67506a60fe41f88b61167a0fa21a9c353171919d6593867396022c5216aca9505a9109654982d487cf10941f386731c590f9e1f38e34884b109433a86731c5519d61f38e328b2b16546f786751bc916562ca8df88ce319c46f686751bc519c62ca8df68ccf199c6f586751bc1199e2ca8df48847108c33b8d7c884715446c54421884219dc6bd44218aa2362220fc41f0cee35da20fc5511b090ff61fe841f0cde327a20fc67d19590ff633d8cb887f70fec1fe866f19390ff633e8caa87f719ec65b43f587ea0fec3378c9a87f719f465443f58cf632d21f9c3f307ea19bc64c43f58cfa329a1f9c67b19650e4e1c983f30d3e317a1f9c67f18d90fae21183eb0d3e31721f5c67f18d50f8621083e10d3e316a1f0c67f18d10f7620f83dd0d3e31621eec67f18cd0f6e1ed83fd00fe2d941fa43db86a62e421e3c3c707f60fcc1f58b62878f0d4c5c742d587c2199c33883dd078e0f6c34042c985aa2664164881b132d1aee6f383711bd11a1e40f84d30b4a131a077c315025a041c077468580021b44355868686f3264c09383788cb70a6435d45e38ad6196a186c9930cbe1a12103c909132e243c485820706190ab63a682ad0bc51d363dd82908e930c5416080f501dd01de181807700b6011a302c09502ea07a409b81ca8bab265c19785d48a7f0c54095810901dd0026004853e8b9f24c44cc893708d62642238c2bb08e110be18a842e8b9b263c2e78a0f0b9911de22183170c0a1edc23b47378cda002445f880312ed032606480cc897b12f44cb454190461502273c4e7132501d618b8074863b0c744cc45cb8b96263a2e4c5c9131d1cce2e7898e8cf3001c33c426784ce2652393c0010d0d0cf619e88c88e4b21044cb472390d22662390c87113310d0e1a1894c8d870014361471b90ce26621e7c349079d02ae055898a8c6f18dc4c946338c66264a381c31708ed1bfe3b789948dfb1dac4ca46fb8eda))) (q (ReplayFast.packedGroup 6 0xbe117802e81231c544574049932a265c45384db0d321af41ff86ef08821014407402f932602244b38991122a2ea41bc848900161ffc5cb8d1f0d76374c16a8afd1b1a2f546a48cfb1852333c13f82271aba32ec34581e3005e075c61f898f17ca0e443d1839507de2ec45e58bc717be2f745f98bef18161a743d88c350f6e0fac3af87c70092242448583ab1b3e265468589490ad20fec6638cdb19e2341468b8d2b0fce1fa43f88091132602240e089cd102102464c684190b2e266427d83bb0a2211d404889cf1bf6252c6d48d99084235546a08d331a6a01bc13b81cf06ce0d5c1aa43bb921626544a48d0b1212367c48083ab120a0e4461f8b97139612245d4839517622f1c5ee8bef07de2f2c5ef8bf300161e8c4c68b230832261c2cb88550d0226646d985ad09f613d43a683bb01da15bc38a84070c2e10c445f83c4877726343458ccf19f6111411886111356114c1dd8791182637ec4658bfd07c101264c9898f03ae022448a88710ffe0de4024850b0a22143c512847503d2263420c85971376266449484450892101c27887050d522304179835506060d8440885230216137437040499326263c0eb8089122a1ffc1bc89b7009204dc1a88811138a165c4cc88b9000615bc38a83d5021e271c1e148b98ffe271422289591365012648a899308ea07a44c684191376185c22288c10ade101c1aa83610a4d00be0f1827f1326022448a88710ffe070c0e381370a220d3c1a881e91022263420c8597005e263c4858049136a2652024c9990122242c1d58995079e0134023826b032601bc45c402f8ffe07a44c684190b2e26644d980490ad60f54087821d1332263c4c48053014e02ac35f802f0326015c4c24049888a1124001856f080e13c421883d50d6212d40878323015601242f549cf876e0e5a4e6c05b008d272e2b584d507a2281c2964929933207a44c684190122263c0ea81d704fe022426a89290b660874029855f11820d541b083570a4610240568071118a073c1d883250216063c35f8810938f17ac48dc057123527165068411083224344c6895992b2013403b49bb933e26ac4c449b78ad624a410e83d4936b063c02348b9918a0c920f1c99301121ffc1bc8997114e22e40eb84250986263c327866b080e101448481e30a72144423a81e9131a1064222824d136922e64cb8993011224541bc81c3038e04dc28881e9102222e4484898e9173263420c8303132e1ffc45c8997114e15ac26b83d50a52087c202880f0c7122e64d984451172263a4dac639101e06c40cc849e8a73075c261840712ee14ac2228539121926ce4c684190ffe267c4d58988936312ac26049af86ae269248ac99303ce24524d6c2a7039d26ae0e681f5094126a62b582f692231e2c488879503a60bda4d1c56d0ac126866de8807118e372c6e684f51b6236da4cfc1dd037612824cecdb71b8d0f261d383c893370ea41e74989931e172450c85ca930f2c4c1c449858bd60c9215bc2b7134d260e20480a6884b136c4c742d5884a102416a49819986335a4bfcdc3113a37124bec0ab005e029a0b6cbbd02da2efa4bdc45905e51926324837a92f3266405a89eb064925de4c781d712521354115852a92eb10643fe861712e71e7c229879092e336946db420b932a1a6c4c1820a92df2ef42c08bbe8baf34cc2eb8d3492db07fc0f186fa92d7263c26a86490c8125a6346872692cf264c4c8817502ee20424b2c17502ee0bba03ac05900e9258e3828a390e0d25862078704915f101c45788a092bf133c179495d843a09342834959932a10e421b8443146a1bf24a6cbbd0af22efa4a5c9991b6613d43fc8dbb1b96231a4a4cc7d041231fa4a3c931077e26624a2c42b0159250e6ae82a51abd250663e869b18fd231619588c4927b1e540e9878a92770a64152843892731a6442349379822180c60941cf83aa073c4d244c9881202a2263c4c9098d24d634986f705361662499c2f707821a4c497ca070de924ae20c898c8c53075c314898e9253263c0eb84d50c81038659d8b3901c2039c17a4923898e0bca490c2250c811e5e17b84370d461e5a48fcd2b1a81246e02486be922f35046aa4915826211d2488c6a30f2a0a6c38540a393260224051490f83d2138a486c44905ee1a8c38548eb8d2a1bca0c6c525031a14aa470ca190a4d23666d488cd9b76372a464c0bf05e9231e404867109d21dd41fb85490f09231619489a483e307c44d240a383d207040e38811014601da461c1e9131922f64f782909173264c1bc8407114e136c2b78529098614440eb81c2916f142c28782f291572fbc60248a18de228d43794897888210f244ac4190b2d1dce2218772911f10141794885886e0bdc351879490ff022414c82908afb1774112863483231a6437781910ded10e64ca8439086e110c2be46ff886e0bdc34986fe90ef049c2e9c35f0ba521d622c843c90e3264c0e781df038d0eae49083ab132921be2d981e30c8121b64cb883310851c764ca891d0d79188e321859a810f020c04382ee8c13182430186070e3918262ff86070c12180c31189a68e3b1c7417b486b85e62184059486982fe05f4408486789b22274253486382f2047231ec6430a1a18f2415c3a11055146e1b8836d0e010e8e28d81270745218628c851705e5216609182ee90ab22d42b885608c2f) (q (ReplayFast.packedGroup 6 0x24c447c4a578ffe1ff43f7898d012a0a4252ac7fd1319294e48588f4948f0b4416982ee948b16844784a43899e16ca017c72d126200ba520cd550841157620c855c947f28fc4cb409981320bba51fc83309b21c9251ec56f0ac506860f481a0898f13842634a3b82f2273a4dec0970d7d022e045898a819b263406589bd019928ce3f487f0946317644cc4a2394461ad44ca49bf931a032c4df8582945734f4512c9d51aa215422c5cbbd0b162efa4d4c56f1351288e69982791a6928866958917922e108250fc4f50b1e266211bc237199d27ce67189f319c91dbe3b7841e8b7b1b3c2de4a1d8fee286e20c8704943326343fb849e87570eac4c7497993320cbc0828978936b26340f480ca81cb26d44c540df918a037c07285ea9427301460d43e993162c4c1f448d98ce21a6c46c44b1835e12c44d24075885601d218ec31d00d20c92199c0d501ae0ccc21549af86b626ba252c4a513190c062878300942330443018c1293c711344f14a0f9a82372c6aa8dbb0842282634d8da8914b19144528630940b26641b7831c90fb26641b78324867f0cfc43e89989407121424182f2940326541028268850f0a1c27849fd80ba1e2a4e0c993090a27f2134c99504de270413449fd817602c44fe8992805700ac064405380a6262a4ffc8a900060bd24fec64310a218ca4fdc5a1121623ea07cc0f9131e190c2d089f9921616ca4fbc02905e90c3e370830f061527d610e85628d5b1ab439349f1921223ea4f7c7ef0b2d270e4c881a31386067a4f6c9930b42190c11649eb91760f5a310c99705e6203c31041b98372263a4f4c50d0a55279e240898c93cb20544f1c93111f503de4c780f701ea16cc484899683731684335416382c609f40dc49e18d1633b24edc299048622f24d1c47b10e9251e4a3873f11e905ee0bd899082e7195c4d14171977a2efc0b8817305e9268620c83e29297035406b89a482030404370494380da0bd2463c65f0c790fa64c383e90d7a2c8a233c47d0a2a105442643bb9176119c1dd848e900f22d438989628d77201c35d89a0900f265c35d8dbd100e250c46348eb8d76252a460c6bb118d19de35d86768fd323043f4441f91d6230420f46678d76199a2a8c8c10aa11e0e1c887828cf7232c33d467d919619f2339c39105aa19cc61943fb91960fea3dcc8cb0f710fbe1c883ee872b0e441ca435385aa0e441a9407f872201fa20ec2d511960e4420e8d2287bb0e4446582d507b913fe1c882d509fd0fce16a839111960fcc67f468385aa0e44341467587220b5433a49d985aa0e443398c2c87f30e4416a83f887e30e4416a83f087d30e4416a83e8930f0e4416a89868f470f6c3d1476d8722232c16a876c90131aec40444f38d7613ca3bbc6bb0eed19c635d86708feb23ac3fa47f191d61fc2210c8c10841108e4608d5b084527564758d968d3723ac6cc42098d3608244ca41f9877a0dac15581f90671274608586e0825f265c17a85eb040a0c1a095c12b025e0bba344c6891325271e08681a2938b0aec4cc473b932a0bcc39d868d0bc126e609b813905dd26de34e8be517dd180e303860305ed26d605689b9015526ce35589688df71bf451a86fa8e771ce439d82f2805f241c0174985931a01f406549678a5a286c2934959883222ec380405380a6263a4a4c995053209aa2b3c65f0acd07264c9813103ce07224a1cdcb1b9a17646d98db69283370c4548dc49277264c0f4807b038d24d616a839107e212242d649338fde1f4a041c2ad01062042497c6c50d920bca45cc87d068226623d0c643131d0f6e1c887a1125e2ea449488b907b524be1f783da925305b45cb48eb9b1a0b246c743918722263a465c94112922652460c943131522e61ca807e8dff1bfc4ca408d93320c7405a808d118911fe23f8413109902164c5808503a2008c05348af83ae10942d948a9913a226c17b48678e0e17e4224475f90ce265a35ecb3b01b22ce2150c9970d2a1bdc15084a68c431a3c2ee459583620544179453988f611fc17944fb926a2652050c0a1013a099a143c29b050e1e52261c6af10e50f8645483e08957229c26d84c287c30d844cb42238b66088c2e543bb8d560bca1c4c399072d0de625684ab134d0d4622488eb05ed028e22489328093112417b86950ded00be40a88f28017264c017887f132a002c485898e801726444c98089005e089c1178967122a0a44051898d08321ff42cb899909f636cc5d483790912002c59182a512861a2c43f89950d6a250465d8ccf1a122e5c68f86bb1ba60b5457e8d8d17aa352467d8c2906a2075c0508c3f131e2f944dd8b1316720e4402487a307120fc41fc8595072a0fbc27a86b317922f2c5ee8bdf17ea2fbc605869d0e9a1ec461a87b7183a0fac3dc8c3107f61f1c34f8cc70ad219f466d87d5198633c43f48cd71a0a33b468b8d031a56344c6a08d271aaa34f42108d511b3215443fa8d970ff236ac6dd8dcb0ce213cc27483f70f0a152436086671b8e36dc6d28d9f114e109434c86bd0dde14e44068441080a0f821a8c227045e264c0448915014621c40e181c7026e14441a881eb1022263420c87fd0b2e2664152829d052a263c4dd8049118a0eec4c7856b07aa043c310832500a6064c35f43bb927611242b783bb07850f8628582f28777043c1ea427f925e1bda0f1c3710e09) (ReplayFast.packedGroup 6 0x2bbe66b8ae481c7038c06f4aed94560b52575cc3507d52ba66e1882f1b892b9e5e38ac289a313445df4ae599da2b1a568cad11b892b4e3f38d41146629045694a0f99e21f545608a331a2e1fe46958a0e95c716b45f8455d8cbe1572570c5ad0e9d1b0633385498d82152256fccc519ad2b765128cc31a7a335c56dcd2715b333b45638d128c6b241c31a4a0f941e230256bcc310cf92b562d68bf11809025e04b81ca8ceb19d433d4ad38ff22824466c8cd11812b461a5834d05e92b3e21b890d05ee112451c86930d852b366e18abd1b89135e2b584d70a51209e53282f3082a02ca0f2c1e5077117de0be882688bb17dc22e4acb8c86263a1ecca6507b128b6179881388b2204a1ecc65f0d1228b41ec4aa5853a26923b3c75b0ecd2a0634686ac92db263c221896d131129e63cf86fa89f713ec17b4669931e24743344a0b98222ad460949f5843e1c82493c1e9012a11d2490c7fd14f10fce31d830907560fca475c5ff134d232e49389a69117025448747b591161b0a34bcba90d061a5a348c6910f691fd655a82f48d2f12242d646358d3217822c0c9970d2e18d22bcc5790b020bda3bac22b13e91cc6348880c8e33304460d46bb852625b417b4389875e0e22337c70714161c2a15bc71905ed0ace15982b6883f1dd42a4439187320e744d242d59242108435d88eb150105ee3988aa502f61fd420f88cb05aa0e443378d4c926b05ec55289349593248447548c1924223023b3c7310ecd19ce552817b0ce51f2e39887ca8ad31cc42b44353954a0d4a20ec731154a05ec3fa841c89ff2a940bd84fe8d072a943414675954a05ec33a49d9954a05ec4ec43f9954a05ec1fc43f1954a0fc24c3caa5130d16b60bd85ac8f4705ec3d143db82f60f6c5f08bf88edb1cc40bd8aa50fea1db2274c92109d115264908548958f1cc46814ac582f62f7a561c17b17b92b063988d048bfb1abc390445d8bfa11742624abf81ea1b821f9c4dd0b6503fe07f86e080f30c1403c830887bb05ec3988aa507ba1d9c4f983f2823b259408e4abd905e0c5c4544abb8b3e188a55cc4d314b9291620c81bd0c2d1d463a8867c85fb242452242f985f20bf41334ab78e6a294a4f9c9f3199d248649089991c1e24fc70849219c1e0efc708473199f2248467c873119f524864ca824319f51a76605869c90570e841d5882b14a223d2126c24d12412ad60d68990904f03d4413417b97a605ec5ea49b797fa30244db48d99a82236243cca091b7510ee21d85988c6b265c43c863490b304a442c4ab38ea619ea558c0f509792abe20b87068d4b1a943834aad982206ac6094a13835a2f946098bef14252aae0f4812703a201ec0e54aa996762ce425c84b7134d2a9e552898d164a1af41f843e987d22a9657e808b15fd168e5f88c05150505ee0bd85a313252a8e20c87fd0e192a862a88cda91b3290446c46cf853201f4148459f8b3a167c17944258d9e109254fc12d0266092254ec1290246092254dc98b01a62a2a54cc9930b4208b254bc67d183630c2137c0f506090106133804104dd1d2608587488cfb1fd433e467b8fea19ea1f5c7f507d51ede3fa87b687271fd41c943dd8fea0f721f9c7f507e52a5620d87069527265448585e0857f265c17780f5132e0afc2f584bc9523014c21e85a9131d078e1b681e2951f264c0f38474951b0e7c1e74a8b931600941fa4a898e4a0a5c12682f6947b242c39688f29173256c39f88ee878311241e08407114120be19f88b905e90d861b0882f05920c124e4c41114792456301898e8acb13942ba85648393264c0e489c912292a1e49b898e950b106432f85f88e3f338c38f8ce4950730745f2874e950336746d249ff917227fa369c6d3082e1c02526c9990e3629343914a7f8a5a281c29544dd89ba263a37fc113022e1bfa53ec1ed093d29ee4c784410b5216ca53cc973110929de208856f0ac129d600282f6918f256c2d088c693ff0cfc4ff405580aa18ea539c53914e3116424f4a6f8ad614a2502c999021a28124dfc059137d29b631f86510b8d16962d285a905e51fd661f864d187901fe3fa807f13be2ec203fc07f1795277e5de8bbf13be2ea2535c80f124529a64cb84db0d32299e2538a4d0bb909b625784b505ed019e031806704d901b6036806b04d9109e4c582ef010e109a235c999076e11aa392c9970e4a28dc31c45a38b46263a532c47908fa0bca531c1310395164e0f681e9125615820e2c9930b260712487c90f1325298651286b51a79297e2b584d70a551a9e21b82f70d4e1e523d8c7b118122ff252ec9971212177251fc7d90e6a1f4a3f8c98f121221ba3f4c17912750f961f289988d371fa434d442388461a6a34fc4230fe119f634f867c87df0fbc5e547f580fe2f3234dc69b0fe9108634d8daa87fb108469c8d5287f70fec46583fd199927561fd8cc88aa30fec66344218aa2275204ccd570841025e04b8098877f0efc4c8464d8c9a263a4d1c111147d01d600f807492ef07444bb483f907e263a4a3c7290882268a23fc3b7128d1096287847e83af07440eb84250a5526ce36289b294b707440eb84250a49188e3118992901b1d0c40648138b3e1104409466393320edc331438d801a0e323a0c74113450c0620283008df71bec4ca46b38f061aca405c80b131529664c68059019506860d0899091f3)))) (q (q (ReplayFast.packedGroup 6 0x2e464c9895b0b42270431943df87be0b441774b8f8b4224244794b8d931e16844c784db0c861fc25c5c04d15f506e602981b88c73136c48486389713372c6dd8a0914822e1e33e8d428a5714ac4c74b8589122b9a5c1c36706d6252a5c0c7a50f5a269a356c68f0d5922f604488bc96ff10942a082f2954722ec551417b883a1dbc0bd8b7d8d6a342a5a3c999168e0bd25bdc99911762932217c5b5085d2de630583d496ef264c2d0864a96eb168c56b4b738c8627e25b8c0530b652dbe3f784ee8207266417a85eb020527f64fe8582897f1fbc25f4b6d9a7e28925b5c42b081202b25b4c0530f4216ca4f8c5a113e127e64fc898e94bb106c3804473890a120c239468589b62972239c44d05e611cc3424b6780a203925b2c99706be09be137899696c7242440788fa96c3013407249e5921227925afc5a105e6203c269860e93cb1cfc4f2430d932621841864b5d8ca219841bd443b86f610ea5adc6c7147d2d66437824d05ed2ad64c7891d14f6203a03acab500e90d9615183648b470fa43c18bb115ce168a5abc50d1395194e029804d0df5139e32984e696ab06ec0e986fa96a724bc3484b5197fa245a4b7c98d00b625ba5a7c98d164a1af43414a3985760dbc1aa449b997628e214fc29f1315017e02e849b0189013e02f804f033922e649888b893370dcc018835486cb0d944cd4b4d931e24242e44b4b8e2622d43834343871e0d0a5a4c6d11405259e203896694d329a44cb45738ae61b82377c8a70ddd2d1e2f58211064d2b463638ad0968b119c179405580aa0c125a1c5690fa907ee0fd833892070ec44a54825823e19a641281648c8f191c481452b888219a20f8c64309b614aa0f0c1e103e12d06428818c95070fa454144b7967612dc59c4b3f8ade14a259ec90b087108563ce821494d3247453441cf839e072a59bc98f09aa14ac11585cc966b229c26d83fe94d3265c4538a68966716844858a509663128c50a84a090fb2664086887c886707dc21949038fc2240a10ac799086e101c10a4a538b42294a0b7c16f13492cbe3c98b2d8d62173a106c20d0415240e4a889030c6115ce26e857314fd290e3948772933b26646d984f513390d0e1a189a68b3b16745214a2d834a28b20cbc133032d2cae2c3837a963f26440fb8b1e965324a45734b2781ae0ae2590cdd30ce1040e081887c842b1644293420d841a085258fc991076e04340cd49c793220edc4e346338c86167c3194a838d66122457349d9889a1ab24dfc6b10f1516364c680d1137d023e4c68133025a0bbc04789d8832f04b417741958b1a16440ca819706f62a0a58ec5a10c862c5a2d8c8330b612c6e41089b294a323d452888f0963326340688a58962f18cc50a85c6962b306c1f54af78aa22bda55bc95b156d2c464c58b13154d2c3e67887ca8ddf1a6437746f98d321be251ccccf0d161d9a50cc6cb0f090a5614a82a7052115fe21b857f06f524ae4958a18881b254432285c687cf10341f347918f2228e43c74a8d88922a323a4c8690e922042586c17f00a601da44ac7fd11292c2e48e8a7896131abc3fe8958960f252c0574b0597fa19ca581c65f0a2e21845328a7094f3110c53c45ab890216aa580cd3d01312bfe4ea8cda95fb34fc04c4afb82fe01da546c4110e0d248e0ed8a8c8ee71e7c3b947858892243420889628e3308ac17b460f90c2248a306c2230c1e18341ea45fd933224c42fe43f787ee1e122bbc4e50e4505c60b8871884db2cec1368b388aeb15d42bb89a695f3261c3404af799b62b0e6788ac28e3b347c3b440af815e02a41fa80530e392bd66968d409583258c0c288a09507195437649ff89062b4221ac17f086923160ec88c48d431e7c3c94435932207dc21a417197fa26443508171150513462688bbc8f6f370c4ff8dc48af32ef42bc8bbe87f71edc1fd439387260fea3dcc7b70f7113a61c987b8881b13a420643f789d20fda3e5cac10f952b165608d1895872b0468b43ef87de2b1203fc07f15890fae61b83ea95572f2456143d987b2264a4b6c96d132929563ec87ff0fc60a444c5807d14a918d631a89948d231cac34849a382f22aaa37fc1210dfd231e24088c68fd31fa44c94593822a268a166c1e70b2501d600e807482370b3408d44c78a16131a233c6c908cd084e358821295e300940698169005200fa33dcaf10cf5236669588d8868b0d141a3842a95e708fc3674ad18fb224ca0f2c98d129607944d24609931a252c4c2402b931a034c01545658ca21592070cb3b1672182407048bd847e0a6445e47b58f6a0bda4ecc05b0189245e4ec867a83472b446e14039833600e40d1475198361d42475cd2d122d168e5fe85a28cfb347c69346738ce619f2386c71508221c322facc11182617d447548cd8ff223322d6c5ad0e992bc65f289d8959311642524ac788ee1312509ccef158d274e5048ac88deb0bbc4b289d082e316b40028a1302e1036e59d80db16710e764cb863b13a60c1a14ec365073a0a740ed83ce8d271a4c38786f48feb1314382471f8e3e19ea32ecdc31b8a163c1a6834b0cb91826002826c8bef30443048c128357304460981ab0fe9046e08d85f692df07dc06246a197fa306c541896f142106b66088c13142206b40d586a08ea710846dd471f95c21d4a15bcce319ca1c7c15b496f92de16b24f0c9e1158d) (q (ReplayFast.packedGroup 6 0xc8a1a2c4af096a0d42190c7ff0fee0a42189c6d1097d0c260938b9c85fb08fc2f842538112262a122c4050ddd08f6508899100062ab417a420d816216f410642018e5a276c4ca41d58ffa1abc49e878b089211644978aa2832722342bb418f88861c0a0b4c321072d053e155894a81ef0d144a5408d83aa0f3a042c99701ea0b0418440718462000c178404787c20dc41aa400d8116049c006847d131a262c0e88991004712443028177102100364c88023001a03dc3138615011618bc0238481090626344c5829900e22dd44c7407193162664093899706be0aec2ea844b003e08141f9814f07520e9c0728b8306a9011e011800d1332189c317898f008e262c0e8830308f226343028810808f2dd44cb835f0576262c14c822f004600344cc80f71192189c045862b0c5e049c0b4898b03a208bc023824100e2203c23c87f5131901c611e824113160a64006899901ee189c30a808b132e24fc038800d133203dc464861d0c56049c20c87fd0d9608d44be4071931a0214129814e808f262c14c81d1045e008c006899901ee2324313808b0c3a18ac317812710fe295c3658233046a259424881cb131a077c23c841916ea25f41aa8997009a011c28d81db01ca064c0c786b100e202320b4c42f075624242e183f3132e007c18b8b9d089626343fe8a851431038e40782fc80472644011847d131a268c4c54023804605a44c584810489008e0068999059e26440bc83b7004603dc3138615011618ac4c589a3131a11e420c87fd047e1b2c51d85df0756265c1008997131e08fc4c582cf0e86137c5cd8b5f062a134c07142018402265c4c7823f13160b3c075831509a61a1c5cd80e284030804179424593462632100c6a91081038e08788110fe21c9448d8449105e037e0f183c28047262c00689991322268c0bc83b7131a11f423c880f132e08fc2ef400d93160a644c588bd132e2a6c07182c306be049c0068181157e03d408784bd062627aa006c08b1316074407188bd132e2a6c07b86270c2a18bc09380230402037c006881081bf09141778321071a072c2ef81931321008e4cb82c307420d7c4988305073a263c26e8b8b0046091406f89fb0eaa27e25c5c08b014e01344084b89889a22e245ec0e31316022c45e86270c5e27944c748bd83a2049c45e8233046a2254190898d09222642071c93113162a6c4c581d10c4e022c3178127117223bc4ed8233046a22544c680e313212a6e0e8808b024e20844118a65131a08cc11a80e31321094e1028253089502164c5808501ca034415f497d932e0d7c5ce82bf062e185a07bc08b1316074411786cb153626345c4808b1316074414c897d009a014c3138615024e08cc11a881105a626444b289d101ed2e26584899896eb203c484842e96df112427846858532112a1f9c5d507e505a645e898a807f229c342402d82d200a40698025005a00fa5b3c36906e626925adc15705e52cc616d8248963b280421548c9932223244c5437d80ca0df258dc2ef00622afa585c9950d32230a4b0c71512c128be3fe84f08dfb1bf402980a68803262c05580ad0812296a0cfc05d033d02ce200840b016525a649789689183344c69687e714661fe45c488c08d0b1a144cb48f9926223e451788ee8e3b289438e8d3e909b105c2cb42138b42263a106c51510990186030820d04250fce4cb82f50bd60fca444ca4d0e4622241854b0390a21492568c36f059e0d524eec7f716b524fe4cb835f0ba9112e4c5842b16ce0bd221fc43f089610f21dfc3bf127e2662461c99501da045421b872d0df921ae08b81150d7a09b44c641d383fa074c58b441385e6104c43545f38836106446180c48b1301745b743ef87de2ef403f8395172e27745df4145865e05122acc5590be510ee21d8994832b16240ca49ff8e5e27fa339c3f90ce52a3615487ff0d5e123a2d1cb9513250fe61fc85a295030fe45ba4a7982222a324ecc0c713b11e86581898c8bdb1fbc2f641b98f4206e231cc639132d1ab640b86ac94932c744c949238e522b4247bc2a3124523c653c8994881b10344c9472b9616265228bc72b15010dd61b8837485af0b5c0be89d0885f23dc52488f0848f091c5c543658a2e10ba0edc1db06c9017e0f6805e8c8f22b43234b1796622632409cb1713251ce639c8b1a8c4b1cbc40942ad853e0ab2178c2f11a65184e0de89ab0c2618942e5419b83da066a4e9c9971b3e274a4f3c409014d20b60fb89e710592dce2678b72973b22ec35b89989737263c4cb84d90b4a203c126872497330e3c47a4a6d94da264a545c997102a24244364a63813234f469f86b51a161da2459c8b3067918ce319899292870c64118460f92621e52266c4e1099a183a462c33117310c8e4cc832713ae0c8a0a2c98b065a10ac0a281db118923260f3808903a2298c119823512c91fd630288108be719442ab87f4807b1c542184037807a00dc0ce4043808600ec0ce45ed8ffe1ff42f6829087e708141ce42f19a6a288c46442ed931a104c23e85f284d3168448488f6829f265c02980510bd60fca071c9650921037e17880fb05da09a4020894281bb037c07180dd0bd50516545880b0bd5050e0a28143014d052e0a7814b014d01b6036806706452e6626e84bc972b07a44b28474824b258c09288a08953127c06c84a89727265c26d8909052d) (ReplayFast.packedGroup 6 0x55c243844d13e9083e386820f0a1a0f4c3058b57131d083e117890c84172b2c26e80f90fea263c2dd85cc840310ac0b04079860a01e41c0888c83cb1c5422484371716242c4c7415f8a1a1abc3cf879b02be26a453c871311460cf4440843682c71abc498878b03660bcc0ab822f0e01057e3cd8b5d092d0216365808b0d5e145c0498931010a022c3578517012624c414c823f0bda1e2c11781b30e021ab45ad4085844e0212049c7470e7e0804396816309be26540ab82990bda1c02042c6ad114e20544ca8699120e111c042815f114e265434c84470d5a1d5c2ca8b8b0125057e37d8b0b0b6210da049c5b106a10216239899480e7145c11082c30d5e0544498808b06be0f5c049829d117602143ff87fd0ff61fb43658581131a2bcc4ca82270e72191c117823306aa08d440880f500e626341af82c307020e2c58d810f0636293439188890616220c1a6834b134e10ac27c815d02be0ee2039c2ad052a01cc161835f06aa0eac1c183991636263c087831b0b421c8c4b6836906e6057c0f2407388e603d4161835f16ca0c2c035831100e6082c1078377132221a408d8397076a0dd2042c6af12620f5c3c581b30a2e08840a8892f010911ce37785950c690f5e28b87470e7e1d0c39684df14ca26540ab88bb131a2a343674085845e1abc3c581b311760d7c38084cb02ae139422682f307ae130c23983311072082404288108b03048c408447381761b2c4d940938442145c16181511262256c24184850fde280c5a48473089a000404985a1131d024e4f1835f10b2040410486af075620ec137871b012614b627284ca8a2f0c540a8881089972104488422182a2088418a88108443088447389970d5e24c4265878b127a06cc365822f0d5a0bcc0ab84570e2a1c3c2c9898e8997132c110895b0ffe1ff44c68af311a6265c40a89950b021abc49886cb044e08bc34c857d044a22ec56044cb914e265a24bc8bb14ee0f4c17b4221932e205449882210e5a27ec4c742258e5a0bdc21b88c303761e3a110c15104420c544084221932a265c04582210e8e1cfc10084df053217b44264221902a24c44f8898e82c30ee43ff89fc82a31b2c113822508fa26340ab815102c2092c24b89950e5a022c11786af131e168448588f1109a22ec3ff82ad0bda2a1c4b1869309ca264457d805b00a6027c1118221019a2de2231c98f0c8613542e6822b0a590896181844d0496125c4ca8931011628dc469851708c60bcc156822f0d5e265439688bb09d60d942618225150e263a231ca3711a60c0c2268497132a1cb428b82f308c62d544c7822f06ca132c4224a8791e229e421c4a378606113424b89950e5a24c44fd898e892f2ae44c682471321125624b84950e012726224827e8e37265c08088730e360cc431d433986e60ce24b6c98f132a190c28689c912da09340514a1790b22c6a4eec029019d015e5b9898e8097012c02b824102ee26f24a3c5a5128d2766240895b13b926ce07584df13b1171e4d4850d0c86272c17b840708de149c26e83e106090fb62e38a1707d9245e1af811f06a9205e029804d1526263a313cab3122e2a1c3134593932e242440a8a8b05ee28dc2c946919316021c5b0427d902e1a4413e89b29193263c48e80f509ba1a6445388c89083210438047858d8e1e12560c71515812e2e5aa8790897f0dbc25f4a13931e17242d9864508b927ce2cf8334919b0b3c1cb475b95ca284c4f9875a812f004c008809685ab36cc69587e71a8628cc52082d5141228944668d3d12fe08c2041c29f0106262a5c0c931171d2dc6453835096571b2c117884495df1374565852c8a53014c4c4444b889614a2422c44908ae22ec208884495a3047c5684ac990d22c7a2e9c0310ba52afe564898c95731b2c1178b08954b02ec05888a7080a2c0a0e3c64d0c86071a551c12112292a6e3968a528bdf26441db85ee94cf049c0e24a279752122445c4703936e2baa256c4ad0e0508e620d8239091d28661b3836b134910fe3a5843e8d2f1a5c3a7438585920efc1c2845e92872ae44cb47bd92860bc2369c6af11761b4a315c62b1a6508464cc8211065a0c8a3ddc7bb0f7a27cc66d49a193422632340c3e90d0127e6119823513f1283e2a887c719b615a4507417182e22b5a4fcc829132122e65d88ae685bf370c2ec82df132d133605b80c301d616d426647e3902a22e2160c2c101e51bf64ca85990fc61bf235fc04d0d7d25f6484847f13ca266247cc1df03d62692464ca67132d200e20c8803117e123a45ec4610989223614882951549222e3218b7101c9166e4c9865f0b3521fe44589928cdb265439485988caf302460f44a38cae19b44d343e3999e1a2c577419b87c6128c02e819a90f721ec27285069083062c385482f8d961c223fac98f0b4219023aac4db0a5d146e16488b912b61cfc28d467397ca2c12315cb811a69189e55680e082030dc41aa40f381e6040230ec0891315185622688f88be32f9424486728b3b16744c7446988d22caa1f2c991021a0f9207fc0f301fd175645384a68677190c2554335931e190c295433386660cd419d894a8b87263432f84811255086610c821d0c8116f626d8b02820b04141924577847a2aca291c8b91331146e4188998847b282c11e44bf85760d52225ca270a450ad638082b50e110f3e4cc83670652))) (q (ReplayFast.packedGroup 6 0x335c661899101362ea40cb88110582011204dc23f132a2c4c05a8b251316263435e824b133208d4408810b142e2e5c24483ca813309844cc80990d1a26540d040998e86089c36286a90e4e01844c9826113320b3c4a680991322092c4c98999131e089454e87488133263c5f28991126e08941af8ad1175201ac3458ccf184e32ec3d183ef0f6213a43e38dd311ca264c36283471b3e347c130899909ea36cc05d80eb07422654684898b16261ad42b484730faa2ec45738bef136e2bac5508ac31a56350434f87f917fa301454b8cc319ae2b946898d271a7a02645048dbb1b9619c427983f70a92199c4ce8da5144a0ff46a487690136126c5a7871e83430e8411f82cf00d6264204ac86905ca0ba44e8865880c3089c36283470d521d0c1308999059e00040638991076e05e417e89950d1a104c46f88ed11ca23540308095059e0edc0bc82fd132a10642d38a2f1006201c4c783c708ba25ac1bd4095931a262c0908111132205e4140824b00ee016c029830f034101864cc82cf076e05e417e8995016a26344c580611372092c03b8053102e230c52a8b6e80c3266416783b702f20bf44ca898f11e211242788061012a0e0452a430f922a2622140c9a302f226e4493898f044b190c5ab40b5945e1c544904095889226544cc82cf00c229541c3838b046a19642248095133203cc02282ad04fd01864ca86f70b32011c1bb8436808b26544cc82cf070e0a040228449132a0f844508409088e10dc11286fb000a19fa022c35506e20c3c1bb8acf008a0cc405a80610c7519fe02989448bfb0f8451c452d801e20a407744b3998a19fa139c8dd11c6204a0c2c1850de5098613082cf0e72265411f899104e61b141a34273932e0e840354261817603ac3dd8785131609cc13086ab104222ec1bb852d09661ffc2fe47bb89be1aac41086c50e4d14b645d893107061fbc29645fd818e2bcc2098994896722ec30784ef070617f427284b28f0b26343fe88bb131a1064355848e8f07264c2d08622879322ec55743478d1e2032015c98d055200aa0d4c1a9068e0f220e1c64d0c86070a23ac1ed0cbe11d23abc48915c50fa61f48ae71556277c340452f97ca14ba082c98d0cbe1064082452f8a5e2ff457047558fde132a3a7c00715311d36559848915c11cf6573892908e11c8e3f587d70fa51256570892909291c6e4cc836d06451a8622986a08e1b229c49c4703932220a458f46ef800a180a2bfc79d0aea15fa2f7c17d0bdd088645382208dab017422c899115922632366c6d513511ace2448ae68d5b13e44db46938d022b82110c40504411a4634c87d90ded19ce3f787848c6b0dbc4124613877e0edc5c745e396a60bca238c47115ce2aac4ef8af88b7b058c51345bb89122b8a0f2c7a303c9083e26684f90f6226dc10745b59116263a112c22513290f961f2899886a7058c1a945b199e62b122d5ccf30f9516066788ac48ab3275466e45518aa21eea1f5cc1d07d514be60e8ad687df0fbc5f9451787de2fd21edc3ef07b501fe03f8bf289f301fc5fa44cd80fe0f6a25cc9350e99125649a874e890f24d45f843e987d21aca239c3e90f0511c64c386b2804701ec011443f8cc215621a6c8a7069906c608a81b087f30fe43394105933e184a042c2c90109004e0098690809f26444cc804f0209104e075896887af2aec4c943d394ca104a1e5c3f91609060e36389fe80f3208c03c40578b6a015a07dc0fb15dd025e0c1809681e70b1c09b80f2877311ec21f43b590f626621ccc919114900fe01f89968327064c4cc438393d62662106c0b704190dde0768a7884730dc411c4063903e1332030c06300c10dd60888aa286a31bac374852481371b1c3ec809b0b55057e61383e90f0601fc0ae8b8502bd0d3626d88330d322474423434b8a1a26a43aa433d8d9a1cf4356431b8d8e24ca0d8c9a909aa14ba0afc15f03610c461e582f28443190c2de41e58f6207920d8c39303622baa108c1d114cd083e575839283cb1c0c1c941b197ea26da0b1c9870f05057e1ed8bf50f6105764c68b250d7a0d4a0abc999057608420a8c6af0c1d049659d84b91671024e6cf87db146628844e94085857602142384007800e262a042c21f0bf901e627589ea80e713144d388b10e1501ae43489ce800f22ec28b82210d5e24c40458093000e0d741f08073131a08bc03580790ffe1f1457989950e7202141ae898d0116024c11780790f8a1ffc579899507c210dc3658ac0810b1e3c0d9892f03ca021207ec0c9132101e63c58079099502160488125086e0bcc0d9878e80f306cc497407388f21ff4497878b045e1252035c07300d6190c4c7406b96ae263a003c08b0d5e145c04980730442054449886cb041e089c365808501161abc28b809304420b0c0a889310e72058c0af8235046620440cb8355133612fc003895d13f2082c0778990800f0da41178a0314ca26343ff8af30ff6191c045809305860794383841b02ae0bcc0d881b301f21e4421b8ac111460dec0038079041209fc52a838107160c2c370806b01fa0574100415f8a2e1ce45018a65131a022c35780930d96058c3ff8af30fda1fec32389310a1a08bc0af878f03660bcc0ab8b4b0bc6258c2248b8b11fe13dc4d386510859083e4ca8299047e17b449e820f0d5e1e2c0d98233045e065c38084cb097e) (q (ReplayFast.packedGroup 6 0x2cb43844155954a229c581880f080e2a2209ac90909b6190c14c8133025a10a411785ed0d9608cc43781490269016626d8643132a168414c823f045e242443786410bda1b2c453850d00b100b608f81f70059054e289836f03f60b3c11f8991048e01f4568881100d608cc1ac852d0736054c0aa873f160d100e36484450892100a16acd0b1a2610d469380ed05a902960dc815b02b20292145c28b016910d669587e71466342c6d98d130cb22e1c69387b71482288c5764135868e190c26d8aa5114e04d40cb81f1031a0c0c222821b14d508ae1e28379088903c6501863280eb16845ba405994fe063411581490889010e4c8810d086900de4c88037008601d201cc99103ee0edc086811f06de1c0c414805900b600e407889f682fb05f43dd437d8bd60f0a034c06906f91bce1f0835486d311c4589848686af0d5c1b483548807100c37943a9862a03bc26e82a392161ce453d82f2811b0d6c1d482a3011907860f081ce80eb01d43fa46d983f2047c1b7887d06aa0d8c199439992a21b641cc418b8a562d040c547cb87b61ec45f283ee8eaf0b6c296468990c21a22397c68514410be617c84be8d0b32ec667868b15ed0d0622e827e81c3370c6e2897f068203821d7c953075d144e1b188f6892b265c45385130a2a18821f8c5f7156503c617782d901e203ba00ec3f10929005e00f801d002e262c03e86848d4b112435282f68c6b044c13643f5999e2bfc1fa4627962a2a822a9ccc519ae27822a3c2b70ecd0dd6609837518210ade0768111056d14ee08b8121056d05ae453816b133105260a4811f0c86136c45387568303265421b866882d71c341ff8331057621f20a4c1490e861d140f741498292190c26d814d8a1a14ec53f4149883204243f1822f1316263403e841b132207dc31d8b1308e605740c08ccf021208d43138d491ba6347c6fd89991b6604341b781b50c6a0d341138d9d0aa6151c20b8411003605ac65d868715d21ef4345814905920b440a689990c26178c397831c829b047468587ca8293262c4cc81f900fa0c741aa83b106c605340a48b068fc720545c0472f8606291a370c99911ea20c41df831c8c4f16844ad87e30a3625f44cc887d05120a3c1b7835507c21b8420d83630832189a370c64309b61d5a313c98d019207e419945b5933228e415d82eb10f90fd63458ac2876721ac1fc41ef8aa6105c5af41b586de0aec48b418b923a190c26d833510de062a0c0cb2907d104264c888690211025e0c081b5026207bc04b8810875f1f741cc439796261a044c58ae10c4d0d361b7811f02c9062e40c834c830b0ebc1cb41098212266435789311176154c52641098212136c45386430ead042608483b30d320b3c1b78ad1044e245c1f086cb030a26441db891d059e0dbc396872b03162054436418b8d322474235887d0d6222a43af843705ee1124361418583160612084c3b3059e042432188a709b62a944c883b705fa2ad41ff43b3932a042432184db114e1d5a084c3b31212168408484191319042611f88cd07360dbc1678ad106c60d6408f898b053201f40fd894b01ca013440881090dc213742da43b3859e2b441b18359023e262c14c83ad076610644c6807d12960394026881102121b840a9815507e91c9e45488428cd3110439786fa852f1c9414b8b58807300e433442bd857a1c9a39ec931147907d60fa85d08b5b205426f8b8085bf16b429742dd97621cf208dc11b102101066e182df03460b7402047d39146149a3e5cc270f4510ce5fe84328f77232407747a38d5a083c5758a0e8433086443782f68f0b16844ad89e48eaf14ec4f443eb95c60faa3a7c2e711951d2e54d8d0b0ad21d2a393c23f0e4d1d2e6fd8a9b01261d266858ac28e4f0e8451d471f95ca16c2140c9950e5a0a0233fc6f7090e30121f5cbfd180a19fc1f545878b0e08c20fdc3b3055607ea37bc4890a5d199e5fe86668d8b1054516443395c610ca315cae30b59161e2c3862a8d67135453f466797ca22ac33346ab97fa30141f584890cff2f945704667891214ba32ccd0b118115262a48dd30ccd09a613488f50e96203a2c9c111022a04842c945f1964a11c45f28bef180a263c4c685f10ea2036e06d81ac8c77263402c80d10b0517564c7891d1311006600d8019131a10ac03e89dc8ba71b141a345a78cbe26822cecba90b7a1a0c3ab45998d161d9a291c74f132510ce602852e87171ca421c4381914e297c4d4896705ed055e4cc836d02ad0c3e16482bb0a450b962198990801f004400781230ba50a0659e89948343262c4c686bd16262c946138489172e19ec5fe40b593520bdc203844a813717544cb40998c86119c2ce82f280c3264c4ad8b76800301844ca83a1000209844cc82cf00d62642030c001131e026411386c50d521d0c063868d0826242c46f8061086e1c54278871514aa09fa030c7950b4e262c3ff87ef14aa2634022c6cf0b3100065f2898f0132018461382270d8a0d1c354874304c20004063823f132a1a3420988df047e265435a8d1f1a121a2c6678cbb0f46242c589847300fe1ec427487c70ad21f5447884491316374c125838b0702367c4cc84f51b6602d4278898d02ba1fbc03e86b31a9226dc5198aeb0ff22a845618d2b1a8229045048dbb1b9619c427983f70a92199c4ce8da5144a34f46938d1315ca) (ReplayFast.packedGroup 6 0xe631f84e680670094167899914d200561178015006622544c64033845e00544c68419114e00944cc8033044e1b2c16988110592265415d8299002a136c1818347131a1ff448487250bba00e410f85550e0a258448686dd08a62c5c1a28012807326342338310806700544c6802513320b242d082bb05a600fc233868f0d2a229c26d8643121220441818b03092a29ac2038218804b00544c68025045e00e2012c22f004a1cb400a898d0ffa00cc4cc8227023e0dbc37986990c4a24744c886cb0e6206d40418625082a0114362408381061ac41918a050b9e25cc3af86130806203a041c98d0c4a1a6408f899906de1bcc48e80b90afa119c4074045901e250a01cc6af1176052404f4025845e005401288951319009632184db132200cc4cc8025046a08cc08e8015131a08bc3fe81b50d96047c1b789090de6168404180390d620c8c50280af085e1c94309895712a2224c44e88990f0e08ac58b4039931a1b2c4cc81b51212168400f8715052e0d1c4c685a1103e299401c8044817326343fe801f0892114c0e984ba815f0d1c4c687fd103e299405784590cbe127a057c467101d020e00a8419131901163878715121219045ac845d0732129a01cc9570cca18da012c999132a26441db80a513320dbc4c8846b0d6226541db8663121200cc08f86f30b42043400a898d0d9608bc434823504661ff41a380450072193431f86450292007c15a87150e221304041802508fa066c0578015045e26644c8810d132a1684019811f06de1bcc48483b708d61ac43658869068e011401c8149131a198c11a82330c9a007c38a86450ffa0ad431f87110982020c012847d10c6239434440af8e4a1c9c44c82b30cca06f2052c86905f9027e3fe848e810726343fe899906de11ac35886d50e8a1e2a012c2990c42203c18a8725084e009455e4045931a1ff4119899110d226544cc84dd09a60b5c408808706060e34179805d05d900e60a48641068e26343fe801f0e2a1c3c14b8603103e067c4e38a6514f900d653f818d0e3100ce00a85a10d9608bc286898d0ffa242426d8643029200cc2298b1703ba07d2019c643114e136c0c687fd16ae111200fc7fd0e11005600f8015007216840178999044e06d44c8810d0e5a1a6411a891d03ee1b2c117834701060b24169851b148e20c41c28a3d0606016c172819d006a00cc02281ef12a2255c2d08699123a027c44f89250e5a1a6448e807d014a1cb448e871508ba131436f863f0ee61fd426c8444814b1c244b1877d0cb6039406c843f0a7a09fc32a863f0149027e4a1857d0bc6100c22186070ba9020e4c88015003e00e42d0802f133201f4396811f06de0d5404f815b02b202ba022c7ff01061de402240a58bfe19e204fc11f13320dbc1aa836306b207e448186d88073264403e81f7007208d459882cf02920b6402d8afb1332016411785968073007c4c88015046a07dc03e822f007204240be88110492016c57d859700b31ffc3fe85ed013e032a01cc01f133208cc11a836f132204341db831d0071007e00a801f09b6190c55289910b4200bc55a802d93321cb426d891d0c2605aa00fc015003e09f4016401f89b6190c5528015003e2642016c4db0c862a942cf88a70315007e26d891d13320edc55a816a802b01f44ca80151332052400f87e30f0a1d1c4ed86cf0ffe165a00fc299047e08bc2f6859680372e342224015932a168411a8015003e0b4c28d8429045e1b3c00d87ff0292165a00dc01b044e08d44ca801f05a610a400a85a10a3608bc3458ccf13220b4408e8c27148e1b3c6a481b51b3a374c6fd8cbb005a047c086836f1a3e342c0fb8db302da0a645898017002611cc57480b9017a05940ae816715ce0bc43d1402188ae156c385401f8036047c4ca836f06aa0a64052401d8e22130200ac995059e2644123801b021a07dc568881102a6005429685ef15e6051c060834c80372654134824100360b4c408401b8c86136c02c89950b4204d41348241045232ec12187e31ba624246fd8b97072a13344c881f906de2ff468f8d0b03ee01f435e822f06aa0a3414288111a922f94437801b00fe2c4c3fe87b107d22c9458c8aa70d5a2fbc25c801d0f6e1aac3dc85510d0a15a405f8d9d0b6a0d5c17f835b07620b54077401b8c86136c02c89950b4204d41348241154a0dbc365834710220c54179835504861f8c48489910b66066400d82eb0b69006e5cb80591212190c26d89950b4204d4134824104522a94117836f0d960d1c408831505e60fa42d9819910de0a346a4868b199e229c65d82430fc636cc4c8814d1ba606e46fd8395021a347c14c8d0b1b3a055400d8021003e1b8418e8ae905e20efc3d1828b184e18b44bb860485ab062430440bf9a5636cc16a8ad307c634cc69a8cc3017e1ea411e875085d70bac17cc3bf137e0c8a114c36f04520f7c1bf4269932a168409a81b91212136c321829905f2229c365834704d20b241698b930c7220445ac8303080e2c0a134c995045e0a641b785a100b204d4365864309b62a9445385ed03720be44c8814d021a141448483af12b609a403a8925090610fc31e45058d9e14140368815151a214c31c4505853217b40dc85a106de055221ac983095505561a388a71212136c321807d10de16cc3fa81550e8a066421a831916d6141221ac4490516))))) (q (q (q (ReplayFast.packedGroup 6 0x1f1c11a823312ca1b2c15e8d1f021a16841b78dd31a9209c41f2806f077e10a441a80ff05d20bc41e1874b0e2a2a840d68b1480df059400a89970c3a0a64148899117ca26640da8b9700ca1ff4012822708ce0aec09881e7083212fc1ab816f164611c45f78bfd180a333c3458cbb072a01fc0ee89b70f721f1c11a823312ca023415e8d1f0b420dbc6e98d4907ca0efc1de83b1106e07840378d3314021d2c0d5862684e31ff432180030cbe14344e58807088a114c30889bb133e26ac2508791095a24144d8416f846a08cc4b286cb011a04c44cc810d05320dbc15d81f90182204418a883509be0ba4192832307860efc1d886b10e2e07844a58795054e09c415c416580ca00942868a48813334cc69a82f104ee09c40b74065931a347c4c8899903f207dc03e8b25002a265c0868d0b004a0a640da84f506de0aec6d98dd31a92367c113813517ca024c09880c1011a28e41ab881102ea14fc16082e9064a0c8c1df83b10d6207844a582a7052a29640648609048600a402e878f05ea09c40328b2681272e5c2388bef17fa3014667868b19760e5427c81dd136e1ee43e38569184e2bac34280931a260f8c6618a97044a2ab403882d4812707d46938a3303de1fe452081cf10f20f9c6e58164804b2664012895712a2024c4c88015132e06d432185a1012e0434485872d0576089c1b780990545025e3968003057606d41b7898d003201f4069802900ba032428687ff050a10dc5978790804b2f9400a8997132226640128093036a190c6cf82251a3e1ff468580031332089c0da8b9709ea36cc6e98d4904620b5c08682bb044e06d45cb84f506de374c6a4802903ee04d428682d50262030404b42d785ae04d44cc42d785aa18bc30f84190d9606f422242d5872a01fc0ee868b1976333c6138a8309d226dc3e38aeb0ad20b4e34282d18faa247c5198a410ff221e415ac1cf0567372c1fb81658ce2067a012cd0b0126000c00a899713320aec113868b197625444ab8ccf036a2e5c1ca864309ea0dbc6d98dd31a92367c4c68b25005211c468f84f903ba2644086801903ee04d4286805b136e1ee43e38569004a1f5451987f9039e0fdc0cf86711b9621e4520891f0d0a2bac6138131012f08d40b28233102225942b940258462009435940939332025c0498015132e06d415d8991021a16841b782b30133119c3fe862512161cb44a889570c8626641df88db124a173c19286b10662031c35082f310a2026423684cf050a1d843b28a7f08921b0c0ca82188567089c4ab895112161cb42d082a38c4a190c36582b309aa088c151864085671ff44b989210892103c38486a905160262151c7630eca0d02145c7630eca09fa142cb37140e118a13ecd3d07f909a63b88dc8845710844004229884236f2110ca09100108365048dbc83f734b46a141f59a561f920f7cd2b1a85077626687b083a70f6c3d841cf9bf620220d8cdfb0eed067e6fd841e833b014c21e419b8546263a0c5ca510dc1026604c898e81971634065417d8c860d2a0b5c7990afd01ae167806a82d304840d840398072264a0b3c66913290576161830e82b7169c4c640b1816208820acc9271325004e0088012818f031c209415587da264a03cc0791331054e2d483b8828f1214106412b87d2121a049c0971216168400a899713320aec11381b50c8635244c686bd132204d40498c27026218b406086cb046a08cc2fe8b371022259429f84dd01f221bc3b183c08127333c4cb8999044e1a2c0da8b97072a1334592847109f21ec465d89b70f721f1c6fd8d1f0d6a374c5758aa1161e024c2c083e319862ff405f409792a2255c00a899713320aec113868b1976333c0da8b97072a1334321836f1ba6352468580970ffa04ac6fd81530c5a1b2c0a3815513221ec4086841917ca347c5fe81590cae1ee43e3856901261a1458a8c0507d22fba0accc13141611741be4155872a2f9403f4153812e00544cc836f132204340aa87bd0e2a054a0aac015132e347c613812b1bf6342c3458ccf132e26641138cbb036a2e5c1ca84f51b66374c6a48d9f07d21e8a0a9c7fd132e0aec51187bd0bd6103c36583c28257266415d823f074201ac4c840979a1625444ab8015132e2664113868b1976333c0da8b97072a13343218dd31a92263459284711a3e13e43d8812b184e18b44db87b917ca1f1c5f78569012e37ec0a3809302921a12095c015132e26640da8b25131a347c35e895112ae089c3218dd31a92264409a8dfb1626342c667868b172e0e54266847109f21ec465d84e90f8e15a44cc84870d3a2bac34280930f7a101c286812a82932c4435541478f7a101c0954097857604c41ab8233046a023403e836f047e0e840fd809702d20a541d681e0826b0aec11f83a100d504ae4cb82bb1a6634d451187bd05e21e942f58111008a149c07d810987c212f2067c2f90649008e0e8802281972c6431d87ff14b9030612089cc817f2c945cb847116262c4433f40b982f2079c09581ce815f2634069802902c1016602d805915f500ee4c6807d132a034402880cd00762522041c98d019e033420d8a8c808b34cc69a82310f5a1642019c35315cd00be2b487da805b1ffc3f78af2804b08c42c28586802b009400a802d05860aec4cc85a1005d00b601280150066168401782c9005a264201fc9611219) (q (ReplayFast.packedGroup 6 0x28f43578643004223c4020811f04661b2c288819706061134142844908ae102c3534041805a006400185a112622a6c4a88957147a0b24321872d044e1b2c00189310b421abc30780970f3a1e6426a80730bf61732010c2270d9624f430787610eb21d7411189c880331b2c00189310d5e265400c8243127a024c02c8020803308d400a8997132226344ca8be50532342c11386cb005a1af459280031ba635246cf8081057600c44e6805b009a309c00c826b0082021c667868b1976058c03f81dd09d21f1c2b48db11a3e05b404a87af0105025669a87d514661fe40e783f7033e19c46e588791482247c3428aeb136e2c4c0194087802a265c0018995053202044c8898d046a00c402d80190082342c66782270d1632ec592816317ca01fc0ee89cd184e13a43e38569009a09ac15d8db11a3e1b2c0168dd31a92367c5cb8471136e2bac04386851a6a0b42041c27904ea0bd418c88448103024c3218015132e265414c86cb000624c435780810e8a1d0c4288083012a013413580870f1a02cc32185a1039a06ec39984cf109a137a059c0590e16011c1e88844812b02040018811062a213426f4093964a058c1198235002a265c4c8898d17ca01fc0ee8d1f1a16089c3458cbb0d9600b400186af199e07dc35e807d1ba635246cf816d036a047445d8db1184e032c385884109d21c5c58987c715e200cc2b481a30f7a26dc3ea8aeb14661a143fc891f039e290443c82b2810f1abc3d780590041020e1128015132e265414c8233032e01341358991131a016c00c834f026202043218d1f1a16089c3658003005a24c43578b251ba6352404187af1089020e3c68b2b17ca16846cf899701da0c5c0e681bb0cba172c39988d108aa13740498205097a17a46d840818d96000c49886af127a008402cc225089100b60018007126200544cb89910106190c16186af131a07dc03e86cb046608d443480810ffe00b404a8b19132a1cb40578059070e09240838757075203fc4e1820b0a2a02cc0634059805a2654485872d132221a43658003000e16843218015132e0b0c0fb807d055a016440880870751020605c823f0102265205cc081132200544cb82c310d20e244c6807d052a08cc36580031262168466782270d1632ec592816301062e5c23884f903ba1ab43dc87c717fa190c3578dd31a92367c4ca8d0b048e04d457985691a3e20440cb8db105562f943ab835701722fbc01084dd184e301438a870f15d628443428a9703ea330c51983e31a26349c0f78a4110f220140738dc50b1e2d6446b893c81cf372c33884f307ee1b046e38db71b4a28ac1128230818f1bbc17a4087932a190c28a80b3050a10e2040c991131a000c35789310e5a1b2c00a8997044e020c161860f018e1e643ce86470d96000c00385a10d5e26440408087107a255c12a8072818f089404bc93d09962214048810081070b0c4c6807d023e046c14e88bb122e0d5c02d824b02fe020c1b98389129502560fb807d153e01640cb408790d208cc54f8197121614a403b406584b6095c137404b833e0fda012cda50419000e00a802500ca26544cb8999036a190c11385a10e5a242c478804b0a1a00544cb8999036a00944ca8003097e089c365809100ca2644485872d11e21ff404a82251109012e02584bf0d960244286822f0ffa10641428444809704c428888128007025c0968233010e204400a8997133206d42888025132a01944c8872d0b42190c46e804b00060a1449040979a3e00544cb8999036a04c41138025132a08bc35a8d09172e13d46d98dd31a92367c5f282d4812b255c4ca890b0e5a23c432384670ffa190c4cc836f05760efc46d89250b9e21f43588331018e28b4267846d14fe086c0ca8449087201be21b82f7146a1b0a036cccf0d161f1a032c015132e26640da8025132a08bc113868b1976264468f8b97072a2c9423884f903ba263435e8ccf0d6a342427a8db31ba635246cf8065097e01bc03687b90f8e15a43ea8a330ff2073c1fb819f0ce2372c43c8a41123e1a145f28bef029101b61ca847109f201b2037c23513320dbc15d83b7012a198a036c69d162604aa032cdb3002a265c4cc84f51a92367c01289950d6a264468f8d09036a08bc66782270d1632ec5cb8395164a11c427c81dd0262309c27487c70ad21f5451987f9025a263403e8dd30466204402d80190096073c0328395164a11c427c89b680cb0fdc575819f0d0a2362025c133133204341b782bb076e20a454f831d1236040a012c22f1332168400a8997036a0dbc15d80250096264439680650ffa119c03681e70262094c15e8419097e294c1ab86cb046608d41df816f12ca09c41f2406d804a01942d086430a1a204a032c991133226340fb807d009600544cb890b0e5a043401285a10c860dbc15d8135012e294c0c583bf0b9e040c3588317163218ec01b87ff08361354224882e80970a6400a8997133206d4321836f0576264408680650ffa119c0b281310c3a106425f85fd06ae1b2c119823512ca05bc037874504861d0c26f8851062a133c0c685251022102402689bd009602b4036805d162e039c25782f506321112037c99102ca2f9400a8997133206d45cb80650ffa009411384670c3a0aec09881e7083212fc1ab816f164611c45f78bfd180a333c3458cbb072a01fc0ee89b70f72) (ReplayFast.packedGroup 6 0x7dc00a8997045e190c03e80030fde1b1c028841b00521c242f58715062e00dc26a844480a30a2406440218042228c1bd403b924a2a6a015c98d00fa00aa00cc003118e0062016c4c1173100661178003002a265c2d0815d131a1cfc4ad8643132a1fbc14c807d132220b4016803b0d5e24c4415828d132a0234363898d0c1e006406b80d500a20dc45b3875504ee0c6458e4051932a27340988355102220d430282fb014100ee01d828d000500ee4c88015132e265401685a10006256c321882d0fde263439f807d053205744cc8995011a04c44c681f900a20cbc194832d06560ccc01d898d00520a242a7403b85ea00ec4d6880a80a326344cc81f906de1b1c4ca832310fa1ac41df83b1106e00641ab894a805b0144016405986ba081a028c28d000500b600185a112b6014400a89970006266468f84f51b6601646858ccf0d162c4c0af87c70ad2309c4c686bd164a00cc36387ef08c2058c6cf8bfd0d5a2bac6e98227036a32ec34280bf198607d41f18d131a4e07ec34f802d10f22c046998d350f5a10fc03040598006256c2d08051132a264400a8997074201ac4cc4055925222e2028c9ef0aae192a022c4cf140500ce2388929006500664ca8795127a05840578019132a014413c826a8033106c384844906320bd413a8a00800708bc0018895003101063fe897b0a0500661178018805b201415a4021842a13542348a7e803300544cb8991131a01f40fb80190ffe2c6400186af005a24c4010872d015e068c2d08a3d0592242c35a8227046a08cc3658dd30c8601040b681b5023a22ec6d88c27162601cc04088f1008a13544ae85cc808b22ec411872d12621abc4c681f700fa1124383841b018a01743c784371582102c290819a8083190c00a89971322263400c87ff000600b449880210e5a2a6c4a885a1147a208c113890b0fda1fec11a86cb1a92367c02288f100aa13540204055931a01f40fb8b191a122e5c35789310e5a02bc0d1882305921ad411382330d961af46e9844900aa01644088be50106137441a808708920b243578101008e2124048806f0781021e383841b018a347c02e82d50f1e36c421b8091097d020e22486af0b9a066c2028515114229fc451804704be1c1c4d3840b05c22b3a040c25904ba2d942144073999e1a2c65d8b2502c6263435e803309f2077427487c71a92367c3678d090ad226dc57586850fb628cc3fc81cf07ee067c3388dcb10f2290468f891e80b30b24181896f089a106c2028963008e228202acd09164a058c23884f903ba1ad43458cbb199e26340fb8131011e309c20d84e91a3e0da44b187c70d3a215c2b48aeb1b620b4a022c6430006208c485872d1262168435780150d9e096412e8429008a1e7c2218791039a172a022c04509aa0102022c2c9132e112414580f9060e0d8418283c101221d6451a87b480830a1428a819a804300544cb8235132a00643ff898d0d9e09040188233032e0d5c214807d053200841af81db01ea01944cd84bd01ee0392010c991131a01f40fb80190ffe000c49889950d9e090c3658b97004208942248059172e00843218991131a07dc00186af00fa00b4498899500321ffc3678243015e00544cb8235048200c42148d1f1a162c643f687fb0d9616846a48449008a2e5c01082270892342c667868b19762c940b18233046a00544cb8991131a26545f2807f03ba11c44db87b90f8e15a45f7807d03ee00643ff8b1900061abc01689310d9e090c05781a3048200c40cb83570852041c68f8dd31a92367c1d5807309ba170407788351826309c575868503ea28cc02a8189030e2ff419c8c05152e330c1f18d131a4e07bc5208221039e0fdc0cf86711b9621e41068db11b4a17ac25f8041025d01ce5cb80210c86000c3658449029a22ec4b1404594a223cc4a8804509ba03bc0398c110bea061c4588a95018901ce6a480151b3e26444c689951a3e342c66782270d1632ec5928163046608d44cb8be500fe077423889b70f721f1c2b480190ffe1b3c2148241006220d46138aeb0d0a07d451980ef004211245f7807d03ee2c6400186af005a24c412180af0346065c1ab81071ba601540c4818717fa0ce46028a9719860f8c6898d2703de290411081cf07ee067c3388dcb10f208346d88da50bd612fc515835b00e2026408c404592a2089c2248b97132e068c1198241032e08d4018842917ca374c6cf87f505c60114365814d10ae258a022cdb100e634cc128804480e70b544b2862d01fe29fc17a859114e901663c8805d018a106c45d896280ab26444c6807d03ee00643ff80030d96031420d88bb12c501166998071008a1ef4127840700aa0f842254041945604641ad80988043190c00a89971322263403e81f700321ffc58c80030d5e00b449889950d9e090c05781a3046609040cb8235006210a45f28d1f1a161fb43fd82270b42374c6a48d9f01da1ef40108ccf0d1632ec592816317ca01fc0ee8471136e1ee43e3856901da1ef43ea8a3317de190c0d185a103e607fc3d587331312137448288350b16309c5758685123e290411081cf07ee067c3388dcb041a36945158d271a260f8c6618b1105bd00863c8805d039a06ec06687331312035c06a84dd075620d416a8db103f217ac25f812f060e26bc12783b103510066016801912161cb42d080031262))) (q (ReplayFast.packedGroup 6 0x32ec55086c708c21a2c6858685041e01b46d9899917fa26345918419084a0b64403898103ee2b6406680b7132e367c27a869f00e6090c24d8be5052d054e07d842508321fbc39f86c70a720bcc22c8153033a11144e582cb0c9a279a05bc98d0e7e1b1c48485d30b4a23d45ba892508b211ec49587230945010e4cb84db121202dc061881f0d0e2d8c0c38b93125a010c0c682188087071c0f688f910aa010a08fc99f1356171202ac37900a9038643c809900de2ea43b3815d1a4e047c4b880b303e607341fb85491b8e370c6e280e111360cfc0bd42ad9542260468f871f049607dc1564009925a22fc00442878d460a1a170c2e1133107ee68489950ed607ec520869b14c203ba171c9a905ee087c1ea425b928e0bca08ac81d022902ce05981e1100a07cc0e683f704b61522170cdb304190b7e34a809a85bb27cc17942d997fa2ea45cb813115f21bda160c2c113290b5e6148ab317ca2b8216ac06f172e0e54513848917521a0421942d197fa0b42169c98d164a1af427f42d197ca22aa165c4d514dd0b1645384450892101c37c41098d162b6207dc4070ade23841624071932e14341188071080e15bc07d8527065e0422163c979168d0ac606980d107e50a8e45384250a1e10144c68a5b0fd109e6203817c84172c942de8ba9169e082a106c9971b3e13d4151420b89122b520bac49b04190446453811100f50456453880f022322dc20284d680f705d4179400f9212292c2b581150222229c26d881509ca24c419e88330a1209e42b584db022a044441984e50a1217ec48488a7102a211c105833d0a8225544a78a4b12b623a403d898d0fe622545bf8539001e11643a08abf08ca16fc15884ab058e269a13cc8f304f216942dc88b7080a05a2163c6dd116501ee4d1807a858b101c59f42c18fb20e2a15cc91d0fb21a64521407b844a01ec15bc1e902f2243c0e38511139500f6203803c856b1dcc4e442b3879e0e420e4c68b15b1003e0e8812710ee003c0e282c50bcd04c62de8ba9172e122457c8ad480df000c098899101120724037817710210a9645386990a560a9432d84ed080e1014407870d055e2d62156ca41054728cc039427583de09d214bcb23131a12241cb40158d16342c56d80148517101c2184285932e136c25588a7080e0a5a13acb0104e909e62d4874511e503e666786f7130203e213bc61f14a509d634f807390f208840394271999e2bfc114426b94822b64135404b804a012a07cc68b15b101ce0f381b100e5012e077804b1b6213d407c426f97fa05fc102425d84ba0f9a12fcbe517fa22ac667898f02e2260412f426b9a4e28ac21180ee84d3079c0cf425f8d162b62025c22b009503be3a98805039e0fdc0cf81e703e603bc4b8425d84b2067a025c1cf03ce012a12dcdc701de09a212cc87903cd03be0778d9e83a709540e942578a2e074a12ac0510a2d07d60fa851684a718ac297424d840a349a121cd1f0485092e48f80cd0d6a07fa121c11d019a349c531423d8fde1b4a114c68b0351081e6678adf040d00de19e803682f708f40bd421b95b202e4672853b07e103264988079019108360ae8d2683371ad40cd40b9999e02e2105c601110e14220b5c4370af605aa103c68b0e3d0816345811c83ff342c56c41f79a3e06d20a4c149133101462398051010d07d62de816305b907ce6e68b208363372c0d841e79b962c820f0cda71b6d07566628558839f374c0e741cd9ba619da0ddcb0f03e906d62d581f4835b15a40fa41a9961e1f520d1cb0f0fb5066e2d587da832f2b8c34e41958eb616c20aec75b1a2904765728d14806700cc08e410782ba266205dc107133102c605d80b0806700cc2dd418b87f601b20c4c1e500d9061e47e892511f506162e98b4482ff333c33d859882eb169426341018b3a1a0c080416f8da21cc20b6c0bf0aed05962b685710d9900ce019808682c30b2c262415f82ea05dc408415d91761abc1da414d9212203c228412d825a23ba0a4c6af117613941c18507119e093206dc08307d62c5406d8682826b231443941338e220e3a097c3cd0b5904b652788f48257265448386b8823f28ac5be80e6823b122416f411b856e08c208cc8bb1b8a287c4258376821b0e6c1d688cc820f1abc272893116f5040e346895f08dd0406602817081f317644cb40f787360612077c0951b39039e3b5871c819b19f40fd40199602006457e40cb8ffe0aa4265403d881e00f2064c4df03a9031e22984a4812f371c3b48096818b13dc3e989a6817f2ea45cb84890d2502e62a98d128167369c11440af8bca28641aa40a1948a263204cc221100a17646d9409784fa25c204ac4f51461024e2988962803300643de408f858e2042046c6af11761b2c1bb408788e6289a041c517136d00fe3fe803e80e7067c1fb406f932605d454740619986290466b8ad915e901561e282f680a301541f44043863e116a01bc5a513c900a63cd85008033151c3b440159a162db43b4874d0935000e00c80150006276200ac00300321ca400a80290006006400a80370006256a01bc923000d00a64ad8b32802b00544cb899905760dbc4c6800300321ca42d08991021a00a400a89971332263400c822f00061fbc363895b000228fc501831500862042014cab712b6242c1df85cf031621f4358832f08560064485810d131a) (q (ReplayFast.packedGroup 6 0x2c8c57c80f901062bac3428db303f600f614b849a806f36cc4cc868b185226440448211172e0e540378ba9091222e4107808315d601b46678137027214440048d491a3e1ff401b890b0d6a1cb401e8d0911e22d0c02082bb008607a40fc86cb044e08cc65d868512ca247c43881c71482272c2118449009213c412489cf0d620a5415940499a1236cc4c88089042230a407782d515b9010e0378db3006e00f46148991011208445cb83951752122445c820f01062bac0368d1f0d6a34245a1868b199e00246a48bfd16460b641fa891f1482108c1138cbb13022b646938a2b01661dbc5f28769052e126a020cc29132202241088b97072a01bc5d484891172083c0418aeb00da347c35a8d091686242c39688f1001235244cb8d9d166a136c16a88a70ba61a6451983f501f6026c48f8941148201cc47288df0e6e0f1c490800f139622443248166807b00dc39686b50ffa347c6d989990d1630a44c8808904222e5c1ca806f1752122445c820f01062bac0368ccf026e04e428880091a922ff414c8227085232ec365823310222a844b283030182013435f81a91646017457c82d90052260438f824b1482108c01e82bd05c203bc4538a2b01f6349c508811d05ae126a01ec419100e1ff44cb8b35114e1a64407811501f610041228405080610dc1a287df0fc211dc0c784a3135500de68f8db313321a2c6148991011208445cb839500de2ea424488b9041e020c575806d199e04dc28880091a922654685822719761a1440881ad0606030459182d913022b641258d271482108c01b82bd05c203bc45385d3145603ec0078230806f30a44c8808904222e5c1ca806f1752122445c820f01062bac0368d1f0d0a06b43458ccf19762c8c16c8981049629042118db313322ff44cb8d9d16262f9414b80e0801f04540884009845e0024498873f00de264404482110a8230a45d48b97072a122445c808315d6083c5fe8ccf00da08f445d86af007a263459286bd03d2162457c82d917ca2bfc5708227197627bc363868b1302106c20885f30e3e160c0658d1f01a60dd415b81b50f7a2acc48f849b02ba349c5808423001e367c025827d16261072007c593001e00da01ec23d16121b440204009845e2644044803d001207040ac8177102100260448991007a07145f2864d00861ad44cc8049132e13d46cf8c2900de2ea41088b97072a122445c808315d6333c1138cbb15421a2c23087d9041e01b46d98bfd131a2c8c212800915f20b6457089810e3e066c68f8055011201bc4c882111332010c1138049132e347c6148b97072a2ea424488b9041e020c575806d199e32ec5508b2305b22604345871f03361ad427a8d9f1b660af413a8d27023a05ec24d40559a12086c69382750002096c28584cf139611bc140403d8d8e2644044821108c2010c3ec87351216144409c813700aa07a401e8991026e0304408403d91e20a2414682331022259402d80771276071c2f980530ca602744e588070dfe1e744da82811352002401e405580de010c35a89990092265c27a8d9f18522ea44c8808904222e5c1ca84891172020c5758ccf044e32ec550868b041e01b46d98bfd16460b644c0871f03360154614806f175226440448211172e0e5424488b901062bac6678cbb15421a2c59182d913021c7c4cc899709ea367c6d982bd02f6347c24d824d04e901566848ad915ea1a7c3fc8d1f1a4e2c0443c81e717ca073414b83f70936025c2a4403d878a00f2024c043185226440448211172e0e540378ba9091222e4107808315d601b4667822719762a841688b130d0214bc4c0868b0e3e066c3ec86c7114e0644348870f14221a6439a890b1b662ff435a8049056a263459282b70d7a2f941378af50eda2c0421180ef04fa347c20e4049884a1b1c3ec84190fee05bc15c825b058a030c40f8110808708bc4c88089132a010c06081c11021010e4cc8991132a031c15e84f5008625544a787cd0f861efc3e88c29011208445cb839500de2ea424488b9041e020c575806d199e0a646858db316460b6457f83f5044e32ec345898103ee2b6406681870602263404485d30b4a02dc18085d30b4a229c4c68419100e054c07d80c3103e131c0a68049124a045c02a41879b3e1a7c0398243093605ee0378991011208445cb8c2917fa2ea45f28296818f010c4c880890422265c48480c702f223a4472817b03d2071c14240c7932a264404480c701820704408417b91ca23a44c88179132e136c48487cd0f861efc044806f131a106411388a70e4a0a1415081c7038607b428889bb01f60b8a063c04312aa253c3e687c30fa2265414c8991011208444c6899701120c042e985a5016e0c044cb85d30b4a263420c8807114e054c07d80c3103e131c0a68b93088a249402a40b78a2222dc0e284590c9e24ac22e85451439015602a80c680871b1c4ca829913322644044821100de1cfc3f780b702f208fc15e82cf147604344cb83ab073e136c45385d30546169402181e90fd221fc0e3864f0a220a143f8803511be0a1a021c9970ba626641db82cf02f21fbc4c684190086144428588b70a3a29ca021c419132e174c453873f1332054c40f8687008618e40878367066e0c9205bc9910112265405b80c10382204205bcc2900de2ea44c8808904222e5c1ca84891172020c5758ccf044e) (ReplayFast.packedGroup 6 0x259401840558ade0a2a024c049132e006c4ca872d121623c400489910112143402a81d1024e0c240af849103960b34365898d0ad600fa02ac22700de2ea45cb8395144e020c0048489133201244cb84f51b3e1a2c68f8db30036265435a8d09199e1f2c65d87b90f8e2d0c02a86bd00b634244ca86b5199e1a2c04187cb19761ee43e38b43091236cc4cc88c71a920834520891f0d0a1a041f5405b964a2be41f5868504ea349c56c898116260fe202ac083091236cc4cc898d1646231c57c8d4907d61cbc1064049803600244c882270d9608cc11a89650063265434c85d30e5a242c4788089114e00c4007844703a212444c684190ffa18942338445101e01ea011c4190ffa1894201880f12860bca007c8a70c8614344ca86990e5a242c478808906760e0400780228063190c28689950d3223c40448127036e0cec1c0802388121e6c37e401d9356267c2e8401b9322006c44a898d018200740e88605102100764c88009003601bc44a898d003a367c4cb8ba9164a16f404180c103d20224046868b0d5e24c445d82990f962ff45cb8225026212242a08af904620fac1fd806d0d96089c1198235102232ec4dc803112ca03fc5f28ae10046352402187ff0fda1fec2f687470092190c2868225112a263445d85a101121bd426e8a7f0ae215b41c7886f05ee1a94002841b085603f2024cdb10092347c6678aa1035228cc498811714221d444c082ad0e3e092c32e8a41004e012c02e8a2b0f22349c3cf81fe80930bdc352800508360802021c6af126222ec426804189be132a011c73f0ea900760978043004602c200dc049053200244c8808900de14343658233046a259400d81d1001a12440e58301131a07b420c87fd0142127c0de830908b2265c40781b9114e2e4c4c1817c803708cc4c8823512ca1b2c00489991a3e01241138cbb0c8601bc28684890d1636cc6678ba90f962ff45cb8225072a289c04187b90f8e00740608be51022291c37a810b09ba29fc23785710ada0104004806f044a1434321846f04620c545fe8b97072a289c5f288ab199e1a2c65d8ba90f96020c3dc87c709120a644c880890372174c45380b10802006c5c68b1305ba2c9416985f1016a250406d8d0b130209c40028685021210ac69380f31b3a09d2020c9971b3e13d40208b97072a289c45582250d16333c46384190ffa3524222811714222c5405f805480832c9457c83eb15c2016c27a84dd0012190c2d087ef00820dc450688bf06aa1114174886f02660f0a02dcd49055a2c4c2f8401d999e1a2c00489991a3e01241138cbb00de2ea43e58b97072a289c04187b90f8e089436586430a1a12246d9898d1646197c46384190ffa2be442a8d4907d62a8401a84f50576006c6cf8071055a06a41068a41123e1a14685872d0c8e00743fe8091088a2c4c1d9401d86aa0dc40f18173003a25d200dc7fd08320894321850d09b611bc00d4035932e229c01a404197fa01bc1ca8a2717ca22ac35e8ccf0d1632ec5d487cb01061ee43e38231091200244c888c70ce62c4c59282d30be2045c06d8aff130209c4508871f0cea05d413a4035932e136c48486430a1a168405880410c5222bc3f88285006a203c35182df055e066425d40558ea20ab2024c299001226440448127027204dc0df81b70852295c11280430d9620444c6804d0d7e106402e8b17015612d4257844480830a6404481b9086900de48f811b0495002611780091322022401b8233046a168c44a898c8017136c1524009801626546848db3133230a44c8808904222e5c1ca806f1752122445c820f01062bac0368037038a2f9432680091a920b445fe86b5008221fc2718b2303da2be416c83f5005e1b2c1138cbb009203e44cb8d9f15ea13d45198a410ff221e40f381cd07ee15246e3897114561dac14b849a8083002c4ca86b51a1230a44c8808904222e5c1ca806f1752122445c820f01062bac036803717ca00246a48227046608d434285a3005e0102007c9950e5a242c478864d09b6174c2558a7b080e101445b800f050216940eb8a6b089200f636b85330125002e14c89990112264401b81c50c9a0024108803d02f221fc27182bd047e0b3c1db88cd0d9626340f6899714ae0eac20c84db0ba612ac08f8407080a11142d28b9b0e8a002a01ec68b1b6626646148991011208445cb839500de2ea424488b9041e020c575806d199e00dc0e2864d0012352401e8d0b0d96089c11982351976168c4b2898d164611d416c8049132e367c27a82ac809326343fe84191216136c45386990ba629ec08f8447001e111201ecdb3185226440448211172e0e540378ba9091222e4107808315d601b4667803717ca00246a482d117fa089c119823519761a142d18aa116462be416c80f9130203340fb8a41084603bc01e80e6806f08bc09b81390a2226440448211006e26340f48043132a242c024872d11e2150435787390d9608cc40889650606071c17989cb08920f22024cdb3199e30a40378ba9132202241088b97072a122445c808315d600dc59282d915fe1a2c004898d00863424561899515f21af4107806d1a920b445fe8d1f0d6a06b448f8a410846089c65d80f91a4e28ac059876f0ed22c4c0bf4043826e03044084037912a00da020c991011208440378ba9172e0e5424488b905a22ff465d8c291a12)))) (q (q (ReplayFast.packedGroup 6 0x2d0c211822b17fa36cc3a981e7039a0fdc2a48dc703c21dbc3b4849b00fa0edc0498b1312161cb44788009132616845f2829d06be07e416186bd0006309c28686430cd6002c29580530296039406c805501ae034c0d784b103562e0c03483ce80ab2acc34b8b2504e606140318054804b367c5198221004a079c0378dc712e236cc003890b0b42190c2a0830105e6059c44b84410446003a052c9930a1a1cb42cd8273091a0152051c30105b9015620c844900aa248201ec0730136347c35a804113220edc0498d090d16333c5cb83950012309c4c98003144e083c3e38b431752020c57586430a1a089427a8d4900021cb4485864711e2112401e8d9f1466089c65d8685123e290404b822113022b646938a2b004a079c0e683f70a92371c4b88db30a82148c00389570f060c0404cc65105e600840b34097972e0e5451384891752309c3408432807b190c2868225067602c426d840714fe0604140803d16bd024e16180a480e7026c05189970126026c48e80971a12367435a8d1f0e5a1cac1138073162600244c985a10006021c4cb8ba9184e12242868643166a10cc4728813169d01ce0398a691b6501ce65d80411a921a2c66784730012309c4c98003010e083c3e38b4314662ea40418aeb07ea247c52088790132260456c8d27145625c40f981cd07ee15240398dc6814729a44cc40a193321abc004899311760f340208af30d961ffc49880bb109a0694065409d95e61b2c06540739b8a370c44d80728127026c4cb891d0d3226440048993044a0cec0588a6909b6229c20389990bba027400482470126204204ec181101d026e4c880410012264c4ca824715e608fc40886cb10d21ffc18a82db01360e8440d806b077e266445d86af00860894083819306be2ac204dc009008226544c8824710220c5457987ff0d96265c484809b012e266405d804281370c5436589911326089404989990085025e0208991048e01f440881230a2608fc16d886901ee2bcc15382ab053200244c983b70b42042c05789d11386076406a84dd034e172402980aa8127265c26d89930c860cec11f8909062a16840358285074a23944f680010b29010602089908123264c4ad85d3061901060048993008226342d089930902197c311408994fe13dc3d9816480e7229c0be8407128100062e98001132d010602080091326143432181550b41015e0788992808308bc02040499a6634d411887a50f5a03ec20388ad0189010600489930082194435789ef0a961b1c3f784f10092198435787ef1176264c4ad85230e7e0544283864502c1012602480091326010436387ef132a256c0038a3e809300244c986510cc2010445d89ef0a961b1c3f786af09e21c443898049102a0ebc2a18072808308bc0204049932e0e8411f806a8083015c00480491326256c4c98923090a060c15c85d316be0104270854d0ce5012602480091326256a02bc28d0012264c044899712b600244c9800100820c5402b8b0d102102264ca823f132a26644cb83a100d5012600489930b4202440048993132a26642d08089059e08fc113890903f201f414c85130cc2182c3e089950012264c1d786c7114e136c5b486410092117406a80d704fe1bc4104898304ce04fc1cd80ae8123190c1164089875e1b1c33086511452089405888a70c86136c0f885370a6a19cc18989630b3e1314489886e80f72ff466788ab02e226040e44077932616844ad89c11712120c4f640738e9e130a037c1cd0a920fda02dc1cf10f209a41fb40498116039200cc9930a1a29244f68d1f0b42270424181a10032108c3fc8b75039e367c12e4045932e029c054826504c603741ce40418fb21cfc501831a807f2b3c17b80a30fc216ba01ac6af0e02105c2a089310081008e478803e803703ec27d400d93021a2c5a18685123e09aa004c22f001a006c4c88009134622544c64009845e00342a0801b0012001c2d08261044a0c041798023044a150414c823f0d96295c0214023932a242c3968441112e1bec007c8bb0d5e06043bd8411091d00364c8801b02f2003c093808903a2072c0f68999044e268c11782cf001200344ca890b0d962654396806f131a106447887fd004600041848034804726343fe806f0832049c4cb86990ba61e8430b80470046136401884a6806b1e8430b40318476087c2b3400d8012006c4cc800f1322268c4c6841902f2049c04481d1039607ac0ef81ed059e0a6415e823f001a144c1908997021a127c0ad80af00ba03a41c686cb10220c542e9845909920f4a007c22f1332002400d8035044e003c27a8001199e01bc5d48b97072a122445c80830f9632ec3dc868b0f8e2654365805b0d7a1cb44858d091b66347c35a803100922d0c6cf8b2515f20fac342891f0d3e1fe40228d49148221e40f381cd07ee15246e389711456349c56c898116260fe2022c225132a190c286895b0fde0b0451f804508dd01b64d48a7e80b7006c01a89950e5a0024485898d0d96003c000804988ce089420c89950c8614343fe88f1088a28b4267846e801f003c4cb40359322266400d8009057a08fc14c8a570069006e117801b132a242c00485a113220224037872d009224c439e8a5104ee18bc3168895131a016c0e8812702be124202dc8bb132a242c1128a77060206042264031801226443658233046a) (q (ReplayFast.packedGroup 6 0x44c5402b8056009c0e7405780120f5a01cc0090071013e0048782808f00245bb404580122922020c009081900ee00489ec806f00243114031932e0d7c15880e4805700ac1fb40098012262a016cbe5131e01545d483ee8057067c013c22f131600044c7401b95062ea4613868104a500665328a7105e5000e00180190b42263a00cc06b1325000e00c80270f92263c3e88041000e01ac4e089930906038c4cb84f505762f94001802d172e12045888395144e01fc4db848907d62ea40d081d5044e32ec259819503ba309c27485510f821f3c00c8b7705ce006c0fb8bfd1322367c58982250c8601dc0388db30062263435e8b2500062ea465d849b07ba00ac0ab81aa8063057468f80370d3e1fe46938b0110f206c41fb81e7033d009e4988998803701ac4c789930a1a29b44e08461044a190c4ca890b107e006c451803b0502040c21d4005932e0d7403589930a1a263c321800504060cb426e805910de01b200cc227003201544c740198fa21f2401388ef11ea1f3c3e28007003200c44c7402d89122ea45cb802d185212044c68b2516261af41e5403180122ddc4e089011326194451486610c1622f4278827b00ae133c53f85370a6a258a00cc06b003100b62448b97072a289c5d4868104a500660038b97072a289c5d482570a2e12243e887c9004e04b44cb88ef059232ec3e2808b1326309c4db8481090612142748aeb131a2c942268b130342154435e82a9133236cc54081d5096606541b684f5131e2ddc52981ed1322342c0e48b19005607dc06685eb058e347c38d89d71a4e033c00c823700bd009e020898e800f001c0358992800f256c4c5806f045e009c2e186bd044e1a2c6678cbb05060a343658ba91a3e17b439f84ef162626646d9808704aa263c5f2806b0082168428d89b7184e06245758aa113222ff40188481090612140038b25169e01d435486970066265c6cf879309e2260427a829b0e2a1c7c0da8a111566126c1028d2703de298c34f8879044206c41fb81e7033d001e1178ccf044e32ec0378b13010e2ea412a89b715d62a840c4898b008236cc4cc80270b861af4345828f05061204241848514062c945a78075062a00cc4cb8d9f1022260427a871f036a00b44ca8d090d6a01ec48f80068063256c4f6402d932e0d7c4cc81f9127e076c026801301ba035406b82b1085612f41d38143170626940348322804f009c4c7898b0012010403b4027804e263c2d04027808e26341478289012207b4328866100be263c365822f0506262c14685ed008e263402e8289130a0364039841b100e26644c881f901a20a3c0138233046a010428d895b0e7e0e3c01688f508fe0d241d786450fba1e043c48333132e18c427882390e020d7c36d803106aa013c193866d009a0bd425e8067027604f4022409192b6263c035864a80e71f5c38886ed0efe13c2023c22f1316120432f841908b222544cc804708b201ac04885a1131d011e4ad8997008e084c1d1830d0d6e0c4a037c055131d01ae4c780091315016e44783d280ab000c4c540478012263a006cccf001900f624d81fa801b32ec3e3800c8063291c42c8046800f1a7c69387f91602016a001c0090006264a000c9911a3e001c01e80311a121a2c66780091326000c59185bd02c6309c10787c7132a1ad45a1898d0c4a0dd45d4808315d62ff444a89991b6610643fe865f0082352400087a10bf222fc45a86cb044e32ec342891f1482108c02a84f50ff22f944558a9713022b646938a2b0ea6079c0378dc712e2367c031818480ab264c32f85a1081a26543968625132e13640318a6507b2209c01c88e506f60ffc373812a806300244c98003131a22544cc83b708321ff411f80010f4221a403585df0756265c26c806307b223940188724807b1a2c66780091326000c0038b230b7a058c613820f0f8e2ea40418aeb131a22546d9899908321ff468f80411a9200043d08b13007a13d41138cbb00aa265468486b50e5a1a145a1891f1482108c3fc8073000e01544ca890b0e5a23c40048993131a10643fe80250d961112039cd9f10f2079c0378dc712e228ac6938ad91302190c33382730d0618d4490403d800e00044cb8009132626342d084190ffa197c01e81bd133e26ac23e847914ca2d3410b8b5e807b00244c9898d004a00f202ac98d112a26641db8092807b10643fe86cb0889009608988a704f1002e203833a800f0024005809b00022644039802513262664003890b0e5a01e42d089ed06022394179838302ce225c272800e804b01040048993133222ec3578079000224c4003802506be1cb41618247102202841d0809d01ea064c185402592161cb402080091326089428686430c8e27b43c18301013a255c04c400b808200f41138cbb00e626445f283b70126342404d86b517fa347c3458ccf1a9200244c980031752309c2d0872d121623c404388ab001628ac6938ad904be260454b837516262d3c32180a4801701046a48d1f01361ad4113899100e60edc0498d090012309c4c9800317520004043808315d61a1448f8a410e5a1a2c66787cb197613a43e38b4309ea0094000809b0012264c00583cd000e028a005c07309ea01046a48d1f01361ad401e822713220edc0498d090012309c4c980031752021c0418aeb0d0a247c520868b199e1f2c65d84e90f8e) (ReplayFast.packedGroup 6 0x1a4179807516be0c54269806312ae2544087881117fa004c01980d313022ba438f824b14821a6c07787f90056079c43c8d9d057617ac06f85f70892284c221801480d3262c02a8ba916262d3c0038d1f000a01f40048c2704aa021c5f289b715d6079414c8d49132600042d0868b00d200240dc899280d30394069806900122e344c940698af2094c01283350f7a342c0064065817a004c072881100a60c5426f82f314ca21d202fc98b053217b400f8009132600044848005131a106432f86cb0032030c18a881f00c601d4408810500260bdc22484b509e212843c38789171d006600c898c803f262c14c86a30e1e017c38786a3003e045c02a8005000e005c268898b1a3e0904089812104621c3c3518009132600040978db3184e2ea45898255010e2f944db8aeb03ca35242d0868b0d96089c4088a2f062a2d3c1798253001a0cd4685401f931a1064365801e80bf17b436584f080772d0c342803a805b00244c985a116ea185401684de809f019406980e4809701f44cb8299052a20440a28ab0800f001c0024049835206ec35a8748807f001c6a4403b923e00d65198a41005100b64cb86af126222ec004899300f2208c1b284eb057604d2013c98b0e8e137c2f6884c800b009c004899300aa143432180050d16333c6138ba9172e0e5424488b9041e1f1c3568aeb17fa0c044c585a10076013c2cd805912b6255c328898d164a2bfc6a486bd1a3e012411480351b3e28cc016808d007e1a2c667871f1302089c65d403f923e29040258a2b1a4e017c2a084df126222ec004899312a2255c2d086430a1a0894010873d044e05443c8844d0fda113c365803e80bf342c05c8b130cf500b63458ccf0012309c02a8ba9172e0e5424488b9132614343218005041e1f1c3568aeb0b42016457f803b12ae013c328898b12b6166c4c68049006a367c35e8b25005a2ff44cc8db309ea01a4589867a806b1a2c6678009184e01545d48b97072a122445c89930a1a190c002820f0f8e1ab457585a100b22bfc01d8957009e19444c5895b0b3626340248d1f04521af46a48b25005a2ff41808095025e2c4c6d9867b006900b6004899300aa190c002868b199e309c5d48b97072a122445c820f0f8e1ab45758bfd060208944c589971b3a0cec0058b1308121a042198aff0002168401d81b90b36256c4c68b250d7a01f433d8299015a08c409780d31b662b340344005800200244c9802d08f2106423e850d0ffa168432180051212174c00588a709b607c45af8533091e1a8c10c400580aa00244c9802d0a1a285420c87fd08f211f41dd8005133100b64c580031316022c14c806b052200b43fd805f00da002402a8b9709122f9400d406d80da265c00489930c8601542868d331a6a0124128824f0f521ebc3288497138a171a036c05f1b3e002402a8d1f1a922ea45cb8395091222e412b84f90d02065c6138aeb0316333c57f8229146601b4589898b00aa263435e8b25001212245cb8c2717522f945a8406d9b3e1a2c667820715be092c520802900da1a2c08e8227093501b66938a2b0095017e00489930116262c14c8055131a347c6a486bd164a2ea45cb8395091222e412b84f90d02065c6138aeb03160894667833b001602c40dc812f162610241188db3150202b457f822901a62b3401a8be516a100d63458ccf040e2b7c1258a4108461fe401581e70ea628ac693811d044e126a016c0091326022c4c58055131a347c35e8b2517522e5c1ca84891172095c27c8681032e309c575818b044a333c016800b162608c45408bfd15fe08a433d805e805b00244c98055005a266468f8d4917522e5c24486810c8608944cb8d9f057601c401a8a330052290448f806d17ca006a036c0550012309c5d48b97072a122445c84f90d02065c575868b199e2bfc38f8981044e32ea035c98b0012264c0458055131a1ffc68f86bd164a2ea45cb8395091222e412b84f90d02065c6138aeb03160894667806b00162c4c1188a8115fe08a402f8be516a101ae4c58009132601544c687ff005a266468f8d490d7a2c946138ba9172e0e5424488b909f21a040cb8aeb0c8608943458ccf132e367c15d8071006a28cc0148a41123e089c65d8aa10e3e26045898a8080bf347c6a4868b199e081c56f824b1482108c4c58d1f0532352400489930a1a089434589090676002c05888a7037207c40978409046215c42b68db3015a034c06c8acd0ff200ac0f387531456349c56c811d1a16126c39686470d3210dc37586e30ee61bb42608884806b347c02a800917522e5c1ca84891172095c27c8197184e2bac0c5868b199e06a45508227197500b60048993044a22ec2a08035125e06cc42685028053367c4cb89991b6613d402f40058012264c23c80550832285423e850d008a1ff41dd8db30902255c42a85a1008235245898ccf184e00b45f28ba9172e0e5424488b9136e2bac340825315fe265c15d84f50312190c1128d9f0d1601c4034806b16a22c8c24c8d1f035228cc3fc802b03ce21e4520891f07ea1c7c68589810e5a00a465d8bfd02da0012035cb3b091609b455486a30f4e12ea034cd490d16333c1038adf034628cc3fc802b03ce21e45208d1f0495019e5cb868080bf1fe412c802a801f003c0b340499396012202ec99901910096076802480b3002402a80968003))) (q (q (ReplayFast.packedGroup 6 0x1c1128005086e265200bc3f50bc20a4c39d8165082e051c20285271a921b9435a8963197600bc45d8016801f00144ca80070012264c11286470026242c00786fa802f26045198ad911d600a200ac6fb0012264c321850d044a265423785d101121f7c35d400f886e05ac20887150515002e002899512161bec00380130012264c32386430a1a002c00b80070016367c00289950012264c48586fb002601545d48b97072a289c12b8c270912145c033819715d6062c32386430a1a0894684868b199e1f6451a8d49001e0fd435a88c3042a00843cd802f0dd2194424b8014802f178414980170ca2008200bcd9f000a26540048993000e004c02a8ba9172e0e545138257184e122428b8067032e2bac0c5864712161684321850d044a262c35e8d090d16333c0aa80371a9211e45928b1315020fd435a88f1042a00bc24b86e5002b28cc65d80610051004e004899312ae1984023400b800a265448586fb0012264c112800b086d001e0008005132a1cb4113800680230024613805517520402007c05517521a040048c270865001e365800f000a265435a8009000e36cc65d803f13163424613868b00aa2ea40088a0d17fa1f2c27480130ffa2c9468f81630b7a1ab45898aeb0029004e3458ccf0012309c65d805517521f2c27487c7000a265448588f10d6a34244c98445002e347c0418b4315d61a1448f8a410d3600940144011801e00144ca890b11e211244c5800900fa001c6d9803f184e01545d4802312c62c9420885bd03ea10dc21c86fb053e2c4c0298b4f01ca0344268819715d600246138cbb00aa2ea412b84e9000a265435a8d090d1610cc008400f800a2654004899300322ff4613801315d61ad4003803f0a1a011468f800e803300140048c2700262bac4c989950d6a001c48585a1007e255c4a88bfd00320014478812100aa26a400489930c86143436589950832197c3fe862508ce166c2b38807091a126410e84e10cf20bcc1bd84fc8033347c007401380aa2ea400b8082801f0014684868b0012309c65d80551752005c12b84e906ea36cc4c5800d152e2c4c1054007801e001c36580091326168400289950e7a213c272890b00262ccc4a8895700322654004899300aa11040b387990f3a15d430640198012264c2d08005132a1cf4498873900aa22ec430844d0aca105c1e488070eea1c441bd8342800f001400780190012264c4ca890b0026168400e8005001e00244c98995000e2cca00ec6fb08821cf4411844d125e0f22003c009132625444ab88bb0b421cf421b816b10be10440034019932a242c4788448802f01545d480508027219442e845e801f00244c9850d001d004668f800c801f00244c98999000a26542d0873d0012264c4cc8005132a004c599895112ae1ce402a88bb1046005c4cc88230012264c002899500262ccc4a8895700aa22ec48585a1125e110437d86af0f321e7400789990012264c02a84e50aca16dc283400f8302003c0b584110022225a00bc0170832197c532855d0072216c4ac866f10ce124c24e8ac6802f266440a8997000a26540098db1121600fc4788119044e0024613805517522c942de808315d600144ca86b504ae20546cf8d090d16333c65d84e90f8e1a140178a330ff200ac0f388791482347c48f401584162d3c0b8800c8027001439689948023186c21640078012264c02a855f0c32158a002c98b000a001c14c8015132e007c5ce801d0022266403c86af011a24c401380190002262c0038299003a001400a801f002201e44cc802712621abc03e8997173a00244c9864306be16843658235002e001c0028001003e00544cb835f046a1b2c113898b003a00444cc893100aa023435780791b6200246138ba91626074c043848904aa00b44c58007003a01540028015132e007c5ce82330012264c321850d0b4210642338a850b36225404f805d08f21ac435482bb05e6264411a8315079e004a016cb4f032e2bac1c98d1f173a0a646a4868b01ea12f40c98231008617b40408d0b001a10ca00bc81108520c0c14885ed019621340a4802c8023005c03e899706be08cc14c82bb06aa08d41b3836b0026004415f804f0095007602a8005002a265c00f8b9d0012264c321850d0b42263420c865f008a05cc42a856112ae147c3fe86cb1436185c388838f0039007e4c582990252048c0a0813f0466109a00cc2c9010a023c39082410bda176a009c997057601f40ed829908520bbc367804d0026053c1d38030802b174c00a80190012190c4c94019844e00cc00489930a321b244538b8d080a05a45b84015800224240048993003e006400a82410e8e262c14c800500fa012400a801f0012264c000812f1b66106411a8429062a0bcc1138068809301243fe805f062a204202fc0091326197c4c582f314ca11642548a9101c9012600a8009132600040978241044e007c6d9806905e60c544084019931a106432f87fd0032030c0318075020a0bdc019c009004a264a00ac01f0012264c000812f1b6624244c5800705321684002805f00fa1b3c1138065002a104432184db043201a45af4015931601545d48b130012264c00280010b42001c14c805f00fa1b3c0328b4f164a1a2c68f8255184e021c5f28189136e2bac667822719762a8402486cb002e1af42f6801f025e36cc4cc89091a92) (ReplayFast.packedGroup 4 0x1e00489930cbe299402b4003800a26543968009132614344c5800f01d6001c00180091721001e365898b1a9201540048993000e089400289950c86143400784cf08de175c005844314fe26a400085411b6611245898c2717522e5c1ca8a2704ae122428b8067032e2bac1c9890b0d7a342434584390d460d445178b251502347c006400f80aa00244c98007044a00144ca800b08861124589844117522e5c1ca8a2704ae309c244851700ce065c575818b13161af4684892f001e02c420b814708ce367c6a48b2515020fd435a8963005e22ec51980291482347c48f400f800a26540058441125e0bcc5f280051a1200246138055000e2e5c1ca8a2709122ea428b89930002019c0cb8aeb00360fd44ca87391b66089422184491626095c0c5898b0d7a1ad4354802f09e228bc3f78227164a35245a880b90079002e0058007000a00244c985a1132a242c3238013002a133c49784db1b3e1bec02a8ba9172e0e545138257184e122428b8067032e2bac0c586430a1a0894684868b199e003c0fe844900b2005c00380091326016402a822503fa11246cf8ba9172e0e545138257184e122428b8067032e2bac0c5850d000a34244ca868b199e1f646a48019082203ec3748cbb0d0a2a844c086b512c62b640cd88bb15ea00d200cc0091326)) (q (ReplayFast.packedGroup 3 0x276436580010006263402a8009000a265444a86b51a3e35245d48b230b7a095c6848c270ba6367c0418aeb0316089c01d40018002000c0038d49044e00240028995131a106440389930c4a347c02d80051a12265435a868b199e0024613805517522c8c2de8257197613a43e38b43132616844c68b130cbe10643fe87a10082242c39688f1112a36cc5fe808315d61a14006891f0022290401b8b3b1672049425b869b0052122c25a84c100c61e5a003c0091326190c286800708de0894001898d000a265448584190ffa1cb44788444800f000c4c680091326119c2678007044a00144ca86a90ffa069451786a10891) (ReplayFast.packedGroup 0 0x263c1178005132a00244c98003131a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804000080a0000040a0001000000004000800084008000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804000080a0000040a0001000000004000800084008000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804000080a0000040a0001000000004000800084008000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 75, 86, 91, 107, 122, 156, 173, 175, 182, 205, 207, 215, 234, 243] 0x804000080a0000040a0001000000004000800084008000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 37 ≠ false
    have hv : Q7.OrbitH7.ext p d 37 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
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
    exact (j6.mp hpred)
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
