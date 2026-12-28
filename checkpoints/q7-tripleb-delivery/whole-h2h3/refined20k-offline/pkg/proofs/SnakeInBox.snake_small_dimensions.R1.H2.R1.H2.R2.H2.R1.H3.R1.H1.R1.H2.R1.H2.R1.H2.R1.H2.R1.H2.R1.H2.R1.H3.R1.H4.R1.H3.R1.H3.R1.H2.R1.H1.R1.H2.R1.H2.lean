import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2b3)) (leaf 0x1762d459893)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x16224447889) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12789e))) (.fork (.fork (leaf 0x101147) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1c22844f899) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xee19c23827) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ca38c62865)) (.fork (leaf 0x11419b) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xba1340e80d)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xd619c31823) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ae27c4c897) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xea1cc32855) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x2023e460881)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1141bf)) (.fork (leaf 0xde1ac2582b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ba35469855)) (.fork (leaf 0x19a2744888d) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xda19426845)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(start h 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(bitC h 12 1 3 (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1021842f85d) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f23646a8c9)) (.fork (leaf 0x16a2644a893) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x19e3346588b)) (.fork (leaf 0x1e61dc39853) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x16629451883) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xf21a433829) (leaf 0xced96242))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1d239464869)) (.fork (leaf 0x1422744a81d) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c234466851)) (.fork (leaf 0x15226444809) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x14227c1081f)) (.fork (leaf 0x1622bc558a7) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1f22e45b899)) (.fork (leaf 0x1ca1b432845) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1101df)) (.fork (leaf 0x1b22844c889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x19e32c6388f)) (.fork (leaf 0x1ee1dc39837) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x79072)) (.fork (leaf 0x1d22e454889) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe21b43282d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fe3bc758af)) (.fork (leaf 0x17e27c4781f) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x19e27c4788b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x2023f44087d)) (.fork (leaf 0x1622bc48831) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17a2e45a835)) (.fork (leaf 0xbe16c2781f) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c23646b899)) (.fork (leaf 0x340580a012223846010) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1b232462889)) (.fork (leaf 0x1021c437869) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1c22844e899) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xf21a433865) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ea39452865)) (.fork (leaf 0x1ba2744d88d) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1a233c66891)) (.fork (leaf 0x14624c41803) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17a2b44682d) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1722dc5a899)) (.fork (leaf 0xda1a432825) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1be36c6b89f)) (.fork (leaf 0x13225c4a889) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1a233c6388f)) (.fork (leaf 0x1ea1d432855) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x4e01c)) (.fork (leaf 0x15229c52889) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x18e31461883)) (.fork (leaf 0xe21b43582d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1da3ac668ad)) (.fork (leaf 0x17e2844f88f) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1ea3746a895)) (.fork (leaf 0x11518d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xf61cc2d853)) (.fork (leaf 0x1e22c4578ad) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x16e2cc53897)) (.fork (leaf 0xce19431823) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1f636c6585b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1a2334658c5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x15a29451825) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1d21a432829) (leaf 0xd259d338))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x1f63bc758cb)) (.fork (leaf 0x13a2544681d) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ae35469853)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x131832))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x620bc1682b)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d6394718c3)) (.fork (leaf 0x1762744d88b) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1de33c6384f)) (.fork (leaf 0xfe1ec3986b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x12620c09803)) (.fork (leaf 0x1762b45588b) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1ca354648c5)) (.fork (leaf 0xe21bc3584f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x103145) (leaf 0x1ee3d479873)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee3646b897)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x110619268))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1ba3544e895)) (.fork (leaf 0x1622b448831) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 93 [94, 95, 125] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2bb)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xfa1742681d) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1a224446889) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1a232463889)) (.fork (leaf 0xde19c2782f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14227c48821) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x398370680ce18823026) (leaf 0x120810))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1d239452865)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x2022043f841) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xe61ac31843) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf21d432835) (leaf 0x12b826))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x2023045c8b1)) (.fork (leaf 0x1d61ec3582b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ba3646a855)) (.fork (leaf 0x19a2744680d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xbe16c2784b)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(start h 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1722dc59837)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x102131) (leaf 0x1f63746d85b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1d63346588b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1822fc5b89f)) (.fork (leaf 0xe21a432849) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x13623445883) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xea1941a825)) (.fork (leaf 0x17e2c45782f) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1822e45a899)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11e80c))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x2023846f8d1)) (.fork (leaf 0x17627c4e89b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1de33c6584f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x640a813024043084)) (.fork (leaf 0x15e2b45588b) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ca334628c3)) (.fork (leaf 0xfa1b42682d) (leaf 0x12681c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023c4778d1)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x19e27c4780f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1da3345688d)) (.fork (leaf 0x1622b454831) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 91 [92, 89, 27] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(bitC h 23 0 0 (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x17a2d452895)) (.fork (leaf 0xfe17c2781f) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1f23646b899)) (.fork (leaf 0x1a625449883) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xee1d439853) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x14227448821) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0xe21a433849) (leaf 0x121892))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e23a472869)) (.fork (leaf 0x1ba2744d81d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c2344668c9)) (.fork (leaf 0x110a1f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xb615429813) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1822e45b899)) (.fork (leaf 0x1ca1a432845) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1be35c6785f)) (.fork (leaf 0x1422644a889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1be3446784f)) (.fork (leaf 0xfe1dc39867) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x5b036)) (.fork (leaf 0x1622a452889) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1c631c61883)) (.fork (leaf 0xfa1b43584d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1e23bc758cf)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x15e27c4888f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xde1ac33863)) (.fork (leaf 0x1622bc54831) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(conC h 7 (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x17e2dc53897)) (.fork (leaf 0xe619431843) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ba36c6689d)) (.fork (leaf 0x13e2644b893) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ba3446688d)) (.fork (leaf 0xf21d439835) (leaf 0x12a824))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x2023fc60881)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1d61b43584b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1ba2744681d) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e635c698c3)) (.fork (leaf 0x19a2744688b) (leaf 0x105e04406))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xea1cc1a833)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xee1a433847) (leaf 0x11f80e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1e63ac71863)) (.fork (leaf 0x17627c4d88b) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1be33c4784f)) (.fork (leaf 0x1f61ec3585b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1322240c809)) (.fork (leaf 0x1d62bc558a3) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ae33c648c7)) (.fork (leaf 0xfe1bc35867) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1822844f89d) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x11218f) (leaf 0x11161b268))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x14227c4e89b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 91 [95, 83, 75] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2b7)) (leaf 0x1762dc598a3)) (.fork (leaf 0xba1542681d) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1c23646b8d5)) (.fork (leaf 0x14224446889) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1111c7)) (.fork (leaf 0xfe1bc3384f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1822844f891) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1822f45d8ad)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1ba2844e89b) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021fc2f83f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xda1341680d)) (.fork (leaf 0x1d62ec558a3) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xe619c31823) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1ba3546685d)) (.fork (leaf 0x16e27c4b893) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ea1d439865) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x2023c460881)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2023045e8b9)) (.fork (leaf 0x1d61bc3582b) (leaf 0x124818))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xde19c27847)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(start h 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1722dc59897)) (.fork (leaf 0x1021842f821) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x1b23544c859)) (.fork (leaf 0x16a2744a893) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1d6334658c3)) (.fork (leaf 0xe618c29833) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1c629c51883) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1d21a433849) (leaf 0x122814))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1ba2844e88d) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e234466851)) (.fork (leaf 0x1922a444809) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xda19416825)) (.fork (leaf 0x1de2c4578a7) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1f22e45b839)) (.fork (leaf 0x1ca1d432825) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x116a2b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1be33c6588f)) (.fork (leaf 0x106a0b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x610a212422843084)) (.fork (leaf 0x15e2b4558a3) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1aa324628c3)) (.fork (leaf 0xfa1b43282d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1de33c5786f)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1822c4568a9) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 91 [92, 89, 75] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1722d44a835)) (.fork (leaf 0xfe17c2d81f) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1f23646b8c9)) (.fork (leaf 0x13625449883) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1d234464889)) (.fork (leaf 0x1021c434851) (leaf 0x128820))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1822844e891) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x17a2d45689d)) (.fork (leaf 0xd219c32829) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c2344678c9)) (.fork (leaf 0x18628c41803) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x4207c0e81b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1722dc5a839)) (.fork (leaf 0xea1a432845) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1722644b889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1de37c688cf)) (.fork (leaf 0xf21dc39867) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x5602c)) (.fork (leaf 0x1722a453889) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c631461883)) (.fork (leaf 0xda1ac3284d) (leaf 0x12589a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1da394668ad)) (.fork (leaf 0x14227c4781f) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ea35462895)) (.fork (leaf 0x15e2444788b) (leaf 0x133836))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xd219c32863)) (.fork (leaf 0x1822c4578a9) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 90 [92, 74, 26] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x16e2cc53837)) (.fork (leaf 0xd619431843) (leaf 0x11a804))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1aa2744a815) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ba3346584d)) (.fork (leaf 0xf21d439865) (leaf 0xeadce252))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023fc78881)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1d61bc3686b) (leaf 0x123816))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x19a2444688b) (leaf 0x105603262))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1622bc1882f)) (.fork (leaf 0x15e29c4782f) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1f62f45d8b3)) (.fork (leaf 0xee1bc34867) (leaf 0xc4581300))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e6394718c3)) (.fork (leaf 0x1762744d81b) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1de37c6788f)) (.fork (leaf 0xf61cc3585b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x18620c21803)) (.fork (leaf 0x1d62b45588b) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1aa33462845)) (.fork (leaf 0xe21bc3384f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3cc59873)) (.fork (leaf 0x14227c4e899) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1ee35c698c7)) (.fork (leaf 0x10d18f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1be35c4f897)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2bf)) (leaf 0x1e62dc59893)) (.fork (leaf 0xc217c2d81f) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1b235c6a859)) (.fork (leaf 0x1a228448889) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1d232463889)) (.fork (leaf 0x1de1bc3382f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ea3545a875)) (.fork (leaf 0x1c22844f821) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1da39452865)) (.fork (leaf 0x1ba2744d895) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1c2344678cd)) (.fork (leaf 0x14622c41803) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xba1540e815)) (.fork (leaf 0x17a2c45688d) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1ca19431825) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1ae27c4b817) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfa1d432835) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x7)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x202304588a1)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x14227c4d88f) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1b235462895)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xba16c2a853)) (.fork (leaf 0x1822c4578ad) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(start h 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1722dc53897)) (.fork (leaf 0xe619c32863) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1f637c6d85b)) (.fork (leaf 0x16a2744c895) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1d633c658c3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x110a1f)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xf21a432849) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1ba2844e81d) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x15623c45883) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xde19c17827)) (.fork (leaf 0x15e2ac5388f) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1f22e45a899)) (.fork (leaf 0x390360680ca18822024) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13e2744d81b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1be33c6384f)) (.fork (leaf 0xfa1ec3985b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762b4558a3) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1aa334648c5)) (.fork (leaf 0x10316d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x2023c4688b1)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1822c456831) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(bitC h 53 0 1 (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ea2f45a835)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1b235c4c859)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b633c668cb)) (.fork (leaf 0xf61dc39833) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1c22844e821) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1141bd)) (.fork (leaf 0x1d21c434867) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x17a2844e895) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1a233464851)) (.fork (leaf 0x15224444809) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe615429843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1ca1d436865) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1b22644a889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1de3446784f)) (.fork (leaf 0xee1cc33837) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x6a054)) (.fork (leaf 0x1722c454889) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1c632c61883)) (.fork (leaf 0xda1ac2682d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1e23bc678af)) (.fork (leaf 0x13e26c4781f) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x19e2bc4888f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x2023c440871)) (.fork (leaf 0x1822c457831) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 90 [94, 122, 26] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(bitC h 29 1 3 (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ee2dc53837)) (.fork (leaf 0xe61ac33863) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1c23746a89d)) (.fork (leaf 0x1ae2644b893) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x19a3144684d)) (.fork (leaf 0xfa1d439855) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x2023e478881)) (.fork (leaf 0x16a2b452825) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1d61bc35863) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x10813f) (leaf 0x1f63ac5586b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3a43c86d0d41a630849052)) (.fork (leaf 0x19a2344580d) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1722dc1c837)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xee1bc33847) (leaf 0xc658523e))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1d239471865)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x104a07) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x19222424809)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ae31c61847)) (.fork (leaf 0xde1ac3382f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14227c4e821) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x12223c46889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1f636c5d89b)) (.fork (leaf 0x16e2d459893) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 105 [106, 109, 97, 121, 73, 41] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2b5)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xc21742a81d) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1a224447889) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1101c7)) (.fork (leaf 0xde1ac2782f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x105147) (leaf 0x1f23d4728b5)) (.fork (leaf 0x14227c4c821) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1822f45d8b5)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ca38c52865)) (.fork (leaf 0x1422744d895) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1021fc3b86f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x13a2340e80d)) (.fork (leaf 0x1d62bc5582b) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xe619c31843) (leaf 0x11b806))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xea1cc32835) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2023c470881)) (.fork (leaf 0x10e1a5) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x2023045f8b1)) (.fork (leaf 0x1d61bc3584b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1aa34c62855)) (.fork (leaf 0x19a2b44888d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x10c159) (leaf 0xea1942a845)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(start h 2 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(bitC h 43 0 5 (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17e2e45b8b3)) (.fork (leaf 0x1021842f859) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1b235464859)) (.fork (leaf 0x1aa2644a893) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x19e3346584b)) (.fork (leaf 0xf61cc29833) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1c629451883) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1d21e434867) (leaf 0xcf597242))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1d239454869)) (.fork (leaf 0x17a2844e88d) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e234466891)) (.fork (leaf 0x19226444809) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x7a0d416825)) (.fork (leaf 0x1622bc5388f) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1722dc4c839)) (.fork (leaf 0x1ca1b432825) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1141df)) (.fork (leaf 0x1b22e44c889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x19e32c6384f)) (.fork (leaf 0x1ee1dc33837) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x2102202402803004)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x19a324628c3)) (.fork (leaf 0xfa1b43284d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1de3ac678af)) (.fork (leaf 0x1be27c4781f) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19e2bc4788b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e22c457831) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 91 [92, 89, 95] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1722d452835)) (.fork (leaf 0x1be17c2d84f) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1c23646b859)) (.fork (leaf 0x12e25449883) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b234464889)) (.fork (leaf 0x1021c436869) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1422744c821) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xd219c32849) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13a26c4681d) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1a233c66851)) (.fork (leaf 0x18624c41803) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1ca1b434865) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1be36c6789f)) (.fork (leaf 0x1422644b889) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1a233c6384f)) (.fork (leaf 0x1ea1d432835) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x4f01e)) (.fork (leaf 0x1622a453889) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1a631461883)) (.fork (leaf 0xfa1b435865) (leaf 0x12581a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1be2844f88f) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1ba3544a855)) (.fork (leaf 0x13e2444788b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x20238440861)) (.fork (leaf 0x1622bc56831) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 90 [92, 82, 26] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ee2dc598a7)) (.fork (leaf 0xe61ac32863) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ba344668cb)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023fc778df)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x17e2ec5789f)) (.fork (leaf 0xde1b43584b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f63bc7586b)) (.fork (leaf 0x17a2744a81d) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b635c698c3)) (.fork (leaf 0x15a2444688b) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1622b41882d)) (.fork (leaf 0x1de2bc5388f) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x17a2ec5989b)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d6394718a3)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x19e31c4784f)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12e82c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x14620c11803)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ca354668c5)) (.fork (leaf 0xe21bc3582f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc69873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x110619430))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1ea3545a895)) (.fork (leaf 0x1e22c456831) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 91 [89, 83, 123] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 93 [94, 89, 77] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2bd)) (leaf 0x1762dc59833)) (.fork (leaf 0xc217c2d84f) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1b235c6a899)) (.fork (leaf 0x16228448889) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1b232463889)) (.fork (leaf 0x1de1bc3384f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1822844f821) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x120890))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ea3b472865)) (.fork (leaf 0x17a2744d895) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1a233c668c9)) (.fork (leaf 0x12622c41803) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xc214427811) (leaf 0x7a0d40e815)) (.fork (leaf 0x1da2c4568a5) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xe61ac31823) (leaf 0xb956b236))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfa1d432855) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x85)) (.fork (leaf 0x16e2bc53827) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x2023045c8a1)) (.fork (leaf 0x1d61ac2582b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1da3ac728ad)) (.fork (leaf 0x14227c4d897) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x19a2b44680d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x1a233c2884f)) (.fork (leaf 0x1622bc568a9) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(start h 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xd619c32863) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x104131) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1aa25449815) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1d63346584b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x129822))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x10ea1b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1822fc5789f)) (.fork (leaf 0xe21a432829) (leaf 0xd159b244))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f63b47586b)) (.fork (leaf 0x17a2844e81d) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ae354698c3)) (.fork (leaf 0x13623c45883) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622bc4782f) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11e88c))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x2023846e8d9)) (.fork (leaf 0x1b627c4e89b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x19e32c4784f)) (.fork (leaf 0xfa1ec3986b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ca354628c3)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0x12689c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x2023c4748b1)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1be3646b897)) (.fork (leaf 0x19e2bc4780f) (leaf 0x134838))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1822c456891) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17a2d44a835)) (.fork (leaf 0x1be17c2781f) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f23646b859)) (.fork (leaf 0x1a626c49883) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x19e334658c3)) (.fork (leaf 0xea1cc29833) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023e4748d9)) (.fork (leaf 0x1822844e821) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x10f1bd)) (.fork (leaf 0xe21a433829) (leaf 0xcd593242))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1422744a88d) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e2344668c9)) (.fork (leaf 0x13224444809) (leaf 0x130830))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1822e45b839)) (.fork (leaf 0x1ca1a432825) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1722644a889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1de3446788f)) (.fork (leaf 0xfe1dc39837) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x6704e)) (.fork (leaf 0x1722a452889) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1a632c61883)) (.fork (leaf 0xfa1b43582d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1e23bc758af)) (.fork (leaf 0x13e26c4b81f) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x19e27c4888f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xee1cc33863)) (.fork (leaf 0x1822c457891) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 90 [94, 74, 26] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(bitC h 29 1 1 (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x16e29c4b837)) (.fork (leaf 0xe619431823) (leaf 0xb5563234))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1c23746a8cd)) (.fork (leaf 0x16e2644b893) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ba3446684d)) (.fork (leaf 0xfa1d439865) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x10614b) (leaf 0x2023f478881)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1d61b43582b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x27c2f82003f0740d81701e) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e635c69853)) (.fork (leaf 0x19a2b44688b) (leaf 0x106605262))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xee1cc1b833)) (.fork (leaf 0x1de2bc4782f) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xee1a433827) (leaf 0x11f88e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de33c4784f)) (.fork (leaf 0x102a03) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x15222414809)) (.fork (leaf 0x1762bc5588b) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ae33c638c3)) (.fork (leaf 0xde1ac3384f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1c22844f89d) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x11318f) (leaf 0x11161b434))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 15, 95] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2b9)) (leaf 0x1762dc59893)) (.fork (leaf 0x1ba1742a81d) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x16224446889) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x19231c62889)) (.fork (leaf 0xfe1bc3382f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c22844f891) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1822f45d89d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xc8589310))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ea3a472865)) (.fork (leaf 0x1422744d81d) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1c61cc33863) (leaf 0xb8569236))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xea1cc2a835) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x20238460881)) (.fork (leaf 0x16e2bc548a7) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2023045e8a1)) (.fork (leaf 0x1d61ac3184b) (leaf 0x124898))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ba3646a895)) (.fork (leaf 0x15a2744680d) (leaf 0x10960b414))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xba16c2684b)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(start h 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ee2e45b8b3)) (.fork (leaf 0x1021842e851) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x2602c0380400620b816028) (leaf 0x1be3746d85b)) (.fork (leaf 0x1aa2744a893) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1d636c668cb)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1d21a433829) (leaf 0x122894))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1de3b47586b)) (.fork (leaf 0x1422744681d) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1a233448851)) (.fork (leaf 0x11e23445883) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xb215422815) (leaf 0x15a29416825)) (.fork (leaf 0x1622bc5382f) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1822e45a8a9)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x2023846f8d9)) (.fork (leaf 0x13e2744d88b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1de33c6588f)) (.fork (leaf 0x1021e42c839) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x2402803004003004)) (.fork (leaf 0x1762bc568ab) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1aa334628c3)) (.fork (leaf 0xda1942682d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xca15424845) (leaf 0x114a27)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1b235c69897)) (.fork (leaf 0x15e27c4780f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e22c4568a9) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 91 [92, 89, 123] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(low h 24 [23, 22, 20, 32, 56, 88] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ea2e45a835)) (.fork (leaf 0x1be17c2d81f) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1b235c64859)) (.fork (leaf 0x16625449883) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1d236464889)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1288a0))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x112a23)) (.fork (leaf 0x1c22844e891) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1d21a433865) (leaf 0x121812))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1e23a4728a9)) (.fork (leaf 0x17a2744d81d) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e2344678c9)) (.fork (leaf 0x10ea1b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xba16c0e81b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1ca1d434865) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1be35c6789f)) (.fork (leaf 0x1b22644b889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1be3446788f)) (.fork (leaf 0xf21dc39837) (leaf 0x12c828))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x5702e)) (.fork (leaf 0x1d22a453889) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x19631c61883)) (.fork (leaf 0xda1ac3282d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1da3345686d)) (.fork (leaf 0x1be2844f81f) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ea35462855)) (.fork (leaf 0x19e2444788b) (leaf 0x1338b6))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xea1cc32863)) (.fork (leaf 0x1e22c4578a9) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(conC h 6 (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ee2dc59837)) (.fork (leaf 0xd619431823) (leaf 0xb4561234))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1a23346288d)) (.fork (leaf 0xf21d439855) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023fc70881)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1d61ec3686b) (leaf 0x123896))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1f63ac718cb)) (.fork (leaf 0x17a2744681d) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b635c69893)) (.fork (leaf 0x15a2744688b) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x720dc1a833)) (.fork (leaf 0x1de2bc5382f) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1f62f45d89b)) (.fork (leaf 0xde1a433827) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e6394718a3)) (.fork (leaf 0x17627c4d893) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1de37c6784f)) (.fork (leaf 0x1f61ec3985b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x12222408809)) (.fork (leaf 0x1762bc558a3) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1ae324638c3)) (.fork (leaf 0xe21bc3382f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x14227c4e891) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x11018f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1ee35c5b897)) (.fork (leaf 0x10e1b1) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x63e)) (leaf 0x17a2e45a895)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1a22c448889) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1a232462889)) (.fork (leaf 0x108a0f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1822844e899) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x17a2ec5689d)) (.fork (leaf 0xe21a433865) (leaf 0xca58d240))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ea39462865)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1e2344678cd)) (.fork (leaf 0x18622c41803) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe214427811) (leaf 0x13a2540e815)) (.fork (leaf 0x1622b44682d) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xda1a432845) (leaf 0xba56d236))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1de344678c7)) (.fork (leaf 0xea1942a835) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x87)) (.fork (leaf 0x1111a7) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe21b435865) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1be2844f89b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1b23544a855)) (.fork (leaf 0x10e18d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xea1cc2a853)) (.fork (leaf 0x1622bc56891) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(finish h)⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(forced h 2 1 (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0xce19431843) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1aa2744c895) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1d633c6588b)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1d21a432849) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1de3ac7186b)) (.fork (leaf 0x17a2744a88d) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ae35469893)) (.fork (leaf 0x19623c45883) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xee19c1b827)) (.fork (leaf 0x1de2bc5582f) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1722d44c839)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1762744d893) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1de33c6388f)) (.fork (leaf 0xfa1ec3585b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x11620c05803)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ca334648c5)) (.fork (leaf 0xe21bc35867) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x102145) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b235c63897)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1de33c5788f)) (.fork (leaf 0x1e22c456891) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ea2d452835)) (.fork (leaf 0x10c15f) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1c23646a899)) (.fork (leaf 0x13a2644a893) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d633c668cb)) (.fork (leaf 0xee1cc29833) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x14e29451883) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1161bd)) (.fork (leaf 0xf21a433849) (leaf 0xce595242))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1f23a472869)) (.fork (leaf 0x1ba2844e895) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1c234466891)) (.fork (leaf 0x19224444809) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1422741081d)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1722dc54839)) (.fork (leaf 0xda19422825) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3bc3f8700df1b43384f05e)) (.fork (leaf 0x1722844c889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1a233c4784f)) (.fork (leaf 0x1ee1dc39867) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x6b056)) (.fork (leaf 0x1d22c454889) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1c634c61883)) (.fork (leaf 0xe21b43284d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1be27c4d81f) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x15e27c4788b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x2023e440879)) (.fork (leaf 0x1e22c457891) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 90 [82, 122, 26] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(bitC h 29 1 4 (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xd619c31843) (leaf 0xb6565234))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1c23746689d)) (.fork (leaf 0x16e27c4c897) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ba3344684d)) (.fork (leaf 0xfa1d439835) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x2023e470881)) (.fork (leaf 0x1ca2b452825) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0x1d61ec3786b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x10f1d3)) (.fork (leaf 0x15a2744888d) (leaf 0x107607262))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x20230440841)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1f62ec5989b)) (.fork (leaf 0xee1bc33827) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea39471865)) (.fork (leaf 0x10f19b) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021f43685d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762bc5582b) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ae33c63847)) (.fork (leaf 0x1de1bc35867) (leaf 0x12781e))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1822844f899) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x14224447889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1762d4598a3) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d7a18bc42d06210c565aa8797020e1e52189c8fb13fd0c465b0855d05e50c3e0d082d91236238c4a3430d8ece228c3e687c486171f343e88b6c86133e2c24b8f8c860f3f442a88fd2860b261c5f7898486073f840d88fe2818303dc0d040198032030217fc98d131e2db217ec0f503410bee5aa8795180a1e4a17cc8fb12f90bce5b0823105e50bd64bf8c1b12f90b0e1618b5c85e7150c29742e9836215a205dc0bb16b2193c5af40bf96b22d7c32780be85cf068416c88f9130902c6058863716b901c6234847100e2124c0c842cf864e0b3a09cc9f7027227f2171c19b09050b7e3f287eb05a10b6e43382d99322262c0d042d78b8626444a342d58ac22c545ac42d1940e0b42169c3a107460612161c2c313be0b4650581a0859f0c840c240b9817209ba166c55d0abe2112165c14f02a20642163cb0d15fa14ba162c9ab135e0632161cb5d13b604fc4ef42c18e9215745ac42bd9ffe403a0eac1d51c990aee0ea8e4a8573075472442b183aa391a14fc1d51c8904de09b8d62852b04dc6b04293826e357a143c1371ab90a1609b8d5a833f067c6aa424b833e354a121c19f1aa108be0cf8d4e8457067c6a641c5838a34da114c1c51a69089e0e28d32844b07146984223838a34ba10fc1ef199d08660f78ccc841307bc665420783de3322102c1d31959076e0ed8c9c8407076c64d41df83be323a0fbc1df1919073663f81f7039a31c2100c1f718d907f65a785f283f72d3417f40bf969a02fa039cb4d00e507e65ab87c717de1f120fac7cb0e6a1e6a0f0c7050e0e2db2034c06900c6019c37388b916ad07660a38b5283ab39040008e42839f2134427885110a606844cf89a316d9072e0fe8b56838f19345af41c59a56069c696419f9a92352c0cec19d0e96067c5ac419d833a2d5a0ddcd39174e34ea09bcd5703563562093ccff024e3402005c00b1a2233fc68081bb0016078c0f78d11026e32fc6678ce10016344c67b8cea8377334c5ce8cd4826f340467f8cb5172632da005c1f9026e07bc66881e31986078465981db1946071c0e281cb039e07540dd800b201a402c619400b801631020ddc1bb189d07560ea8c58839f073c63341cb839631da0e2c1c5190d071e0ec8c94826f07bc0f181d303b6077c6728ce719a633546678cbf198232d465b8caf193a323c09b81cd038e31bc6388c6b18be02cc62e413798fe31e463d813703e907e667d8cea83ef07dc62d81a318b907de0e38c5e83eb1b645a941ef998a06a466341e383a6078465841d383c607bc0e981cd038e32046418c7b18de31c46358c5f015631720f7c1df1921078e0ed8c9e83c307840ef81d9192507860ed8ca083bf32240018c8a83b7325c0d28c9883b307140e98c84838b072c0e28c748397073c0e58c64839f07540e78c5683ab07540ec900b201230c20ecc00b187d07560dd8c4c83a707140e68c72838b072c0e28c628397073c0e58c54839f073c0e99009200e30ba0e9c00b1879073e0dd8c4a839b07140e38c60838b072c0e28c528397072c0e69007200a30b20e6c00b1875072e0dd8c48838f071462881c70396400c8008c288397002c61b41c7837631120e2c1c5038e40148018c2a838f002c61c41c5988e06ee5a68c4280172d2461a400980122f8c00541b380122f8400541b180122f7c00541af80122f7400541ad80122f4c005400780122efc0054005800a2df400341ab800a2dec00341a9800a2de40034003800a2ddc003400180022dd400141a780022dcc00141a580022dc400141a380022dbc00141a1969e2d2c5b44191969a2d245b3418d96962d3c5b2418596922d345b1417d80162d14004417980162cf4004417780162cec004417580162ce4004417380162cd40044161965e002a0afcb1900150576575800a82b72ba40054145922e001a0a1c915000d05064898006827f2444003413d921e001a09dc90d000d04e6485800682672424003412b920e001a092c8cd0015044e463800a82231d84003410d8ebe001a085c75d000d04263ad8006820f1d6400341058eae001a081c755000d03fe3a9800681f31c9400140f78cc6001a07ac661000d03ce32e800681e3195c00340ef8ca6001a06dc651000d035e30a800281ab183c00340d38c1a001a068c60b000d033e3048006819b181c00340cb8c0a001a064c603000d031e3008006818b17fc00340c38bfa001a05ac5ab000502ce2d480028157169c00140a5800e169400240a3800e168c002409f800e1684002409d800e167c002409b800e16740024099800e166c00240978006165400040958006164c00040938006164400040918006163c000408f80061634000408b8006162c00040898afe0022043c42500110216187800481070c3400240818616001203fc309000901f6182800480f30b3c00040778596000203ac1b1000901c60d6800480df068c002405f82f20002021c1750001010606b8004807f0354002403981a6001201bc0d1000900d6067800480670334002403181960012017c0c9000900b606280048057021c002402980fe0012013c02d000100960028025000d008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x3a12143c28705260f2c733429387ae39d2143c3d51d05090e121828707963992143c3d71ce5090e1ea8e8083ab075412183f51c61090e1ef8e3e845f0aec11783f51c5d08be1ef8e3c844b0ae411283f51c5908961ef8e3a840f0ac410383f51c55081e1ef8e388407080c14980e11a82090a101c3cd1ad908061008287045e089469f4201879a35aa0fbc207078e0f3c10181f704020f82280c05316a10f1652c8b5e870321344288853109e06841e183c4832b2824502838105a105ee0d381c1032a05ea20bc3f9082d13b60d286230c3910c60d2862b0c390e9e0d38431030205ea027cb55009e0e9a1a0c1a7068101960308b5700ca2b8c3de41f583ea2d520f5c7d90436345c68a870307ee059c5a841e996aa07a45d181ea89d72d842978bd0828f051c0a5413982722d7a186c30d16ad03660d480d889c31f045ab44df8f8e2d5a26dc52f16c113664238b5889a3210c5ac44c9908a2d62262c84116b1130600388ce897f1f0c5ab44bb8f8a2d5a25bc79d16a9000600088e0836306c458e44b3800a24620d9c1b30b0112b608d8b50895706a433244a993c22d72251c9ff16bd127e4fc8b5e893b28045af449993ba2d7205ec0bb169a02f2240c9df16b910a60d3817a835b06b4214447f83561d8a08fc11f16a1045e08b8b50823304645a8411d823a2d4201dc1a3007507fe0ff8b56811b000c04641e583ca2d520f6c1ed16a911f60d3872684e709cc5ac427184e22d62164c007059109d613a8b5888f31e645aa44758f262d52232c79b16a911863ca8b5488bb27f45af445993ee2d7a22bc6ed16a511560d2861c88a31bc45a944498dce2d4a211c6ef16a5089e3748b52801300242c342098932127c5b541df96aa1dac568879880a7014c2e58b5481c3089c0708d1f1a42345c68a8ceb16a2055c67f8d0519de077c66980e719a903861048cff08462d446758cef03be334c0708cd486e33c1c1b88f0883cf079c5aa40e981d603a40c2443f880228d41f244378fe20b42217cd9b0fa63672213c437030905260a48b5287c30f8463e420984123422183c3071fad10961838fd48847082468543cf879e32a21e3c3c7197110865ae88f3148a276a130c25d1752098220dc50509ea2daa20bcb5d080223cc4f14075831201d412f43879d660e1c75a44139bd621546f644059e0e283478444039bd6216c6f643f78fc208840d0800503210fd671382051c490fbe6fc8dfb1bd637b46ef8bbd1bad0fb675989931d690fae41f8b58822b2d4408b8b9502290fa60cd848a80db01b42f48b5287cf0b641e281a087c706640cb8b59115a2d5a1deca09140a2db21c9cb51023e2e0408d42b78a0606e426642198ede1dd40c64205840a0adc45a8b56840b22dc5a941ef8822104c5a981e38c961b9a0e9c18f06fd07161de8a0d16b906ee3c287870319067e21984d508d104de0d185b0824f1e043bc818c8247247c564894a81db3acc1c98eb4801706ec1f18137033e076c6a381c50432081400581d303c607bc6938d151a52334c675812319a6345465280ed16a1048e6568cc1024e33546698d171a2a32d465b81230d962d4a093cccf197a33346718cf7024e3432102c20519ba33ac679421999d6086467b8d0f001634a21f1c3cd1ae106ee6c28d8307c635cc0dd8d7487c7076c6a1824b052a08a61e68d6e83b708a41f182091a1e076c10c8cf887c734941048d0919fe34046918d1717423452104c1db19e633aa0efc1cd19b1076e0e6820519bd073610483e307ce076c0ef83e103990f9e1e78caa87c70f1c65d43e187c22d4c63c85e918f50f8663c806d18f50f7e71980071c690f5e73680051cdd0f5673d89231cf90c6e18d8b531e82105c7a1431b9e820c6c7a143d39f4e2b4c7d44307860e3f4c2a28fd0860f0c1c5b043d19fde06cc7f8421f9fee00247fc4219840a338c10f83c703c632fa102c21907a20f3c10243d1878e32f21e7cca516a202bc65343cd9aca1e246b343cb96be397c47f8e6084df09bc5ac43c7996a02ec65b43c591da252a1e1ca4114762db21e0c851109e0b621ddc987130204ec2ed81a087732b645628abe876f2b2c55f43b5923e2b2455f43b396ae1f041d680d5034103d65a980f101ea1ba21d8c3ab10d20bfa1d7c9d916b90eb65ab837b01fe1f021d5c86b10da0b621d4cb5711721d241bd43a7844207921cfca7114e606321cec79716a90e661658191009a04821cac92d125e06321c8c0df16a501b62f5806d16ad0e3e249849503210e364ce89a703410e2e5ae89df182e2782077cb530dd603bc373427d84fa06421c2ca23144a06821c1cb5d0342188c16889e087031f6c5b6437f84b62e2c12f437b8f7a2d5a0c3c495030e11ba1bcc48d175a121a1bbc00505950dd63f787eb16d901be0378190860f3f447e9830715fe2d721b9c85d10ae2db21b8ca1d142e06821b7c86116d900f601e8b5086d727ec5af43679b4236da1b2cdeb050237b21acc63f10890d5e5f686f086a728045fa89fa8297052c5a943498ece22021a3c9e316b90d1621982f2868728045fb89fe86831cbc39341af9f7606bc7de414d829a2d4a19dc1a111da278a0a3cb531722051a0e3c76b157d02ee05d81c716a50ce676b8eec86633d3c0d68f50863b3f7418e432b94ae2d7a190c84916b10c0e1818fe6863b0c0c7f2431b94ba)) (q (ReplayFast.packedGroup 6 0x366c1088d9c81ef2d7c07b8b588bd326442f446639a76063c69c435386a62d7a330c487178a122a2e2c5c30b8a17b232fcb570bca2d7c52b859d0cbb282c320845c8cb73dc47c042ed96ba23d45a482ec8cb317e423c46579b361f846ce46559bbe194e6e08dc88ca32d5c5ac87470976042c190464f96ae2d643a384d9021612ea326c18b04b118f64c885ec8c7337ac4318dec870b3c1c1c28f088c6f062c23741038992040c1f5463591ce0002286c50d16ad18ce1978329030918be4c08c19130518b62ed89808c57170c56b85ea8c4f366c3ec8d9c8beb3df4184856b1f063e4c2fa46259c9e0bac72846018c022d7a30fcf31080e3cca30ece4f11ea394207bc64308ba03dc264448f8922123a30dc8f315251836426860c8c3306841f388ed0c2f2fa44a4416191e6048a089c11302c22db2058c0b1022d185668b8d1502ce05b40c8461388fa0632279c4f3099e1332308c39f0769183e31484988c1b214c5b6460b9dfe3c52304cf151e51181e03385928197032c06182268c031804302c2d108b9180e16c81a111f2261a300cb5f17ee190c2e545ff91de251a066c461019a11922fecac5159e2db22fdcad505ad077e0ef85f997fe0e720e2c1c5032117de7d8850d1f6517d62bf83cf060614b4114831d043d123e2478b6a8be723ec4748a71000117c642881a08bdf37246ef45e98bd230642f745ed8b8617b22f7c5dd15c6260a2f6cad10bd7251460989468bd31774571898085fb18a422a4145828a128a09ccb5f16a6192c22e813905fa115a2f3c8510991175616c81a111de048a2e8c5bb0319173e24784f7091517364288643099117265a98a570b91172e5af82d1034223e424e45c996a6192c2f284488b8f170c4a285c581aa0e722e0cb590e8e213c26c45bf8222041426c45b9959216de47980cf9286033c4a5433b96ba0b0c1688631067516c616881a111da12a215bc4d7056d13c627884cc8b5f2d7458584208b5b22241a440e381c603940c245ab807200d408e45a9831a168409b458585b221742c245a782e205bc5b545a5846e08d42c345a396aa13740c585a3037e079a2d1cb5509ba062c170859f03cd16863bd87770319167e0de81848b3b25f44c081330765166e3b8876d031916662dd8136888f29e42238b608b2f05fc2cac197085116465a880e30b2110d631c84ec884f0c8c072858a855f10d421342a7854e0abc5b54593808a03940db803a847708ec11c81848b232d4414d80a1022d110e22284430309163e5aa84e7031607945d881e68b1b2d5414d817f03cd162e02381c30075162633b8454880f101c5228b5c8b0f0cd419b81848b0b0bfc42b82d88b0723ec000458196a2047c5c6811885733d8c79b82b88af73c34790452f9dc23bf2295cee11ded14a675c8ece840f081c75145279d1a3a8a1efce8d1d510f561ef83d48a4b37c4702451d9be2382a28bc3d31bb514566e28dda8a2737146f043cd879a36da111c2231b2514466bc8d928a1f088c6c6450b9af236321fac3d70a523c3a1ebc3cb0a4e3be21e5c3cb0a4a3b8a1e5c29f0a3a3b4214fc24307ea3aea121c20707ae3a92103c3cb040e090c14f8e5687970f2c74742078a16081c28b8e1c8a17107428a8e06883b0fdc2898df287ef0f4c2888ddc87a70f4c2878dc687a70f342858db8879b0a141e68da2850b088c1428d8e844708ac1118d7a87a30f1420e42ef8fb2086c1fb42bf965a17da03dc2bf00f508062bd82ee839b0734682820107a63472115c1cd04560f4468343078a560c1a0d7c1af0a5d15fe295852e8afb3e1c7cc45719f123e5a2b5cf871f2d15a67b58f7a8acf3dac7bc45659e5a0cc22b0cf031e35157e7828f188aa33c0c78c454b9dae3bba2a4ceaf1d89151e7588ec48a8b3ac4763454185623a620eace1103a914f670981d48a6f37a46fe45359bce37f2299cde91bfd0a566df8dd08017002c6d7424b801636b20e6c24b039a336a125ccd719e1087e7f4821e84533fa47f640e181c2365a101c0e11b29002e070800b1b31076e1018d7c81c314cc1148295049603840ed8d448a67080c6c04531840635fa10fcfeb043d0c0e7ef8302860f3f3c183452f9f9a0c1a212cfcb084914b67e48424835f3e940d7452b9f4606ba1f0cfa107c10f3e7cf83e0878f3e741e743319e7e0f1a15dcf3d05750c6e79d833106363d22198c3311ead14a677a85279dbe1496766851d9d6e0fd675083d787963a2a158ce5d05610a4e72d8292850f396414343d59caa090a1e5c29f07aa0f5c72983cb1cc50f5e1eb8e7087ab0f5473f41d59c460752117ce21045d089670f822487bf386c103429f8a2e0a7c1ef8e1907ea38a21efc3df1c6d145e70185159bde144e6ec85119b86143e6da850b9b3e0f366c58285844635da115cd1b0401088e1e983cd050a08ac69e8d1904450f361e68d6887a7340c1e8ccd719d907de63581f6857b31a40fb421f857a087c1e88ff4843f087c7fe42bd857a0f4c1e88ff287a7087c7fd41af835e3ee41e98fae835f06bc7e143e187c23edc1e98fac87c306bc7e043cf879e3ed41e98faa879f06bc7df43c7878e0c6c7a643c786623d6a15dc2bb06363d2a15dc3311eb10ae615c831b1e8d0ae61988f5485630ac415c83cb1cd50ae61eb8e7885630f54743429385260ac41e58e6885630f5c73b429387aa) (q (ReplayFast.packedGroup 6 0x14c34945658aca15a2198c3310ad10a1e1988566844b08941434203840636a236ec0e11b5515a636e856886371b747bb42b186363c347934293852618741588e9a8eab0a4c74b46e185263a5218dc31b0dc10aee79582ba8ac72d7c58a856316b11436572850c85470a8c5a846bf873e1d52000c095000119c614d86708d3b037434e45bd96a216ec2de86bf16a917ce49285f28b2f200431485888b1706d42cb4327864e162a1f4c55d07d11d0e030874280df1104037448189022d72310c7fd0c4218ec22a46b98d723672288c5310a2105265a980b702911ade35b8b58883f23cc564894280f701ec20f434386862d7a3adc1a303191d6679482ba8eaf17941bd4755831a049c3a487fb0e991d4e5a8804702391d465ab88ad0b391d3e4d68b608e9b1ccc23e468d96ae1a1c47d868c897f1f3c25f4439887210ec0c240e781ce2d420a5cb5302922e1c0a5474b8aca159a3a1c0dd036e1a5a3a0c2850dc60d9c3328d86877f0efc5af840516b905365a9814917120532016c02d005e097239fcb51014e0e4a33acf1100831b84792831a80732a647c64037806e010412e4033806600e412e42c98f9e19d210ac215059110de6cd8d9d0cce10da39ec807100a0632398c10d03410efe78383bf1e111ca601180210c2a2d42390c0330e411c9e4578b528c133bfc30482ba8e4b25dc74e4001873e23ac00047239d662f2c75a457b8af60ae2390c03904b51b462f2898089a3132460184d082d71b445a84165891e05940b5838e806b096401a825e8e3f2d646ea84130e3b377c6fa422b96a233ac115427d84f609f238dc48300fe122a38ccb570f961d1c25d471796c2157411884ea82732d6434781030271100e6f58ded080621945b6415382a6055410482ca8cf7134c33d43ef9bf60fbc6ea8dde8e2b19b431c81a08183040c26480c106d51c1638282e88e271b747ba470b96aa06f4385469b89fa122a182c69b060916563248b5880df07042ca402b83da00ac0374711915e0faa057c0af16a11c2e5aa84dd0e151c3e34f800303211c2e02881e68e0b28345af46fb809a1af213ac1830df509ce5ac8275172209ca380c17f0dff0a6c12c46fd830611a237dc2a304b11be602681908def2a5425946f58ece1192378cb110db22d62377c3ed1d7913c64a580cf09e11bb64798ac9129616e4278c1410341088626784f08437366c6ce821b04420642375c19d090d1a260a9815516d5187e5aa873b159611822fbc0390066095a115c1cd0456035c67f450f8cf21dc42f08598879b2b744c7862e83ef198c6c38b5103ee33ac2878b5706ce1aac1e641db8cc636245ab8b551aea19940ed8d911b4917d62fb85f4860f17dc18345658c3e159215cc6890c3e0ae21e3c5f7078d0c6e30f831a8a63198c29843d58c3a0f52143c61d050d10763318625083a382a149c61d0525150630e85408407198c10146e98cc6076a111c6250cc6088a070c66301c10f2e312861d0cc60f2c77b42438cc618743128242840f1894331861d040d145e33186250a2d0fde331862507ed0f5e312861d0cc60f5a14fc6250cc6187414f8ece8dcf1894331850e8dcb1894331841d1c091b8e331862507990a163318625050908ae331862504550736331862503990f4e331862507a6378214ac00b052915fe2fb857e835f17dc0d743e18bee0f821e7c5f7079d15a634485688acf1a242b342bb8c3e0aea198c61f1e5e0cc2370c6891ecd1b763448f6885d723d41758b5c8db72d440a8804b023d1b660cc84288057079c01581ec8daf06441c782e508d51b4e1b28df88da304745bf84ac8903126460984808b1f2d54028829b0b1d1b265a883fd008e045a363cdeb052237b218fc31f064a0612362c64306d51b0e7c5869f1f191b063128663050a0d9c1e6842f1b111afe14d81168d7b2d4408c8b8b0239197632e8b5e8ce3062c35e454f8a9e19c235ec05109ce07c235dc3871d4e3a2474846b99b3619943f68b548d6f131460583ea8d6b246c490818c8d6315dc5928b608497247c55f406980d200ea005c66304961ad46c386b30d62002a35ac20300151ace3328d728d133d742238f5e8bef3ecc2fb86888c4b07dc5a8461d8c3a18945ae461f8c3e2d42358c1db01c116c62d88b5c8d5f13ec26646ad808a045a355c42f1ae91aa627d84828d4f2d5402284d70d4b062c0f346a396ae1d1c3ec84ba8d4304cc0a084a280b3016401e803a8d3f2a8c55081a081af345c0ab8d148167035c059818c83bf1dac0ef45cd8b9a2d6234ec0630d2d1a6e0a0813309391a665aa818d04321cb40664697808a00ea34ac0c701a2089a349c72d08c11a4605980ab08911a3e22b80c50891051609d81448bcf2d6431f85e68d1b2d5c57185e5024e167202bc03d00ae00ea345c4fd0999022623584690112123a344cae316ad1a1e57185e512f904f64a2813d12851a16024803a8d071c0437f8b6c8bff0b642ff81a08d032d5c3e5874703f1186616c86188c2f185c4a5462b932218aa1c4c389032107d65aa87cb0e6a07d45f484b68cf7133c5b546758f960682339c1a7031919c6056864c8cdf3e047c742179b36085c6ce466d9bd6217c6f6466b885e3624285435996b20b641e08358839b33ac0e6445b88b6122a15ec053022d07de15e805303ed19a67488ea68ccf366c3f48d9c8ccb) (ReplayFast.packedGroup 6 0x3e2c3c98f8c853b15b41fd829c906b10b41c78834918b369441f48c38cae1c52460c2ef1b3922fe75e88428c7706ac38444ed8c7613b245ec50b06cd22ee11a8237030922de0298051128522d66048abe84e32edc13844af895e3e32455c25b17460972454c3671b95229e4598756884b0d9c28a43c7904e37d41b386c704350c761e384250639228e7498ea6913f3bec44ecebd10863b9244dc80d1133001438a48279b96209a44bc2251b963824413cdd50e3e377c41348959df619d2449ce090449223e1b38dcb1bbd0a7614e83888873150c0c584e7087211a2258c4e702b112be25784b103212236168860303420b6460c88ed09651dfe5ab88ad0d011a7e7c5869f1f190c9e3bf8b5681bb018406e83269117082c0c685e1026d21a64798ac910d1221e33b843490fb0aac0ec43ab8e860b4a16dc3ab05b5085610a84788dfb150c37e487b96122c145b640f387fa2b2458585af082e18a43de80f28c8f14e412e4597831a14a63238596840f081c1218529070e3a22077cb5316ae03bc2f28a5704f116c62d8887397e60cea436c3ff0365155e2ab886b8a72136a434c7391525219e293852890cb282c24042839bd60a0c6f6486396a6295c325845687af0ae41eb8ef3080a15ea430c18308511d8e5aa876b15961d8a2e5cb5f14ae172a362cb5f14161b12407cd87101e2d5a1f8c40d07e20f923bcc7790e921e6242ec3950b05203e373880e90b726a430048578706063242ac805100e0e5439e839f1091160e4758a710b0521264758582908f08d4400480f86ce1aac1fa47d98fb21f840d0444182fe1102406cdeb051a37b2077c39501dd20060bf842881a3031406884e08e332d841cb41ed8d461c640f647c583520682077cb570bca295c077868c80ab00f402a4741840e14a236ecb570bca0ea2331cc21075d1896428884f0c1a265c0d0452d8a5a0c7230ec553161611a22fac80f063617d21fac8010f8a1d0215cc80d0f8a200436e82b90c3a189433183f51e4107de3e2880103ed1b0640087c50d81211640785f48a532034294441d8f8a200420e454b901a152a19cc80d0671088e3e28222879720343e288010dba0f2a103c7c51002081a28bc7c51002145a1fbc7c510020fda1ebc80d10021f1436e83d68dcf1f1437346e58f8a200437246e38f8a200437142858f8a0a120e6c7c503990d9e400836687a720043e283d2852b200414a400b9002002c6df8dd28607203c181431d901e0c72421c80d1da521064008dbc907f20046dd4837901a3b5241ac18b0a8611ca1abc35708ad20be52b85db0c050ec616c862e85b70ec416d82fe80ab015401d482b96ae22cc2ef81268be3213c2f842a9830210a2024c0490f3905660c5854308d10526154815902910a7e52b86868487200440687c5048614a4391829e90530d946ea469f8f2606a434f47b98f7216b2413cdf71b821452412cb570bca2b8c270451d8a3a0892411c19d06f5207e27381e69033170c0d047b791e61eda408c44709051c8e74e8722901f3f642b18fda901b20345af89b11d9520365ae839b1d95202e6f283ee901306742b18660850721541418b58851b0a441468190900336c41198db28da72d646eb8de30da51ff65b083968467202c1198b588fef023c2f187cc8feb1c4c7c141c795a2071a2cfc1bf0b3d1fc629283d48fdf14ac2bd47ed8866150c31b47eb8822037c1f247dd8f8a2d4c68080d705091f361ca862e8f8f060c0bd422b84561f1666980e719a91f0e6e58ddf0f111f062f28a5713111efe3708eaa8c6f135c31b47bd924a24a40c647b98ffe20040c647b796ba28d41a347b3815e02b424c47b18f0a11f23d7c1c103860b4a205c40b07e60f923d6c1bf037a0b4a3d4cb61087a1c5a3d2c2251bea3822375c38f0dd51e8e0c08468833306641d342258dba08921eac6dd07a908be36e822e8a7b1b7429e41d58dba0752121c6dd0485081e36e8206853f1b7414f47a1855e1354266479d81d6018401d479b812e024c5ab85e5024d1e66539874c8f2f062424a846e8f2b101477946539bf20fbc209865289e30b641f385c30bd503ce07989cd138e13c23c9c4a5094e064225fcb570bba12fa327cb590ca22fdc32747919b361fc46ce478d96be23e450383428f172d5c2f288b307591e261b28df484ff129c13f4731819a1cc423245c98b9222e45a943898a7e06ca076ceb31d6a03b41c444b7896e2fa42324783813a028c2d845cb8cba172a3c0c88511222db23bfc5dd0f9e1382387c005034109fe252870e8243029c09042798c8e11220a6c27f04f22daa05bc0b702990e36759838d1d691dee5a8814f0e7d1dd628482e28dbb385c1518e1481c31b7407087711b2103860708da88ee3366c6ce8d89176a361a384c7030e120682220c22d08821b6209cc64b02711a76325868e8c3f2d54444861e85c715741714345837e1a72107c34516c1082e33b8679031900de107820b16d500ce5af84591842127a016c033006e00b406c476f9dfe3e0c78a87590e251db66ba851116aa36946d386651b0e142a093cb57024e0dea3b4c0410ecb3c4478984051de614aa3b1cb550f961d8639b84648ebf29441e283e48ebb23fc5af469393762d7a29bcdeb051a37b2299c5370a6637ac6f68de31bae2ef46ea45698aa62be438b45678d2e2d540d1803b031a)))) (q (q (ReplayFast.packedGroup 6 0x18c405985fe816b2d542bb8b5f15922c846048b25163e2c9c48f850d116a111c5388a7316a2001c1f68e9d1c023f1c78e84051f3635d437480e1001637046e68ef10a6602d433281950aee3e6c5af850d164e2c846048b25163e380448f8ac9116a111c5388a7316aa2d4400380b50cca35d437480e1001637046e6853301be0fb474e84050bd233ac1158511118a37246f283ef0f260a4c2a481d1046237546ef81a50cda18ea0d2cdf5112608cc28384f70aee06940c681a30ded074674e83ed1aea1ba40708dc11b9a2d54332822b0a2223146e48de507de002c2998793052615242f48ef11f8e3c7446383971d123b6c37085391d22224c47283670fba0a7c47c87151bea377c1398dd4832b36246c888c51b9237941f78793052615240798e890dc208ac46688e511263a4429c8edb072d03ce02486f7118d02d677883ed1d3a3f1c78e88f301e6340405a8edb072d03ce5ab88ad0c96197c10585e514ae2094587862f0de6049417f40b59aea1ba40708dc11b9a361c6c88ceb0456142c3c18dc91bca0fbc00585330f260a4c2a48b5716aa0a6c06f80d7080a07dc47288930eaa14e47488e93106e3a243728dd50886366c6ce86270ad21ecc3f18194800f15dc5af8ac918122c9448f850d116a29c45398b510a122d5c45682590ff211443fc850916ae22b45398a71088e2c9c604850d000e0e5c1188237046a193c31980f30fd5001e5aa8b27072e1f0c3fc850916ae22b427a8505163e3024590850d107e02d40038362816b0a6c06f8411161623cc1a384170f66126440d843f016205ac314888106520cbc1d18689016a06141c4819d03a2211a228cb530c9614a41058451031a220429e874705a223f212cc50916ae2d7c564891f0a1a22d45388a7311fe14245ab88ad16aa15dc5af8ac911e62c846048b25163e2c9c48f850d116a2d4420887c301be0e5c12c8233046208dc11a864f0c660e8421f8185129616e40d182d1073e0b64311838a84b31f0c223850909ea1414286883f04b2001c1b14259853623cc53f825891ff2d4c10585c891fb0e5c40d47d78e3e224a376cd170e123452003ca0b01be10445ab87eb087e102c1ff86ed16d61d1c00384bb0fae0ef23eac7d50fae2db2228cb5316ae0344228469196a6192c52b86911115160e3188643095503be5ab8b5309ca172433b8b5301de0e542c1820a91eb29c43bc41158536093408a48ef839a142a463c8c7088a162a463c04905a5230e755886b9d821fda37bc23505a518ee38a82d111f223c43c68a4b0806265c37b43c791920f1c6fa8367000a230a2c4c63b1dc914e67558ec10a96154446341a58c923bc478e8fc7080a069474486e11d563b042a585511d223a9c45f87fb1dfe3c543ac83310bea01047888efb1dca3b6c1cb444380a20ff408b41a596aa0a7414d81a507fa014408c8117015e16245a986890092155429c82d3088608d426d47b18a721a222d3cd170b4e34523a2c55510d51cae53988050e561d143d848eb85760cc2463cea70fee22fc77f88c691d301042fa47698a5e1da22d7c11f0232160405785ae91cb37046e48513119120de5aa8b5101ae35d467583f51b8214543748d910456142c3c18dcb0a262324449829b1d223a4c744877b106d23067808f1490bb18bc06185ea84e710b42a18716849f2d642ae82310e2e093c13946e59b820fdc3f888290dc921265f984a89083282c251483f8aaa14e427547858f0a21740dd48379aea2d543f886e50c7220ae4608d9a904f3e2c13f8f8c8fb3366c3ec8d9c8a7b0244045882a852714f414941d583aa0a4a2a0c53d0a810c0e0ea854084530c0c114454b906e152a3fdc8371dd51fde41b8ee88407080c42040e181c22102117ce0f045d1e0e6d3883e82370a8c08d4779935621222abc55716c115b604587f68a4b02943c1400181220002274c42b0372135c34541b38ada06ca14ec4e90539143e3fd8778883b2484287407380da01ca0fdc75d03f5083620e882680b7012c0a8820d00b602321eac52507a921f602482d2903b2d4c344887d16d5206e40e881b0901234668b8d1511a21852323c2311a2e34540b885a7029a191a471c29b0c991c9e06f872711b11c465ac864b0e21238678a8ef11dfd0126192804891bf22bc34742fd8c920bf246ec1b7036a0612372c6e507a91f0e18c83fd0bb32f443f54049836e0122257c4af1f1509660c5854304b105260a48b52883b17643e140ef96ae2d4c45980ee844b107411248d38aa60a92439c8730f0519362a1864c908b0d9c28945258a2e0d9429248438e121af212cc7b304b1076e0ed883e8edb1db441f479b9d7e210a342c713108918ee74888ca8bb3234c6fa453b863e1a12272cb5711721e6a228c5d908a107ae1b381eb1b3911c668b8d150c761852152c471174a11aa0d9c4e50a760ffc15281b291b701b42c948d99812220246bcb2516c102d60c680b5024d235657e8b6091a7104c6eb41eb9aea07ac5aa446d88da0f52468c0050e111e263c48b58919f0c6c7c141fd80da07f2236c4250a49119e2368bd708cd23366ba8b5516ae362433288bc8ddf210c37748cb9d4e22fa0b8cd1702e23452464c82706ca37d23cdc7490f35207e5aa8051103d05a60b4816483d70d9c1fa81eb1b35231e78a8ee50eb23bec19886750be91e4e706822e87f7) (q (ReplayFast.packedGroup 6 0xbb6020889f1e21043e08782ec84bb2dac0a6829704b9006600c8b2516c10d2e7be83090cdd0bc619d82d110910a3e162859685171fe44578880817f070c3234019865a15d400c40bd86960d3435e4081851e0a2c0c840798fce0ef200cc4330a0600645e084cd0f5d006659380bd164a2d442818b5300d610440408433072e1fac03c87af05da088426682f1089e00641f983ff0f5e0e8c5a980df0a8610cc13981c105a61e7408081d902960ad405f802f006220742aa82e886eb10f43a24301846a162a0d6c37d0d6623120aac15503590a261ba839c807300e47c54201814e047a05ec0bd16a1043e100830081b308cc44040bd8a060cb42ba84330f5e133422780d9164e2c9445780bc81b30fa45ac40bd865a15d45af864b0a0610cc3d784cd08be113c269862515a208841d0854305d60fa40e082d301c6019c01d840b0a020a243d7843303820b4c033832d0742038c01d80590a0615d4266844f07d2117c1d283a3072e18942a182eb0466147c34d848d032606743ae807d03220c8417680a705220bc400c84c516be0cb45038a0d0e0a02f4196840b02c60404207867a817b036405e84110fd610fc087894104ae26442f844c586860f141f2843f021e0d1c2548bf304ad0a2641f84eb05aa15645b58289033a12243ae8033078a10fc55d89428513131435b828906fd103e20783e4805b029c01646459b921c74449437d8a222314335878283c722bc0f141c1838208d40cb8860810301f4040837c816f2d4c0a780b68327064c24a866084f709ec322464783820612322c18906fd18ee03384268c4b15d42198bc1099a070c0e082d28c4701ac208899306f9184e2bb8b2516c108be6fa822e8be7145411588cc8b831b8446145a19592247c45a44b5845612d22b4cb53115e1a422a6c05107fa046228bc8a109b113fe5a88ceb0fb913de760854a816b3bec05a44f58dca145c20987f0897b23cc0ac44b58a22231223bc8f312851106479894c88633a741f68866884318e4363882a882f265431243d1916e047a076c0ed03520e321e3c3f3091d09de47d829e84b337046ea8b590f0617bc1e3423994ae1e3210fc2d10fbe0ef20f5c29b0d4907a638a8003101906962a6886c833318fc190413196a633fc0f5412d88ba30641b5412985b21102077c2390331021e5ac88ad0ff20962003cb55000e10cc26b815880cb2d5c5a985e514ae021c2e483a90415001e00384fd000e12f4032407b8c8a1122032c06516a101ce585853e80cb2d54003806516be15a40398a0b082e0e5c5058481015e0a6c0d283a105a6038c3564073872e001c27d8b2700ca13e42778b550aee2d7c27f87ad0742130c03980af053608c40d282d301c6011434b80ef0d2e0114118829b0ad2157427c84ef09f613fc05885af00f60fcc1ff841716a6053410f812d02521a2413b84770e0903be0f4806d015e03bc098811e81df295c17a88fb16ae021c48f80ee83d32d4c0f4812f02aa087c1f288ab07fe05320f4c0af023d021e45987770b42082c13c407b923e07a2039c3a116aa1eb42b484210536069416980e3008a1a5c1f28119025e021c014807300f60f420f4cb5714ae1794077852908620bd2077cb571166295c2f2859c80cb0e5c592800716a215dc261891f0a862d543d68b5f16b22d5c45684fb11e613fc25a8ac90efa17cc07785e901be0194203843f078a13dc300856309b608d416980450d2e04bc35e406581be2d5c2f48b55116e16340f482d30d46068c34b806d00ca18bc3a484f48a7f18c4432453d9416188c240453981be172227bcb570efa2d64456864f075a178c42a44f59316215a276cf11057511463aa8eaa888317744c1443191f6168212ccb590e8e213c12c412d808a00ec09685ae87df0b6430185dd0c5d0bf608581a084531684309421f8a7e1ec20e8cbf7064106960de844081a30a8c06841958ff217c441040f38452087a068c7f9115a220205acf151e221d6447440b381a20682003c00716b22c941394007964a3f1c5938f1d18122b245af84050a1a3e6c2bb8d750dd203840058b551c02247c45a8a7114e62d440038e9d07da07441cb8f9b16be14345938c09164a247c56488b5088e29c45398b51000e02d40d280b31b120fb474e8e011db633ac11588cd1aea1ba40708b550cca36444628dcf1b9637941f7800b0a661e4c149854901ae3f1c78e84050aee03cc7788e890dc214e4748889311921c7c1e982311a02162c294819483a32d4c67f80ef0c9622bc1058a57039a199427b85070b921a3c2248511119a36242f088c51b960e7c39e8dcf1bca0fbc294843109da2204299879319d6239430182a30526224c33685491de21d5417e8d75039a144446288e5112637045aa8e911d263a2437287f1053a074217ec5391db60e5a0e8c6471baa14520cac75b05a502ce5aa8b5f0a1a3024592891f159222d42238a7114e62d4400380b5034a141c27b80f3072e30242f488ad0ff22c2c06f88f315922d540ca8739109e1d1c059823104b102ce60488ad0ff22c7c590883f03a2037c5aa8877104202bc0598943080e05ac0d9868883a30bf4440818d110623f40e8856c83632a740d8425986422fdc2e041d194120bfa0d2c7f915922d545ab88ad0bd2037c0d282730c9d06961cb819585362c2c47982d110361ecc24c88810886) (ReplayFast.packedGroup 6 0x8443f48b5487970f2c78442a98eae2d5a015c02b055112862b186f109b50b7e2b18b1109b501e616f80788937060c36c415382a6126c250868881671e2c05942ef9b3a366c6f58ded050621bc17741f59f0615c40fa4475980e11d235bc183002e22ec2a180348d6b2d4c52b81e287f310b4247846e857b0fe415e427b8b7609ea32ccb55103219622c1c5f105a2160c0d046ad8cce1f1410946a796a6179452b88b90c96089a207c319081d1a965ac8749115a17c40e846a396be23e4019412d825a2d7a350cb5715c60c9a32ccb550ed60b2432c469b86e2000c0b1455796be0b4447c89a90aad1a4619b80548d1f173430140a987f202a2316c337066a18b42c3463595b22b7c30644c5806a1312316c197055d175e26e82cf0cdd0abe0c282af055116ce4c8862c89331264057811684e316cc2eb813684df1ad431a41fb81be1af2087c27104dd01de03b810f03f51a1649688f48b372d542cd8460869322b41a444bd85d612f233ec01916a902a65a882cb015206422a7c29b0a9d19ee02b81848cdf06e4345455b8456156a335c6c107ea2d5212ec7971782097231cc0a3013e035c3768b528b530d9431c8b588b2f06342ef85a88407080c6cd80e10dd235d46b98bb31b390bc6073867c80b301645aa424f85e22d72112c24f16c106ee0dd822489a7165c5a840bf817e134a106c6e30419171e2e38b548253026c0944115822a2d42303c0e70e4d10c6585886882eb05d4218413d820a04f21bac37516c115362a68b5083c7078c5a941c1888a0702221c44316a114fe1cb8b608a7b14f45ae44d98a7e2d72039c07316b913462688b5883a32d640e884d8810302045ae442388462d4a1a2c32f0c0d0cce199834484e709cc5b04529935e14a20b1c1631e0d15be2b781ac86fb0df43b6465f803e006c1094647804a0084109463b885a0fa22b4c56903190ede3b583b68c4b3db4342462380a6045a15dc765057506ae0d583708c0b2c045838b6c8ab7203c2ad4599859207e20e2c48d175e12220b4c433056d05960dd818d0f7a082c2cc41639e120efc0e2413382ca05a40b1838e825704ac099894687632b8c1d8449f8c86127a2dfc5e315c60bd20ffcbb103fd112631780ab0bd5055e22481570de5165e07186c9030906b60d6876c8b170bdc3ba456f918a10bc3b6455b9b0e2d5c5aa8d73085e22f21e5ca1314362db215cc3cb0af60ae42028edc84cf099c0c8407183220b94038404d96a201340a88118841b0834449455796be293c1a1419f8d8e084a0b5c2e1033d02a6054816a8aab135c3d1451d96b222bc35b427d923a13c20e7c27d1332073a0d6c53116ae36246c881ac87a737243698de50ca508961ca888a841b08ac2988d91118a372c1e9820d044907d67c983cf043503c65aa876703e9036e06d80f10901140e35a87788a0302841164037882a103401b44d3830a161c3ce44cf96a6340406b86e6898b10ac1c78636886321642c244019d1210c210dc1af0a5a184c079421788022d42109cd9b1b3a086c5aa842f16ae085c10941eb83d62d52260cb5505361a9a1fbcceb16a22d4c68080d70dc9089611585311b222314285836711ca37041fb82251052147222fc19d089f1d7424140018f7a00040c642d58a6e2342155c59f09ba1332153cb5f02061812144c8a1098109f6306899b039d09ee56a847684cf0e3c17b848c84bb062424a846a805b09ec01641a589a615bc15081a4845b062c37f422196a20a6c2214215846237520ecc3390aa1074e15a8008827b04440e885be8203222439d846481f71cc407bc6310329030640687f0811322841de408193522c0450487b680d30b243e440678f9e11e200cc019164a2d8200ccb2700310166504828880332c942198b5100d22d4c3e186131576019c0348b530f860cb430987eb01be102c1ff8411087e2aec28187af099a0e94555877316be01ac00c82a3111221c443a80590f860cb420880df087e1ebc47989430a021e740e082d280b3133c0e080fb0a860b4c02c879d0a0204044a2813d029607644c8862301760aac15a875d05ee030440e8089091e0b54040818901ee0ba2033c0190ee62d4c208806681ef00c40c84069964a10cc0348b5081ab2d6439e871080d301a431d832d0c26140c3d783a30f4101a65a88613074a1dcc00c8abb01aa184c3b983a515a22c8458f8b5f05462224442887710e221d407d8a57065a1ebc1d08abb16be2b445ac864b03820b4c07180690a0217ac07b8b0f05fd03de5af8b590c96197408182d881ab09cc06a83c500cd0356196861316422c7c2a182b716be2b443b98b59115e192c07b8b5f16b2192c457832d0c262aec15b8ad10ee6039c43f80d481ef036427582d5006611745048289062a040c2dd873d11f5019e3d783a10a860cb415b8ad103820b4c071806700b200ec21f8501128617ac230831511e60b640c7846b03520e3a06ac7af16be0cb428181c105a6019c02c803b0a0217ac1ce83150d4203540d082d1035203dc251838f05aa05363ae848c81f7140c19687af099a134c11083a10a860adc116823105e6155c2ad82d301c6019c01d840b0a020534153867b04ba074c07d8214805b09f4016819084bf0994133825e845b08b43e3442388462fec113434d83361a6a109c213032102e615680b88513281416885c30511))) (q (ReplayFast.packedGroup 6 0x154c27583a516be23d416981a703ce0bfc4c5856312722714096806f0c9215745ac406f831a01bc592855d16c101be5ac88a10c8601bc4a881ea80df2aac5598abd157604dc1d9887708c201ba104c94304a616ec1048b5084a706341c18b5105fe263c4c6856300a616343c087370fca119414d884704be06745ac880706cd0826029858c83d7255c24e41e796be158c479894b089227140c6812d0c9215745ac41b19322217206dcb2501fa0c8c19684b90996131c19b833515562acc55d857903d60cd419b8b2516c222ec2638ab3157a2aec06d887903622d7c47a898b13221c642b181e716c2027c169855d16b2070439e8b570bc60eca0f3c2d905a226c410441b18a8613aa06dcb5f066a0cdc5928b6111762c7c59084cb098e036c2a182d309d6060c2148563033a15745ac836702ea28240d840db96be264419a8337164a2d8445d84c70e320b641688543136213ac06d81e683d717ac5a8825300a62d8445d854303d60b4c2758b5f0b76060c43088f506fe1cf41328b5884a72d445b088bb05a62d7c0d388f50892063412983e310c1094e5b085430306218427584a106fe0674132859507d5082606d812c83cf158c09640fd8996131c19b833515722aac5598abd01fa262c59282db16c21c640f38b6111761c6458588f30e762224549854305a60e942758b5f030610a4039819d0e62157410483e303a1079e5aa818b066a0cdc45d84cb098e0b4c1d283a316be10a403982d90c5a126c10483e30c9d03f65558323157617ac4798b5100a6252c5208a4516160cdc55c8abd164a2c845b0871907b21af40f380fd05460a6c2de8b550e762d7c16983a51526119447a81a7021a063402c860e83cf0cd419b8b6111760c8c2f588f316a2014c4a58a45161612e426584c7022e02c412a825309d6079c1ff8b5f0e760b5c4448a07032a15745ac43ff872e0e9424c42db96422c7c16d43f58d262d821e5c8bf0f361c8c29340098832141400443c18fe20ea632f8791113500f601e818481432d44050822085c30054170439b846e22ec170c2e108710e5623a847886cf2d640ba851705fd0cee191857509990cbe2258800864f0c9c60184be85032d54048808b15aa16ec2cd41ff90be0a045ac41cb83fe072a0eec4d703b90ca6172819083eb1c4c0fa430183760e5413b40638bca22e4031403b8bca00ea090c14f024109a65ab8d87085e1bda12cc3d30f2508a64538b5681132d640e888b10111085627784f916d5082640187f916c22d64077868883bb10cc25e41c98ab614520e2c19d07c60dea0d5c1ab02c505c61e58f0682df0bdc24981c48263111418041078a8610b426d40e98a8a151c3918eaa804f35d40138b5319fe07343b683ff16a2041c388802719fe07343b683ff119a2d446ba8b5519d604c42858d8701d20d1445d83a0820f37041188dc91c022d646ea8ddf112637d4336853711a219ac67540e9804e33fc0e6876d07fe23345a98d7516aa10b45a88ceb0262142c6c383f501d217245af40e9923e2b8c2f28d171a2a05bc0b886390efa22cc11986770d9619e436782f50da2262c16c83c1036611c43a3884b0f920c84083826901d2158c3ae881106f2141c10440e9845223ec5af40d58e92035202fcdf9042a378a013c02704622d62013cb5101ae03a40138d7516aa33ac115876d07fe23341fa8ae31a02077402f81a3036e07220fbc22b0a15017e013805f05a507765aa822b0eda0ffc46680df1c02224c0748dc104620a6c6e48dd51bbe37d46f582410db61bfc48f85e916bd075e27284a883932d5c1cb8b5f07522d72074c237004e017c593863304623804449842d1aea2d545a8822b0eda14441ff88cd0a460e5c1d287eb0e722d745af82171b0e142c1b382591b36189c32b81c9097a093a013c0270455018e325803b94ae1bca013c76d07fe009c01d8d0116a2035c0fb403b8eda0ffc4668d75004e361c285836716aa195c32f86ff0e221c742168233164e00ec4918063124608cc197858480c722ec19485848077195c32f86ff0e2219541d088bb0aee068c07486570c4e366c5af8397074a2d7401d81a308220e6a01dc3e5042e0ea4031803b0676093c0ee81d709c9161632f858514ae2d7a2c2c8ad0efa0aa42f286d10d0e1d441e0875d035218fc16686ea89cb0bac30e43a98a521794272839505f10e6e2f2832b05ea23e447d87d906de082c0c6828f0c422d741cd436f8eee0ea20bac98f131a05d41b785848cab003c00b88ba804f1d5c013832f065222ea013c76d07fe23346ba8b550cca0d9c5a88ceb0fba1c7411887570eb617944918dd516b208d45af8a570bd21c9c38a82d3079237d401381150ca91d6e70088928eaf2d545a887431176005c1d54745866a0cdc45d4739868a0b4a393cb5f11f2247c4be471f923e0fba38ecae303b60ffc466822a84db158c136471184622d62382c78911251bfe6e082311b9238045ac8dd51bbe224c44d8df48def3644462407b96a6082c03d818c8de338043c943ff8462380444b415396a6054c0a543c787fe0f1a17cca5705f20a3a376c8af11b11b8e52788fb08b11b666f18df88da73a741f688ca80d31d9c03442a995c60aa2356c7910d59097e400817f04bd09b60ce826d0e211b065928b6088c3063c0bf846082072d64457864b02051a261698b608423) (q (ReplayFast.packedGroup 6 0x7342508b5101ae1fe421585550f7e21ac77f8f150eb20cc42fa80411e223bec77288bf1d4e3a443eb88a90dce150c6c482df077510c65aa88890ee60e741f5408988820e94039842d00da06d416986bb0b42030c286843115460fa4044444196aa22243b9873b08f20e74303846505021cc40868a070276093c062834300020f140d3843f0b0e030a1f5c281073e065631480c5140e06521ddc7b507d50d663fc88af04aa2fb42f3835912de0eea09ecb5d164a1ff2044c105153a2a5c42788f316161fe409e88a111620f0c1a38b1f01110a260988738818b18a44d7848081872b2448f82d9116a2b6456f896f12ea0d0c5028a0905a2031406380c3088229041e1860d11060a2226ec6850c7d06e60dc84dc8d770cdc2c9433b885a1ebc19d46b7858e190c16641cb80da14343dd81ca867713f426a833a8a632d546b986670a611a96422860e87970f2c772469d9b22144a349c60d03a11a460d386328c37375c30d8b588cfb2d543d586f482d30cb42ba81688cdb23e4259466b9dba21aa263c8bf098d099e0c9826682e305c41b841d38ab210540e944cb88a2132a329ce910a4d18fe2f0828e873b031c061839c8c3722a430d462d915221120b8c7e702e1149e25e85268c4b1e942c4443b88761e8a260cb55030a167c260462196be3bc42028efb1e2a3c44475461d96b2375c1b2846c805b150c01644cb90d61aec265461b9bbe183e1b287a483eb3bfc2af8f150e961d640fa45ad9b8214520b7c4fb02dd11de2028ef31df502e605c8b5887272d441c9811f059e014c23b459b8e52084a2cbc42b1b820f4a25bce91096d0e565aa82c90342170c1ca4595815e0b3a2c6c58709d115be2b78b548b0b1d9c3bf456f911203c211dc21707c905ee007823b02f50f7e74983de8ab7030c4a3415989ae0562242c48517b612222abc8af0d39155670087928a433f1c2908fc48a973e2c54f8f8c89bb137419d4547845609a46ba4545885e14c647784248a03361c280452790d6132c3918ea684c30a8c130452392d225744a5422b845623143c1877103ed09565af864b0a0909461288255022d145e0c380708397072c5ab42bd8efa1dcc2c78b56815b02b415e4515908a1e94256836508fd144e46286b302f9144621286b30871142e5af8641108111e656a861a84fb09f430c8aa7064d087e50487d5043d050639b810b08f104fe09f8141128d04060808b548a0b2d7c52b80328a0707dc2124417882e17c227cc8f3146a252a23fcdd508490fae5ac88ad07d50dce50283bd06e61f9423f43f387e62072235c46f178211aa117cddf045d13be281818c835b2c9c0d6417d82fa23143c1877111dd07566b988ee835b380427c8b2516c206b43e18cff0892127429981d50f2613bc2154501889236443c182691aea23ba27ccb2516c206b43e18cff0892128427c8d871b122c945b081ad0f8633fc22484a1096a0d1409882d289f33644462878311de35cc6ba866504d112d65aa8d73085e12d2277cb2504e506b630981ad09dd036e21488a91aea10bc06d8d7289df380459284e50399096614a825889cb2d8421683110897127425085330856112a26dcb5d072d088e224822289973b0c3fb44c79d861fea25fcec30a9503a63aa80e8897b1d5475644b98dc203a225bc6e11d5912b66fb88928957378c6fd420384063732252c2031b9d002e101800a81c303846e644a181c2373a24ec0e10015126e3358512887319ac28a44298cd6372a115c22b0a210736115853082fb07342884177837218b20b9c17702e605f417f891d0c2d09be04b826e87ff1ffc352432f8416165a193c32716ad06f60de832e838b065c0e243a793661b8a083c10716c10df60528556825302640944357964a2d820dac1b5074d0b861ab8b528363190c0d8422180220b82075c0eb0d2101f600786b680ef01f403b413d827a2d620d6c429164a09cc1158b59115e1fe41ff8613164a2d8429881ad0eda0df42f282691ae610e4568891f15c622d422382210a8609345af82df0206179c1d844299a020734298856f083233aa1ffce0101ce037c5a98cff039a14c407083ff164a09ca1ffcb591baa0ffc3fc88af03aa1e4c21481ad0b5a1db224cc5c3127e24f412744758a1a0fa212cc53304b1112e3c981d484b309640ea43b595c60ed2154c2a916ad11260e6853088730c8c26e843d0cdd10ae5ac8dd508261b62214cdcf1bc6194a20ccb531a02035c11141ef87ca07bc5af4407840637040058dcd0a650ffe6ea8b59001614d429984131b8237321cac39516a90f8e0118025003e158c133416f885605ba1ecca9b07850e9e0cb83a686cf3db42af874b0c12189216dc4b716a90b3e5a8840709590ade26b859f09990abe1fe832307c90aae15b867c84cb08d4380425f88761bf200ac015001a22ec2804253868a0612104c59f055d001e2198b55000e155416782aa83f7021423441eb96a6082c46f4111820a044419041e797fa22020d8c63110a2282c255413783f62d4207ecf8b1f1a2a842528d9b1b3a197c356869f16aa1f8406dc66516ad01be07e832311e60cb425c84cb098e0cdc19a8aab15662af455d8b2516422c7c5b087191176036c2a98b0109d62d7c16983a511ea069c0d881e71316082458f80db16020cb41918b2115762acc55584c7164a2d8419a83371176) (ReplayFast.packedGroup 6 0x231426788a90942202c0f0813b04961274299829301d20ce42af8f1d01ee2d4c02881310b22043207bce8901ed04ee33288a91c021f5a086c31f07550406592853e81132d7c06f80e70d6a0222066c0d916ba0e5a05acb530c96108a000c0d90aee2c9400080d9085a0c42000c27b16b205c405a8b5f01b226c41d1828116422c7c5aa888915961cec3b980cd16162d6405187f902020364216800116a622bc15a8b59115e192c5aa8889019a125c086815d0e620514168813b149a06541b542b5952623c40d085f101fe0742140cb0b16aa2b2c444873b0ee603341f5419590120ad2000cb5511122b2c39d8773019a2c2c05187f90c0e0404208828111e6065423c810d0e62093c09d843f0d22000213dcb5d02e303641cb40b5816a2c941394169842e0ff413d40b596b21ac419a80b516be14a45aa888915961cec3b980cd1616028c34281fd0286059205acb5511122b2c39d8773019a0cd45ac8b0b01462c8458f86b10ff204045af81fd016a362457188ad0f4e1f4416481d1056a23e420b8a4b12fd050e52b8a730e56068447888f91526050c0b48c1f12fd02d66b986e91a0205f4250842b1baa12745ac84130a6a1ac45af806f16a633ac2aa829301ae10a419a83711db62d5456588890e761dcc0668101163e2c840b88b271e3a2c947e38f9b1c021f5c074824b0672157c05a806f16b2104c6b986e91a0205f4250842b1baa2d4c6758555093a14d414980d7085238043eb80e90672092c2af8b5511122b2c39d8773019a2c2c05187f90c0e2c947e38e9d0c3e014c7cd83fd1de23bfc78a8759066217d40208f111df63b941dd84f50c8e199c0d083770d7902d67448e910da602d21b8cb250e310cd606c8b5d072d05c61b887e502e101be037857501b10bf62d9860285eb295c17a417b85b6033417e416994ae2612037c0d9086601bc27e863b02d21ebc229868a82d313f42ae819b066e0cd4169843502f501be037847516ba00640b48b5488eb03641cb40fb81a6032c2f5406f81b215e407d847500de13a223acb5d072d11b62028edb0672116c2af8e891d221b4c05a40fb8af22d645af8b5511121cec56a8abb157a2c945598ab903fa0334317898b08da2c2c07d847888db1c645ae40f79d221b4c05a40a3814603da15acb590ff21a4a004c559056a0022232ce010fad08be324845882d305a406c41e196b23754209822e822b2d8409882d2807300e42a581e10229116e7448e9d07da1702061cdd508d902a6333879101850086011802100362d4406f80a883eb03a4125833903e911363ea87c88883150c1788070869b03a41a6824b9d3a11441254435889a116a03dc8af00f510c6319867a87b7377c21481b911510eee7498ea70ddd0d662a1825c869b0ce41b342f18a861e5a15fc3ed0e8107fe6f681ff1bd50a2604c809b0719022604480d8818b2d7416880c484970fb443541fd811203665928b6081871c3c10940b9915238043eb40ad88021fba044c089046202b45af8b5901722d5404487730c3e02ac06c8b5511122b2c3b9873b019a08cc58580c3073e13bc23c87990866125c27e819d0916147a06ccb5d072d030e585873b111206541cb40ad96be02e40448233015a030c26d40ad81722d543b98acb16be2d644448b270112187c055873b0cfa03340fe82bf0cfe02b426d40c3923e2d645aa87730c3e02ac39d8b0b0a521374216839f0c221e643958479033a125c06140ad96a22d5444481050ee6187c565873b019a2c2c06c80ad032903665aa873b161610b43b9861f01562224119839f0c220bc427784790a1a25bc4ba8799092e06742458563006620e406c40ad848e02b20f8c29903e1017e250805f0de102e605c8b5d072d04567c58f8d00721b0c54f8682817302241188b0b16be3024044823316b22b2448f88f3017213743998a730e561e642168a93033a125c061824b00de13a2061cb590a1a25ec245856306b102e60368b5101721aec04483a1117502e65a88b2701122d7c5ac81151d122b2448f88f3017233ac0e684191a02144c20984a100be1bc424e8dd50a6a150425c8f9b1de20fb45928fc70d0a10145858f1d072e0e841d28edb051201cc19c8e9d0aa21efc4358eff1e2a1d6419885f500823c4477d8ee5117e3a9c74880271176222439d81a3032a06341cf872b018504565af8b5100da045426e81a7069904565a883fd00a2022408a8b52816b3bc42938ee51dfe188405a434d87460b4c18f8592855b040c347419990a20662147c43d0bad072e2ab8b528373191c468413d89fa10f40dc41058ff2181a064c20b086902e6064855a81132d445af808916b2157409e8b0b051e10b41a68b590aba10b41cb89b100e623cc5858ac90776247c0828b59033602e415681cb0b4205dc274410596a614a426e87850ffe1ccc3a68a93020a125c23a882e869b2d5439d8479092e0d341f4850d0b410eee0da8345164a1a22147c08916b215742238a6f05e504f65ae839681132d7c5648b510ff204f458588f3164a1ff41d183a500e602245af813d164a1ff45858ac9150610c45398a7107420e8c2168b5f027a2c9477887fd1db63f1c2028ceb039a2d440368665036a237416980e3034614ec1a285930d760e7c1478e891d3a0f6c7cd864916a6340420c83ed1e3a144c70084e50a920ce42a8827319d6))))) (q (q (q (ReplayFast.packedGroup 6 0x3c62c28b5681b3043c5ac40cd80d6126a065c235037902e61d38b5e816302741be40a18996092a035c22b085100060008b2516c1017e56885c48087014c0dd400180022c94139403195c61f02000c57700be00041a2813105a50006778806b1d12017c3328b5f00622d640588f1d0002295c050806b123e2d7c0188a571de23a2400083091efa017c3328b590c9622bc3fc84131baa02c42028f1d1eda158c08185cd0d4603340308ae31aea36240ed86e9001607dc2508535115210ac0f0854108ca0e5c76d80430a4203da050cb25072e3b6c4d880430f1a3e6c48f83ed1d3a10140e6811f045623146ba8d91083a36242f28ae30bd20ffc17c406b8b1e017c02883fd16be00c45ac80b1111215dc592810500d62c9402f8049022901ae035829b020e093408b406b8ee6222452b8b590c9622bc3fc8563059a040c2e685050d46213442988fb0342176c065869503d6089c3968b210e0e17f43cf405f806202c478e857701b2017c67f80b9072e3b6c7788b5500323e6c5ac87f9115e2d7c32588890ee601ac2098dd51ae61ba424e85351d1205f4250842b0a8200042168ad1164a3f1c294840514ae10740508ceb0326234421481e109720ce41b386531c021f5a05cc03101b20004058805f16aa10741f68b5f14ae3a745ac87f9115e192c444877300d635cc67f817d085a2b447448b250dd215dc29484051e3a3bc405083971db6047c7cd84fd13621e34080806080d72d545ac8735109e0b6c07f832080c3247c03581a080bf0184284800116aa02c400c8f9b082203645688b5f00622d6459288890aee192c45787f90a52295c20e80a1020e2d642098dd51ae61ba424e85351d12295c5aa87730aee22240828b2515a210b448f85290ff222bc325841d014226c43c6822b094210ac2a083a31de20e5c76d8fc7080a3c7402f84b906720d9c32986550c6610fc2e382a70be20f8c19086ad033a02e424181f70eba362428580f10cb1047e7e38b590826375424e8535094210ac2a0854906720d9c43587bf00be041a080cb590a16117c0cc406196aa1dcc06c8ad1006210741f6891f16be295c74e8e8901622d645928fc7082637546b986e9093a14d444481050aee192c45787f90a5202841cb8edb0456128421585410a920ce408380011e3a3bc45af840507420e8c4d8842d14ae35cc3748b55111214a402f845b06ce3e6c27e87af0caa22ec3a280bf00c2133402985670c560c5447d850b061d03de7cd81f481b300c45ac8b550aee02c45af8a571112041432588af0ff214a4568841d164a028408383a11176093412386c88143158c16680330d4602842f8403180621574592842d0d620bca068c50904cd01ae16c85ec80830d4435e403785b222341ce862e80633bc40588001085a0e5c5928fc70d622d4c06f80d71a023c7470080371d120104208806b0012142406881b30e7206d40cb851f0b9e120c330849102a620741f9840b06aa016c0aa8031071d01067008dd51a02112424e8b59082614d401b8e8906063bc45af80b1072e3b6c5928fc70d622d4c06b84051e3a000474e83ed0a920ce4020866500863e6c1b3845b0f2610ac25088c51a02112420c8cea80830c247be8f6d080a3b6c6ea8449093a2d6420985351d120c0c1f68e9d0a920ce42a8874b0ad62c947e38d7302fa1284215879308b63bfc78a87590e263e0c7c9821b07c20d2c7b880411e223bec77286d31d221f5c2148cea81a33754224849d16b2104c29a83031db62d7c2028b551ae600640be8f9b094210ac3c984b906720d9c06c865280870e8c21684d70cde13f40688177032e146c28f848300ee10ea01bcef107420e8c5af80b1000210b41cb8b251f8e1ac45a980df01ae340478e83fd035a1f0c19d8f9b01ee06cc46e805109ce012416981b50086146c235846909220cf41f283f1082a00dc0f883f881ef3b6c22484051ae605f4250842b0f260d3406cc7d7085233aa068c4d70b0e19ba066c5b3055902c65ae8396814323ec34c406f84462312000c06f01b200041a2813105a5022641e883b025901be0378b59164a09ca037c6b103fa30240668b5f0d0a2c2c04480f70a5222bc3258a5700de143c180820b00a603440ab8581023e0464057821711e6198c2d7406f80de2c94139406f839a127400086651b12364446284a10a662d7c07b80cd0d6207f474e842b00de03641cb406f80de2d7c07b8a570d6202243fc81fd163e03343428b0b00020ff402880b100021ac404480a101b102c60f180b510ee082c399872b05361af405887090e1a050c410406f9d120fb42a08549020235d40fb88a903c201bc0668b271e3a2c947e386b116be00047cd813b08d9040648f88f3159214a43428b0b11121cec0b282d70201050e31a8726821b0ce42af41018146050a07bcb25019a000406c8b5301ee085c1fe891f083e014c09886890792040207bc0d9000203dc3588089164a10b409887170d1201141284101836e1e7207bc0f71b1222b408087f90d6207f40378c09019a2c2c5af8087123e0ec41da85e9018a1734039839f13e627d42df40a18262028408640f781ee2c9413940f799d6073400086650832231425084cf1152202c0808edb093a14cc0378b271e3a2c947e386b116be033420280d91f360784149813b01d203dc1fe846c81ef199467581cd0832) (ReplayFast.packedGroup 6 0x2ac09543bb85b219b2190c6a107760f6c2e542ab913a0fb20a6c14d0945042e219832d055503665ac8b570e8e0c8408584de817702ec3258b590aba03620fec619013a2d5c27881a1154e07f219fc5631622041a19eca3b0c09097e18f833f067a097a128cb5704de041c5ac8563115a1a0412843b396be262c4ac895312be0d0c50583b2868f2d645af818d0e7a19243288b5d16be0b44324812d05be154c1a3853d082906260c4866884db09b4244400180022d42214c17d16ae361c21783ca833f03841e986d9033e1bda16accff16a6370418387a50dce070e0ff82d480af0cdc0e18056884308ac2f7888f1b8210840fb4145828a050c2098dc101c1048606f8120841b2d4c06b87dd1a02036c10684218002361a00ac543002902163f6808502b1107e1a48b58823f1fd408f441996aa0a6c02885a2882f067440843df81421c8c43543419b0e0f7c5ab411f823e196c1a0406596ae2b8c34280648703047c1a0c3410701028e58580a287030454079c61301e507260008d871aea33fc477850116ae38046eb81c8839f073c1c0441596ba0b440d08481000a0b2c2ca43ff86be0d8c24443f996ba1a1458580c507f109de5ab8ae316a609dc03243f996ba2d645ab8ae311e62c2c35f856d0bc6262c16c84e10b0617341d7812516262c3c52082fe81eb2d5c5a985e516be295c2ce864101ea04b20efcb5515a2077a1f9c4d90e3d06661e28a4f055d064e76d87930526064c0ec824b0c1610943f88195061206621d7cb5d0c62282c1d740a38e76222405143eb96ba214435b84d884fb28d448e827c87c3130c246438d8c4e0e3210dc0af04350c1647c830487bf2d546b9854487b7158c08342db949e216a16bc4e702a20b5c16541ad92f20b6a0a9cedb0ca619a476d8b5d0c16054c0d68384879f2d542e187cf0bf2019a1e5c8ef060d019e0338b548393072438243c19a0214046c38b57099e01ac355888e83930724313888e80cf170c03343bb96ae22e434042bf89520afc240438d8cae21cc3ec434d9eda0e34184834c875314046c38b5716aa35cc21788ef111d0576460847702b906e667f8d7311de14c40dc41c999fe05f41ed8b52837333fc5a984250372072209ec13d16a900f601e80be86cf3a742288366874f1e941d4830680170df4005439d8406002a1cdc4a500150df60da84a486ef0d2c25243078c5a183c23f84ac85731d64467830683570ae4295865f0f2206ac2bd43659bae2d641b2814486d71ab410f436787da0c420ccc7591df60cc433a856b119e066218dc6450cd10c0674e82fd07da0daa161c3df0795091e18087950635075e5ae82c305a2075a0cace9d048d05c67b68171032a04ec079811506120ce218ecae30f15041616887db02090c1e198836683b715f419a81db060e03cc18e83091f1d04fe1cf813e86833e3c1a0437184e6165a09fc73d027d0dae0ec8354869b21ac1a643678afa06621aac32910d6182c3ac83311146227477d8675119e15f409d835501e50d465ab8d8906a10d5608a830906710d4633286e481b7370406d80cc869b15ac305813b0eb203cc3fa8339022906d60e681b503e10d2e28084490d39076e7ca81da86833e541f0411f9f26047a19ccf9303b50cd67b98f8086533a4c25e431d9f360c7209dcf9b02750c1e7cd830682ab13dc0aa431b897e055218bc33902a90c4627b8550861f13dc2af4301897e157a10dc62316a1081e103821e81b7036c10d42b581b60ad202fc05f16a9072628881c88203141c08040db80de036a17ec29303250be612c8192835f3df47b98f811f2a0d2c0d742db92ee0dea09fc13f03190b5e172883480df01bc0f8412982521862166c91f131e2b6431742bf85d6234a15ac5ad0cca033209fc749068103f6413809901f904ae09581a080d701ac6ef412b827e04ac1a942b196b2190c42884d0855b1cac277407b80f62d4a14acd7316aa3a2410388670c8e199c07642899b8235cc6ea843916b22d541e086e480eb0cb435740358316150c01a807509610a06024839a819b37046b9822b1b922d5406682850f4a1b1c6e085150f4a16a405441898e2a1e9203ac329031201d4235427b83161312137c31716c1099e43583ec849b361c1268b5683eb37040f88dc91b0e2d5c5aa8d7503ee07d204ac9ab012909461938600849b2d546b9842f0a05025647d8094848f0eec772422796ae2b8c3b5832684472d841cb40fd9b8203f436184250b521fc210dc1f504361a9435580cc843f3a7415f421b8c1e07d20fec76b064d07d66ea8ddf16b21e94210851483e307342a341e394ae0bf20cccf9b0331078635e873f0df106d60da822a83b73e6c1e741af87c206ba0e9c4250b3614420dec91f0c7906be08f81ae82f314ac0bc41bb95c61c7a0dbc4e70a2d00065938000836b1acc37b41af822a03ca0d6cefb05122272037c17d0d6601ba0ccc13b1f260664079407996aa016439a807905b506661e78114832b0c240b941719ee205c20c9ce9d07da15220bccf11056105de18d857082e71c4c2b841718e263e120aecf011e2d055677f856082a73bfc78b4145893a14d20a1c49d0a65002e005853282830a54299413b9f8e15fa08fcfc7035d04567e3852c821f02bc22a40a38132028a082ca05043d04062b981d281ff05045aa40f782f205ca04ac09504dd)) (q (ReplayFast.packedGroup 6 0x77c17d8631160a1f440c781d716420f0a041c0830aba083a041cad1163e247c0008b570ece2d6445687f9164207e40e887d1039d01ce0008b57123e2d7c2f4831116ba10147788b271e3a361c02a8b551ae61ba413484a511121d9c217856f16a2035c76d8e0107da3a747be843d00e612c41888b5d00022d5c2b78b5f123e17a4168819d01120892039cb591baa112c2cb8413115a1fe41a481f70e9215243c983f51572223c0ec8f6d012a1e94184874b0416092c2b58ceb1a02182c1ea8759097d01560008b5716be0154248808680ab235c5a880df024a235c25883a30f5a157421e831116ba00045ab891f16be17a41688b5101be06cc26b80ef05a6161c02280e500aa133403683b1035218c426c8073071e154c16382bf054a061c0db8217047601dc0c8840d025e121c041811904c60ba414c8214824b2d7c5ac8b2100022d5c456877d123e2b8c1888b5d096204942588b5f00022d5c3be891f0bd20c445ac87f9115a0fd426b843d16a201b407282d3030206c425e83ea836312c421e800116ae247c5af85e915c60c445ae8b510e3e068444683c5033223b424b824f08de119c11d851900ee0f82092c3cd076218bc27084d903622634092887a897f047c0ca847e86df00041b7807a84f309e45a94311872e1b020aac31102aa10143354495964e3c72246c00116ae2b8c30843d589ea0f545ac43f99ae62d5411581f707f111e63a5845e85db2d743608396837703840cf86d903fe16a46c481ba81db03b434d82ec88cb09641f6854888bf1dbc08a442396ba0e5a20cc8cf0a5615ec19a402d846200b2204cb5f14122c3c096417f96aa0a6c0bf870a870309bc5ac4335866a0c241c040dd96a203743e184bd000d0fe62f783a687eb00041fc422196a20004024822108f10e361c68b5c821715d4085431d96a215d420c413b96ae1df418e40f3827603ca11dca3504750f762b1855d09910a5614a840085af053c16b41e183c22d4210ccd8908bd04fe10c813e85ab06d416a42bf87160afa100c20116a10ece000847886cb0e943a7428f82620a3a139c40904e5025e047809685570aac5a8435b874a26ec5b042b5856a036a163c2c711a9001e0038b5081cb0cdc07241c983922d420d9c1b316a105160a2836486570e941fa41fd96a6295c4218422811b25c44b9837a80bb2d442588b5f086622b407881fd0352190c505812d0ac613ec56883e30bd6014c1388495071e0ecc1958977035a25e45a984e1033a0b2c02e87d30d520d6c04643b386861d744b889731046120a138c12d0ac6053440481ac817325741d940b181622d7c4568767140a282450582d108ca0c9c1388add0f02079c05c873c86772c9c78e8e9d072e3b6c77880011b823db47be833b09220c242b58e8908b637541f6860b0bde1d641d381eb023d0e266808428847f37ac36381e9047e007c36b43578816123a136c26d09190a8615083a10d810a86071839706ad07ae2c4847e81c70f745a880df01c6069c5ae84bf01ce12c40f5427389c60a841c441eb96be2d4c35a85e114ae192c4578273067e141447d81ea8517222414540db9b0e2d5c37380da89871fd408ac56b02760ce4079c11501e505c63ac856505721a7c0b844bf86ae0e845a8823501c512f611a82d289630e941fa44a9878a28b41f244079b122d5c0008406893b36245ab80011b82080a08acb250229001e5928006823f2c9408f4251964a09421aacb2506a90e06592838083272c940c942b9964a0ae21a6cb2506990c06592830086e32c941b841af964a06ba09dcb25027505c6592817084e72c941394223964a088a137cb2504dd041e592810689372c9438c4375964a0dd2112cb2504491246592827289172c943fe4489964a1ea2107cb25041d0fce592871687232c9427542f3964a0bca182cb1116c10ab6403810f02361bb2093cb5516ae10bc6b986e904d2361c700830703ed001e5b0800706762d5a003cb61024e150c003413d96be15bc1f9412788662d82003cb610aea13ac5af819915c61df45b0839716ba0e942b18b5f123e17a4182855d16b222b43008007100e192415340078e8e027c5b088ad000e02442f1812700d204f2003cb61072e2d745af8007073e0ab2003cb61072e2d741d183a1074a15d4003833b04a1066652b8391033111fe23f8b5e840317dc100447f9de2101444a41e187fa078223cc0150262061223bc10f04ad04e65a98b5902722d7a20cc001038200542c640078a862d4420c800686df0dbc5ab433386660b4a13cc20b04f2063223ac5fb0bfd11b621e84d5088101363bd804c85b70b6c5af446996aa1d8402c44658b322d5a05cc831106602e215dc49302660782155c1510df5097629782ba82f319a4155407196ba3b6c2028178809b013412e807082d715d426b8433099a14340c5854305362d5c0b58671103e1f4c27084bb00da067407280cb030903960df80e50d2d07ee26b818b03f618da22fc20307a606d2229c7030a9910fe251845d0eba158c1c7842d06f101c626a8070887700046e08cff069617bc16a84ad0cca06e220fc2330462107a21ac4ad0f4a070c21c43559db61e4c74e83ed06a907ae5a98b5f0c9607ac39e82a6885726bc4d583db827e023c06ac7bd065d025e5ac809701a90cbe2e8832e825723ec12a40ab95a205940c687bd0ba6) (q (ReplayFast.packedGroup 6 0x764568872903520bb45a884b707be182c3ac82b90aca11fc04182c311e61fc46758439037a11d42ea809519fe014c522813680873bc47448e01004235cc37481450606038436c879309720efc0ec8b5515a21ca41768b510cce33ac21087a5096e0f7c30587590572159423f808305861fc421c842519fe07dc0a780df1b120e4c15187628083184c5a8804307fa1b1c2488dd5004235cc37480551b82038436c81451c021e4c17e8e9d0a86029c019842d164e0c247be8b550ee61ca41df81a904e62d7c77880730bde1e941b38ceb08a22b441f6803100f2228c3f8843919fe053c06f877b07e204dc080811b0ea6010405e829700a6123c169846108e501e67788f1d077e0bb4263860b057211fc44e8edb072d01ce6b9822a80871b1c2488dd5004235cc37480551b82038436c81451c021e4c17e8e9d1d120fb43df861302aa010c33487a50bde08aa021c3ed164e3c741848f7d098e010a019cb271e3a0c247be80211ae61ba45aa801b05da00cc2488dd5028a08ac25085970de208dc11a831f0c663a2474e805505fa06f41f687bf0dfe19a426381b10aee010e1f683bf05da3bc430582b908fe227476d8396806701e41768b510c262d7c325832b07460a841e4807306320c7c52b8055034e01f45c58543067e060c019825b0e4223ec10585ab055a010a039c3c905420cac3098b5f00422d543b981a916a22b440538491020e0cfc0398089011e022c04881a30b7a02ac1698315054601f2044c61309163b6c77883bf1d1238040108d730dd23df41848b5f05da0cac2488dd5028a0c0c3638107067e01cc6e080e10db21e4c25c81d916a2029c32588af12462c9c78e8b550ee6017c0628807100a1cf411585ef0f4a194c30587590aca020c04484ee818b1324440829104c101e62488b5880bf3bc41df8e89004235cc3748dd5028a0c0c07086d90f2612e40ec8b550ee61ca41768ceb045617bc3d286530c160ae423f82c30fe221fc43b843900be33fc36f82a680e700845aa8ad116be192c3b981a905da000458f87f911120a2c28e8b5702062c8403c8679058219641a988f700e502de05388e2812b053c0b382e0805f22bc17686850416218a016c055164e1f0a010c0211db6073c5a98095024202dc7be8b510536029c360814f1de20bb40168ac911e6247c062402d9d123704680844901c20504700830316a20a6c05386c716a6053c1df802300363db4593802d0316150c3268f1d1baa095c36c802f0f2612e40ec874b01061d64305845b0ca610443d2802702960602041cf6d010500860e78b53004102de06f8b50812b1b041cb8edb03ae073c5a980550d822c9c2088b5101be053c21680950aba02dc0a3814904d60acc33083c70bb20d741b08482812b3bc41df86c1039e2d4c5938b5100aa1f0c7448e01012a0c0c68080010a02361c25283710f2612e40ec830916ae037c7be8f1d0506053c5af872903520bb46ea808719d60f043d286530c161d642b281150fea3db447982d90246029c14d82ce83af12445ac41cf8d822d7c0eb81cf000206a4018cb570efa192c457891f02760aa457182d90e9200c447d88f9041602cc01d41d78a86073c0c58b510536029c13282a105a6011410041cf89222d62090cb5100a20a6c1fe81208393101447041b78ca604320aacb5f1de205520d8c4c7048d06465a988ad0cf2177c0f782a0830f04c45aa418184d217ba0b9c3890cd104f60798b56824b158c2274041869e0102077c0ef16bd03e65aa8131068a0b4a079c00116aa2d442c78e0105da1b04098831d164e3c74079834505a503ce6e08d750dd2038411583d30f262d7c2028ef11d122d445aa8e9d07da1efc07987590c1621ac2638edb0cd2009c2a740f39eda2d7c1f68ef11d12370437480e102860c0c11583d30f2612e474e87bf02aa1d2c184817301e60ce47be87f481df22bc32583dc818b0b3c1e8406b99d60f5202ac6130002361c0da8b5f062203bc02a800116ae1df41da806b1b0e1294360842d1efa3bc45ae8405012a2c9c78e8edb1c020fb474e8a7d06120dc43c982fd04960d9c30582b908fe22743348e89018a021c2ae82f2818b0c445ae88f3161600045ab8055123e2d7c2f4877d15c60314446848d075e24ec2b640ef80d600046c384a51efa3bc41888b5d16be101402a8095164e3c7476d8e011eda0dc4184879305fa092c1b3847880d733ac700800116ae03e4077842f16aa0bbc3d286c1004e35d43138647085a247c5af85e906222d745a8806b00022d5c07c80ef085e1b04013862715c61df42168b5f06222d7448f88b30452078c0ce81250ff20fac4d84125844a0722035cb531a02035c06f806b1bae375414d83f3115a1fe44d8855307d610541c640f980022d5c02a891f16be1df4571831116ba361c09285e5045214a417a88fb03ee35d40e380f9065d04960008d8716a2133c67540ef9c02186c20987a5111e09bc6ea40958002361c005408994e23db47be80838612130a02ac91f01060154000831116ba2d5c5a98b5f1166295c46a874f09b214a43464083800201545af827716b210f42ae82f280e700045ab88b304161ee202ac8d700aa2d540008b5706222d740398b5f15c6247c2f4830d0962020c1888b5d16aa10cc568800116ae247c5af85e915c622242b78b510332126426a8603027a) (ReplayFast.packedGroup 6 0x10cc02f8b570efa00145aa8423096205bc5ac88ad09f60bdc24983e3090a06740fc82c91416190c096400b80be2c9c5a8839716ba002c00787c300ca0162007c00b00be2d5c3be8005000e0054005800716a20ff406f802d008e2ee421e84d505ca124c239800e802b2d5c1188b59115a08cc5a883fd16a6172432585e501ce0364016804703f9002e005849116b1002e248805f16ae10f4456839716ba23cc2ba868500ca01ac26b807300d6135c02f8b570efa0e5c5ae86851baa10f47448edb0046007c1fd8d87164e3c74012816307da00142ba8e0116a203c40de842f00c233ac38a8f7d014607c4005837d0db2370400a83030f26150c41a85ef09723bc416e87a503b2167c329860b0eb20cc42b580751d3a19a444e847f119e06bc2bd852b08021fc421284cf083a0f6c020842b110d01ce03987ad00e901ce26b8b5101be017c5ab8ae30efa247c21e839716ba008c012801f0aea01542f48015106a0a6c16e84c1034e032c11a81c51362178c1a3406d9c023a2402f8d8707360c0c25c83971db62d745ab8b271e3a007c012816307da3a7402a845b0f7e370418785ef0e963bc42b5860b0eb23a7474483ed000a047c23f889d123e17a40c4406b872e2d7402f8b570efa124c6ea843d115a3a2476d8023003e0fec6c38b271e3a00940b180050aea38045a88b551ae606d407881bd085e018437484a107360dc438a82d108423df4051864306061e4c3d28dc1097206dc329824d1de21fc430582c30eb211fc19888cf02ee06bc2bd852b080213ec195827080bf10f427e806b00be0cdc0e082d280d70b8c03f83e880bf017c21e8f7d164e3c7400f802502c6008c5ac8dd500f62d6402f839716a2108c593800500d62d543b98acb0742038c039864b00da026c0de85db07fa037400381fd008e12f203dcf6d010a03cc23684af1ae63bc41cb8edb07da3a747008e890dd20514181854903b21d2c2b580011b820384211801f037a226c36c879308b6182c3ac811f08fe227433487a50bde08aa036c0011de2007c0128163072e3b6c6e08d730dd20384700805f16b22d44211868500e608ac17c81d907a61e4c6ea85ef0c96295c1d080e307460cac01183fb1efa2c9c78e80050aea226c3d2824b0c161d64198856b00da2d64457864b14ae2d5427e843d16a2108c011801f083a1cf415385630e3606740cb843f03a202fc168805301fd01b603e83fd000e12f40d18427008e01b403d407d9de2007c01281631c0200046e08d730dd203845ac8b5519d608ac1e98793072e3b6c6ea85ef11361e94125860b0eb222bc3258a571d3a3df45a8842307da008c744841d123e19a439e889d054e11fc46781af0af614ac21f840113da1fc43438d89037101ee03d80798e5607f2039c0011b8235cc37480e116aa008c00f83fb1baa2d6402f8e9d1de23df41cb8edb16a2108c5938f1d004a058c1f685751c022d4c68080d701ba05f474481bd07a60be4675889b0f260764066843908b619a43f8860b113a10043ac847f0a560cc446781770af606ba035c57509d1017e5a8842300322d541a2813105a501662488b588087014c08e404184661cf41c88563004100fe67f8b530fe2070c14440339b820c1c0bc401185460a6c1a48b54801f09241228116801b0044007800d04920914269403196b22d7c52b878d0c9622bc08182a70bb607f2016c23505a500860958b5e803712445ac82a0801300846b986e90e520efc5a8800916a634040be84a102861b043098b271e3a38047be83710f2612446ea801b0f8600b46e086c7044617bc7788edb0f4a0c0401887f080371b0400d8edb072d006e5938e01004235cc0048d0102fa1ba425083710f263a2400d86c70c2612446ea8dc10bde1e9425b8ef102860a4c25c8f7d06123c7439483bf05da07641ef860b057211fc16187f119d610e2018c43919d5006e3608b271c0200846b980091a0205f437484a106e21e4c0a182931d1212e45aa8613092237547be8ad11e3a1dcc39483bf003600041418b5707520e5c1e787a51db612dc1ef81b716aa00045ab842f1b0e35cc1768ef10c1605c423f806b05850026360800909222d62004c2a1163e2c84010842d0066184c593804116a200241fe8b5515a209cc3e18b5f0c96124405388af0ee606a4176840b14ae103c1b2803f140e010c018831500a61af40b3813308ae21fc081880903a204240bd404380b20b4443b81ca807f0e841d18b5f14ae09cc1fe864b0a86029c216845d0686158c19f875d046608d425e84d30ea60a5c11e803f02660ba420d826c80630e841d182a3111201f42694009964e184c1cb8edb16be124478e83091efa06a402180091b8200040184009923e0bb407380330c2601040108d730922375467587290d8e38045a88b27072e3b6c11585ef0f4a3a2478e8f7d06123bc437481450606038436c879309720efc0ec84b707be182c15c847f05861fc421c8cff082208ec1d2824d00121b7c2ec814f0a1219dc33c87590aca020c1cf88f310fe2c7c5908b5515a22d7c32580a7115e10b40d4839300be22d430b82970ac60b640ad83c7029a044439b880906e5010e0108b550ee60a2c6e08b5f0c9637545a880a70d8e22bc700802116aa35cc48f804300e61e942f7822a80e73bc47448e010dd2051418186c701c21b643c984b9077e)))) (q (q (ReplayFast.packedGroup 6 0x2d64456864b09620e8c1d080030ff2021c2f3801109a2205440988170902281c15b839480070e841d1800f065a13ec2ba843d056e2d645af8003100e025c01b8b5501aa0082008c43d0aea00f2001c4b116be025c5ac864b001e15d421e877d006e2d442688041009a0ff410b8053157600f40058b510006033c2db828d05d6239c0ac820b0a862d540338011065e063c23b405396be2d6432581030962003c01b88ad05a20a9c1a9896c809b0cb45a88b270bb1010601b8022807b2b4c56880750f5a2d5201bcb5d072d00ae015810b001d00ae5ae8396801f2d7c1cb8b5d080a3b6c7788e9d001e2d44593804d01ba0fb47008dd5005635cc37481451d120c0c2a481d901ae01546e080e116aa10bc78e8f7d00160e8c1d0806b001e2d44026891f07420e8c2588b5f072e2d740158b550ece13f421e8b590bca295c325841d079a10240e0854315a22b8c590829f017e00f402086d10eba014c4c6826d0f02125c1c78315035200da035cd0102fa165c3c9845b0c161d641988ceb041a10e4334889d08fe233c2be83350af614ac0e08401007a0302026c0551b8200ac6b986e901c22d545a8800f164e3c745af839716ba101476d8e9d1de237545ac800b1c022d4c67f85c914ae19e433b817d19d6165c2f782f90f2610d40ec84b101421e3430584710eb20a14198833b0d0a04fa015c31d001d008e5af8b5916a6172404b80210415003e5a88b5916be01b41cb8b5d115a15d43be800f0646001c11a823700462c9c14d82d3055e03940df816b00ca04bc2a6402396be0e5c5ae84051de238046c3800b1baa01546e08d730dd2067c3c98e9d1db6003c0038b5504d200ac050860b04060be40ec842f046a15d45a8819907fa1df45ac806d1efa33ac126802314663c7416982af0eb2011c25883310d7a1e340f480150fe2035c155814f026a06541fd8d0108fe15ac035402396a22d645af806d001e0ff40038bb90b9210f41198011009a2d5420f8885112203c41cb8b5d11e62b54011891d146a26a40408b2305fe02c44a6821b0715008e5af839716ba10147788e011b0e002c6ea80551b8235cc374819f0f263a7476d800f000e08cc5aa826900560284305820305f207641268b5116b201b41fe85c9055620343f881951df613b41988bb9087a0044026842f1e3a01546e08dd519d609345af839716ba10147788e011b0e002c6b986e9033e1e4c74e8edb0142182c3ac800f000e08d42ba8b5103320ff43be8f7d16b20b4c15780470962008c35e878d0ad607a400a87f101ae04d40ca8d0108fe01aa036c0e70a7101ae1038418805737046ea8b591c020fe2011cb5107fa002c7c58f8d1542129c00a82cb026d003e3be8b5f072e2d64456800f0466008c0358b5500562b545ae88f3123a28d404081e701ee13e4591898d0f0100ae78e8ae31c02361c0058dd500aa37040358d730dd2067c3c98b5900462d541fc800f0b4a08cc3be8f7d0aea0c24015406b8046015400785a504661df46c38f7d1b8237545ac800b0aea38045a8849505362b8c184806b085e0c9c67581cd03e2067c2f7879300560b5437f87a501be017c36d406b801e08dc11a8b5109820e8202fc2411bd500ae5af839716ba10147788edb08b6182c74e83ed1c0201546e08d87073a3a24181854903b21d64198856b19d62d6419388ad0c9e2d44334889d00ca247c23f80df119e0cd42bd852b080200ac342842f1b0e37545ac85a90fe2109426786dd085603241ed402b8baa0fbc1e2823a804701540078bb904662d7c1cb8b5d080a3b6c7788e9d07da38046e08d87073a3a24181854903b21df421e8f7d16b222b46ea800b1eda0c2401184950c6e0774571874b092e193c2b5802b00aa37046c3820316be10147788dd516b20c9c168805f0eb2182c22d87930db216a41dd81e880bf0c247be8b5f080a3bc474e83ed00aa37046c3839d1d120c0c2a481d91eda1d2c2b5811f123e11fc446889d0b5207c418d402b9aea009c3748669033e22743c9847f1df6054c276811e80470c247b6805516be0e5c5ae84051db63bc474e83ed1c0237046c3839d1d120c0c2a481d91efa37540058d730dd2067c3c9845b0c160a1c2b58b271e3a1d6408f847f113a19a4093400f8efa361c5af839716ba101476d80551b823a747788b59115a375400585751c02003c3be843d1efa0e5c5ae805516be2d64456800b0aea2d4424a8543061226c41d183a100460a6c0c584d7016e08b43d6891f15c607b40158b5f067e0e5c5ae88f316a217ec12882d118321ecc3628a87111900ae01584c080472d7c5ae84051db63bc474e83ed1c0201546e08d87073a3a24181854903b22d644568dd516aa35cc21780f10dd2067c1fc87930cd2054c44e875900462c94190402388fe0cc41fb88cf02ee02b419a400f867e26c4007857500aa0e841d1843d16be0e5c5ae89b1020e150c5a8829b0c6e1eb413d891f08f62b8c07a80eb0411003e5aa8d7301e21ba40cf879308b6182c0078f1d05b6026413e400f86123db45af84051de20fb46c3839d1d120c0c2a481d91efa1d2c2b58759023e1a8423f85cb02e62272005cb5f1c02003c02a8dc100be361c101800b086602145aa8d730dd209a41e987930a86007c01184af1eda3df4244846d16b23754036400f8a86002c21981fb001d00965a88332801f) (q (ReplayFast.packedGroup 6 0x2b8c675806f096a340402d8a570bca264c48f8980803301546e08d750dd203840798015004e0c247be8f6d03e2002a00ac00300520c242168f7d00aa3db42488dd516b20e5c76d8dc1164e3c7400482ed1c022d445af8ef1080a00d42488b59085a01542a1839116be2c842b18b51001a037c01483091efa3db46ea8dc105da380401e800305da10b402a854307222d7c2028ef10ac62d4400680df01ae3df47b684911baa0e5c76d8dc11d3a2c9c78e8e01002a26c41d1802b1a0211240708145006e3a241f683030a9207643a580830eb2182c22d879306e201bc675401596be158c00683091efa3db42488dd516b201546e082ed1c02362424e80151a02095447c80190bde002c1fc87a5044206f438a403d96ae361c078822715c622b410182d10c262c7c4d88251005604b45258d010a0217bc00587a51bda100c41687d1097500d65aa8d7501e607c414d818b0dd22d5c6c385ef01c222b425582f900161e4c0ec87a50e9616a4041882b0eb20c1c30588ef08b6340401a84e7009e209201bc0551b821124070861315c62d7c5a8800d01be0c247be8f6d0922375470083fd044235cc0be85ef00161e940ff85a9123e097c25483ee80572d644568ae316be09540108a570c96025c2f288f90cba082c379815700d21d1c2e5806101a60ff415687cc802b12746c4800305da2d7c2028ef1001a0c247be8f6d092237545ac83971db601546e08b271e3a38041a5859705f217bc3c981d90e96020c3ac860b08b6002c1d3822103a90036184842d1efa01542a18f6d092237546e082ed1c022d4467f844901c200ac006801480570e442b1802316ae362400c800b19d610ea014c77d0ee604f200ace9d07da38042488dd519fe11240a28e8906061524001891f00aa37040708b531efa3db45ac83971db62c9c78e82ed16be3bc42028a5704ee0764079874b037a020c3ac860b08b61e4c36c88990375003600d849116b22d4c02a8b5f14ae000c17684051de208d411b831f085a0d645a882bd07fa33fc2a183971db62c9c78e80091c020b4c0088047002a33ac00686bd0dae007c0b680290c2a1a9c2c98d891eda37040e680e11ae608ac1e9879304b2033407481d90e963df424883090512045419487f507be182200ccd890369005e5ab8d890cca0f2a007cd890369002e00182ed16be101477883971db601546e08b271e3a380417c83d303b21e4c3a5824b08bd000e2488002800f019402c4003801e000c5ab8b5f080a0e5c76d80011de2380420380071d120c0c6e08dd504321e4c25c81d91efa2d6459083ed123e005c11a8237164e3c746c4800b0aea042c2c683091d3a116c5aa8d730c1606f45688759066215ac00c8669113a11fc46781af023e15ec7b6852b11e610040128d9b1b3a199c21b82130d721ab43f981a911f2262c1f383d9096500960fb8dc107ee109452b87f1002207a200cce0107f1005e0018b57001e2c9c78e8e01080e001c7448303000237046c48dd516b20e5c76d80171d3a0fb410c8f7d0a921e4c5af845b1de2101418b860b0eb20cc400c83090ad600940018b570002002c5ac80170aea38046c48007001e2c9c78e83971db63a747be8b5f080a3bc46e08dd504321e4c22d860b0eb2101c744830307da152418b833100322d546b982a103820b4c02b880d020e15641ba8b51034a10f41d185870f5e13cc2d3868b03460c242b5854308c61a141bf873d19d60a341fc80ef0cd2340444e8289052a11fc0d588cf035d00967b6811f08fe227433483f88033000c18e8b56802f000c5ab810b001f2d741cb4007802e2d640018b571de22d7c0008dc1093a36246ea800b0aea38045a88405001e001c1cb8b27033208dc76d8f7d1e3a03741478b5319fe2d546b98449069623bc675819f05f217bc0e983a70f26076401f824b032a182c3ac833108fe233c2be81af0af614ac00881e908e20daa00bcb5d072d00463c684b0801f2d4400c8b5502fe0d141694003801e2d7c5ac80030ac600ac01b8bf7087a15d415084b1065a1df44568b51164e2b8c009819d0d520da415783e5042e247c00880b91296077402e8b54802722b40d6808d03f20dec063845906862d7c1828b0f16260e5c5ae8a0505a22c7c3ea40038aea003c196801316aa2b4401b800316a610445a880df04762d7c1ad877d072e00ac5ac8017007a009429b8dc116a2003c0018b53002634040208b270f8501065af8037080a3bc41cb8edb1c0200ac6b98b550852361c1bb85010b2e1e4c6ea83410fe20ca41ef860b16a2035c7be8e8905863bec2768040807b1fe41e782b10b6100965af8037080a0e5c76d8ef11c0200ac6c380031a020ddc28085970f2637540098d7316aa3704214834116a2002c0078b5301ae3df45ac82cb007a2aec2ba8411065a2d4406f823b16be0d6c4768525015e2b44012898a807b07a43f8832907be182c01e8b51164e1f0a01ece89007a0104161825c80832d7c01b84051de20e5c76d8e01005610a46c383770a02165c3c9832907be182c6ea8449028a0a4c07481d906623a241618efb007a14ac03888cf0afa0cd42bd8b271e3900f6744842f1baa38041218cea804b252c4a683fd0085005e5aa8b59115a1d1c3e581f8802715d4007800316a60cb427d843d004a004c00b82b68007003c19684fb0aea10f41cb803716be) (ReplayFast.packedGroup 6 0x2d5a00bcf7d16a2002c5a980d71a02184c1768405002a35d437480551c0233ac27f82b51de2007400d400b8006302400580170cf219dc1cf83b50041005e01580170032247c52b8b1f09222d6459080551b82375400685ef0016380436a8039059a006c3d281ff0b52100c38382e6805712445ac864b115e00ec010c019002a01546e084911baa00342f78e010be612b4184801b80063df41cb8edb001a01546e08e01002a35d437480e105f20bb420284910b2e1e4c22d810d07da3a243098e9d164e3c7400d4017800600647be83971db6003402a8dc11c0200546ba86e901c20be417684050922165c3c9845b021a0fb47448b59115e2c7c3098b2116aa002c74e8b271e3a33fc00b801516aa000c176800b09222d64032866519fe00647be83971db6003402a8dc11c0235d437480e105f210142cb879308b60434564891f07da3a243258a57115e2c7c60486130d0a2c846ea85ef1d3a2c9c78e8b510cf219dc1058ceb0c221cac21a8ae30cd2362444e815d0eb20cc40108ae31b122b641f68e8900aa370474e82ed0d9a256c68b816106a228ec20084030ed20f5c46781da804302d407d803905ce0ae431c85a9043e1da200bc5c910c6005c01c801b8cd222740ae847f057100662488b590c96295c30982ed00161a145a8801516aa0a6c59383fd00a20064073820b0b2215340d3872b063e0b4c1f284b1026a1e3403288db03f900662488b5905da002c00d8b5109222d644578c09002a2d5414d80df003200545aa804902620b4a00ccb5715c61794031801908a602ca00dc065002a163c5a840158c2633ac00a8773001612445ac82ed16be2c843428a570c96006c57185e50042018c48f841d08560b34368873d081226340898348803700542488b5900060bb45af8a57003600245a88b571b1207dc6b9813100560ff40288591063e0eac67f86e71a2e34540b684e7002220d417284708057003402a8dc11c02073407082f9072e3b6c778800305da2d7c20281d909222d6400a8a570b2e1e4c7be8dd50bde3a745938f1d1d1206f422d83ed0c160c2415c801108fe1c5431240218cf219dc09f401b839a3df401582ed003610145af401b9de20e5c00680551b8238040e680e10922165c6ea85ef16b20e9c0a2801500062c9c78e82ed123e2d7c52b801b002236243b885e90e2a064a00dc00305da002c3428e01001a124402a8dc1039a03842cb8793072e3b6c6ea85ef16b20e9c125860b05f204340a280151d3a2c9c78e8b5106120ae433a8efb032a0fb444e86691d1210741fe873d0036008402383250d7a0f94258813500620cfc00f829b0cca110c02f8192804301542488b5905da002c342873d0a86192c5a88021005a19dc4d782d30dda043c13a402196be12445ac842d0a860bb4309802d05be0b4c0108672805701546e084911baa00342f78b591c020e9c0708597028a3df400a839700062c9c78e82ed16ae03c41138ae3085e17941c28ef10326006438a401d872e3b6c00680551b82380407082f90922165c3c9824b021a37540058003164e3c74004801c803f37546e081b9007d005602a8dc10922375400685ef16b20e5c76d8e9d00062c9c78e82ed1c022d445a98d0101ae1124070859705f21e4c00a8b571b12184c5af8ef1080a07647be801f074e092c184860b057211fc0ca83ed113a19a47448ceb051204c402482d2803f00546c48b5116a6035c68086e719d5007607e8354802b184c0018ae300162b2c00f849116b2000c00e8015044e0bb407883851b0e2d4402a829b1efa10bc571800d1b82340422480e10b2e37540a28b5301be035c1cb8b271e3a380455b8b5f1de233ac26780db032616a429b87151136001447c8151009607840948a450231007e48f88b4803b000c7be842f15c63804006849100aa3704680844901c2165c6ea814516a22d4c06b800b072e2c9c78e82ed1ae6007455b8b5f1de2101467584ff019a064c0ff85a914fa17a4446401d8006002c3b983b4802b04c45a9887d000601545af849116b22d445a980df02620bb40068dc11c02340422480e105f20e5c76d84051de2076414d8f7d0b2e1e4c6ea85ef1d3a2c9c78e8e89037a116c1f6860b05a61d0c02283c90232054444d81710f4a07aa006cb51003a000c005801515961dcc2488b5905da2d4445781b5045636246b98ae30bca0a6c0068b5f0d0a295c325891f076e29cc1058157072602bc20e816508561cf422a401d96a6340406b806f19d500665af8a570e4d00566ba822a801b12445ac8b5100da2d7a005cb51001a035c005801f0032000c2488b59002a08cc0e6800b04d2002400e838f16be2c84006842d0a860e5c58f81b5045636246b98ae30bca0a041528077123e0de4317817501dd007e680806f19d5002e02a8dc1039a03841848f7d1eda002c02a8dc1092237542f7801d00320054216854316b20bb470086ff0f4a02740de8537047d007600182ed16be1014778801516a2003406f83091efa3db42488dd5072e3b6c02a8dc11d3a2c9c78e80091c02007400f802b0bde184c01a80551b8212446ea802b0bde007c5af83091efa3db45ac82ed1c02295c00881cd03d203843d2800a806b340422480e10016165c17c87a50f2607646f581ff0b521d2c120823d069a1efc74483fd073100ae5af8b51001a035c0da8d891b0e))) (q (ReplayFast.packedGroup 6 0x11ac309821d06ad00565a8800507fa002c5938573081d001e309800305da002c5a8800506322c9c5af83fd06ca1f0c5a9875f123e001c00a8b550ee6107400c85a1163e0ee4590897b12e2006c10288af114a2d641de819b0176128a003cb2700162d4400287c3000e0bb200dcb2700162d4400283fd06320bb45af868507420e8c1b287c316a61d7c13c81a7030a011c00d8b5f16a6192c3c68078803712445ac401980062c9c0058b51000a0ff418c83e506d20bb45af868506ca1f0c5a9875f0012111c539839f0eea0e04017820b100e19244578139055a158c0b680d0802b0e841d1800b002a2d4200bc3a107462c9c0058b51000a1f0c67f850102fa35cc00ac13104a5004e0058d870a1236245a880050632000c5938b5f0f862d4c2488b590c9610b41fe83a107460bb41b2875f0012282c00c843f032e07cc218400f800a139c0d9842d16a20ff42a1829b03160bc415d846a80030bb4005800506322c9c5a887c300020ff43098b21001e2d5c0c88b5f16a6192c0008b5711661df458f813b104a17945718a57020a0dbc1b28312801f12445ac400d83922d7a002c00f1c02000c0028d750dd203cc0048b5f03e212841b887931d120e5c76d8ef105da10145938f1d1efa3db46c3839b060612e40ec874b01061d643058653004e2f445ab800d085a12442a18b5905be07d46ea8b5908261fe40fb82b10f4a20ac447400f801a247c002802900160bb456881bd09222d645af800f16ae03c457188ad05a212c405c85eb0f1e13844b989790685003e5a8800d001604c41a282d2801b00342488b58801b2d7c2488dd51c023a246b986e9028a0c0c001800505da33ac11584a106e21e4c25c840516aa06f41cb8edb1eda3df45938f1d16a23bc40ec874b01061d643058653001a36243b8842106ca1e9410682390e2900366b9822b16aa07dc006800108262d5c3d2842f111d00366e083f8800b004c5ab800516aa04c45a8800b068a0b4a002c61305da2d7c342891f002a004c5ab80011b823624479800b1c022d442fd8017058a0634216801b0922375400283f902621ce2002c49116be006c32482ed0d0a005439e8005072e3b6c77884051c023a240098407060612745ab80011b82003c1e987930972076400585091b123df45938f1d16a2194c305800d08fe0b0c00e8d73068a0ecc1d0401d9baa2d7c1fb8025115e295c1f182a6803712445ac401780060bb45908b1f1812184c00283971db63bc45af84051c023a240098407060612745ab80011b82003c1e9879309720764342891f002a36244798ac91efa002c5938f1d0126069c539872f0c220ee44b885231476005c6b981f7060e194c305800d08fe0b0c30e83f70e7a095423e8403107a030a00bc00b16a20d14169400580060bb45af80170d0a0e5c00a801316ae23cc564800b0012366c6ce866504261ae41088b55000a1dcc3c880a9086e1fcc590801b012629cc39786110e4a25c42918a3b07861814549849102be127c5ac401b91e60b140c68383067a14f200bc3971d123804009849d16ae00046e0800305da2d7c00b801b07a61e4c3df8465001636242028ef11efa2c9c78e800916a23b6c0ec8309092237542f782670c161d641988115119e11fc00e8e891b3636743238665042608445aa800501da1e440c4401d803a04c41a282d2803b3a246b9803303ed006e6c481b4802f12445ac4015802a12445ac401580262d5c00a800b16a203e200ac00305da2d447008e890026101c181849d16ae00046e08d8919d606d41e9879309722d7c2028ef11efa002c5938f1d0012184c00a84450262126c6b98edb03b2005c06b801b1252022c2dd87870122023c445401b9a020334329860b001a11fc16183f70512162c10940198cba0494285401781162d7c49487870122023c2b4401583460b4a009c4b10016004c2b180030aba0bb401184110efa0ed45398b1f0c262d445af8b5900da2c845718685123e22b45ed88f31592002400d823b074618cc00a81c507fe005c00c8ae305da0b4408281bd030e138200cc12d0c86192416c827f031a251c2da860112da006200dcae3123e2d7c0b085b912a625644af898d0c020d0c3a38a090899006632489eb031a12cc2da81a0802f22b43a380a5013e0eb40348186802b2b8c5af89730bc625e4117861080270164001877d076a29cc3098ae3085a0bb45af868500162d44456806d0032104400980030efa2b8c2168613074612c45a88b5f00da2c8458f891f00160bb45648411002e002c59382ed16a2068c1698131032e2d5400a81690bb1005e30886490812041c11a86330e7208ec5aa816112a625644c7898d06861e0418584688027005c2ee89730bc625e430882c5068619241688747002500665a9820b0b91005e5af837b033a00541ad823b0172058200ac36306be120a006c003164e3c7418482b880172d7c00680551b82380400a8d7509222d546ea85ef000600245a8800b1a02005c00c801b0f4a12b42d4882b084a23bc2c78d86803700545a8800b16a6005c06f8b55053615345a88055002a2d540058b53002e12443098003164e3df46e08d750dd2038400682ed080a3bc4680801b1b0e23bc00e83971db63c7470085970f26092c30582f903b20ae423f819505ae191c1fb401b96a2005c00a858e803300545a880170b1e) (q (ReplayFast.packedGroup 2 0xc645af84051de238040008dc10f8633fc22480e107fa184c00b83d30f2609646758b53092237542f78015001e35cc21a80e903b21d2c5ac88af07ca1d7c1c38f7d010600441b683690eb200344358329003e247c6c480130bca008c57180690ac6105c0e3401996aa014414e829b09ce062c0f2842d0882) (ReplayFast.packedGroup 1 0x1b041cb800109220a845ac40018016001418c8003164e00245a880070a86005400c8edb000e3db40018b271e3a0bb45a8800b000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80008400000a0000800000010000000000000a0084800000420000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80008400000a0000800000010000000000000a0084800000420000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80008400000a0000800000010000000000000a0084800000420000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 58, 83, 86, 91, 101, 103, 156, 187, 205, 207, 230, 235, 251] 0x80008400000a0000800000010000000000000a0084800000420000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 41 ≠ false
    have hv : Q7.OrbitH7.ext p d 41 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
