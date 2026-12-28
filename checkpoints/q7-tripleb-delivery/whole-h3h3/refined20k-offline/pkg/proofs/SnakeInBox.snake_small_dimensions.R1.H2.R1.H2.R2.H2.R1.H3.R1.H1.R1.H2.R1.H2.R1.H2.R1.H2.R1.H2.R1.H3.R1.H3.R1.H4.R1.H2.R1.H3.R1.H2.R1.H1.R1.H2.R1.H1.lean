import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xde1a433827) (leaf 0x131832))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1622b41882d)) (.fork (leaf 0x16e2bc548a7) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e23bc678af)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x123896)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1de1bc35867) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xb4561234)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xeb5cf252)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ee3646b857)) (.fork (leaf 0xf61bc3582b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ba3544e895)) (leaf 0x1da2c4568a5))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1f23d4798d5)) (.fork (leaf 0x15e2444788b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xdfdb824c)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ea1d432835) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xc4d82302)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x11620c05803)) (.fork (leaf 0x17a2844e81d) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xce19431823) (leaf 0x12e82c)) (leaf 0x1be33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 16 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 13 5 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ba3646a895)) (.fork (leaf 0xe21a433829) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0xee1cc2b853)) (.fork (leaf 0x15e2b45588b) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f63dc798d3)) (.fork (leaf 0x11e23445883) (leaf 0x141852))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x12581a)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1e61cc29833) (leaf 0x13a844))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xbd5732e4)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x7)) (.fork (leaf 0x1b62744d893) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xf1ddc256)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b235464859)) (.fork (leaf 0xda1ac3282d) (leaf 0x114e22442))) (.fork (.fork (leaf 0x102139) (leaf 0x1be35c678c7)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16626c49883) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1288a0)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1021e43a869) (leaf 0x13e84c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x121812)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x4207c0e81b)) (.fork (leaf 0x16629451883) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xff5f725e)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(inc h 18 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b635c698c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x107607262))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x20230440841)) (.fork (leaf 0x1722a452889) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x18624c41803) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xd65a5348)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1021c434851) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xb8569236)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1422644a889) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xee5d5254)) (leaf 0x19a32c4684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x17e2dc578a7)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16224446889) (leaf 0x146685286))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xe2dbe24e)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ca38c628a5)) (.fork (leaf 0xee1cc2b837) (leaf 0x12de54278))) (.fork (.fork (leaf 0xca13424845) (leaf 0xc8589310)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xfc5f13e0)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 17 6 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 6 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 21 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf21a432849) (leaf 0x10d613266))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x2023e440879)) (.fork (leaf 0x1131ab) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1f63cc59873)) (.fork (leaf 0x19a2b44688b) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xdcdb2362)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1be36c6785f)) (.fork (leaf 0xf21d439835) (leaf 0x126e46274))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xc157b2f4)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x72064)) (.fork (leaf 0x17a2844e89b) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xf5de4258)) (leaf 0x1a233c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1be3746d89b)) (.fork (leaf 0x10616d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ea3cc728e3)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1aa2744c895) (leaf 0x14685c))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe7dc8250)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x102a03) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x122894)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xea1941a825)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1025fd260)) (leaf 0x1c234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 111 [109, 103, 47] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 4 7 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 19 7 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 15 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b635469893)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x105e04406))) (.fork (.fork (leaf 0x720d419815) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1622a453889) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x2023c4778ed)) (.fork (leaf 0x12622c41803) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xd55a3246)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1de1bc3382f) (leaf 0x11de34270))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xb6565234)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13225c4a889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xed5d3254)) (leaf 0x1a23346588d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1be35c4b857)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ba36c4e89b)) (leaf 0x1da2b45282d))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x12223c46889) (leaf 0x145683286))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xe0dba24c)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x1d2394718a5)) (.fork (leaf 0xf21dc33857) (leaf 0x12be50278))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xc6d8623e)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x12222408809)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xe619431823) (leaf 0xfb5ef3dc)) (leaf 0x1be33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 17 4 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 6 4 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 21 4 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1d21e434867) (leaf 0x133836))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0xde1ac33863)) (.fork (leaf 0x1762bc558a3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ee3cc69873)) (.fork (leaf 0x15626c45883) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xdbdb035e)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x125643484))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xbf57723a)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x5702e)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xf3de0258)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1f23644c859)) (.fork (leaf 0xda1ac2682d) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ba36c6a8d3)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1141f7)) (.fork (leaf 0x16a2744a893) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xe6dc6250)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1f23a4728c9)) (.fork (leaf 0xfe1ec3583b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xce595242)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1422741081d)) (.fork (leaf 0x1c62ac51883) (leaf 0x151872))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x1005f93f0)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 19 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 108 [124, 76, 44] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 15 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e635c69893)) (.fork (leaf 0xd219c32849) (leaf 0x10960b264))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0xa213c2684b)) (.fork (leaf 0x1d22e454889) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1f63d4798e3)) (.fork (leaf 0x19224444809) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xd85a9248)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1e61ec39853) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xba56d236)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023e478881)) (.fork (leaf 0x1b22844c889) (leaf 0x14a864))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x12b8a6)) (leaf 0x1da3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1c23646a8c9)) (.fork (leaf 0xe21b43584d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f63cc5d8b3)) (leaf 0x1622bc558a7))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1a22c448889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe3dc024e)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ee1dc33857) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x105145) (leaf 0xca58d240)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x7a0d40e815)) (.fork (leaf 0x1422744c821) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x12f8ae)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 14 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(inc h 7 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xf61bc3686b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ba3344e88d)) (leaf 0x17a2b45588d))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19a2b44e88d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x12689c)) (leaf 0x2023045c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x2023846f8d1)) (.fork (leaf 0x1ea1d439865) (leaf 0x128649276))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xc357f23c)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x2402803004003004)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xf7de825a)) (leaf 0x1be3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1f637c6d8cb)) (.fork (leaf 0xe21bc3382f) (leaf 0x1378be))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xb255d2b8)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1aa2d44a815) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xe95cb252)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1da394668ad)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13666527e))) (.fork (.fork (leaf 0xb212422809) (leaf 0xd1d9c336)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1035ff260)) (leaf 0x3a03c0700d119c32048050))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 5 4 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 16 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 23 6 (by decide))⟩,(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b6354698c3)) (.fork (leaf 0xde19c23827) (leaf 0x105603262))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x7a0ec1a833)) (.fork (leaf 0x16e2bc53827) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1de33c5786f)) (.fork (leaf 0x2022043e861) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xd4da2246)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xde19c2782f) (leaf 0x138840))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xb5563234)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x10ea1b)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x148860))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x12a8a4)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1be35c63857)) (.fork (leaf 0xf61ac3184b) (leaf 0x110619430))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1722dc4c897)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1438d6))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xe05b924c)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1da3a4728e3)) (.fork (leaf 0xf21dc39857) (leaf 0x13c848))) (.fork (.fork (leaf 0xa611421803) (leaf 0x11f88e)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x14620c11803)) (.fork (leaf 0x17a2744a81d) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xd619431843) (leaf 0xfadee25c)) (leaf 0x1de33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 13 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 21 3 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1b235462895)) (.fork (leaf 0xf21a433849) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0xd219c32863)) (.fork (leaf 0x1762b4558a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x15623445883) (leaf 0x13d673282))) (.fork (.fork (leaf 0xda14426845) (leaf 0xdb5af24a)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ba3546685d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x124e42274))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x11d80a)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x4e01c)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x12c828)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1f23646a859)) (.fork (leaf 0xfa1b43584d) (leaf 0x115623444))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1ba36c668cb)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x13a2644a893) (leaf 0x14585a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe65c5250)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e23a4728c9)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xcd593242)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1c629c51883) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xd219422825) (leaf 0xffdf825e)) (leaf 0x1c234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 15 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b635c69893)) (.fork (leaf 0xe21a433865) (leaf 0x1328b4))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0xde19c27847)) (.fork (leaf 0x1722c454889) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x13224444809) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x10114b) (leaf 0x124898)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e61d439853) (leaf 0x1398c2))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xb956b236)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023fc60881)) (.fork (leaf 0x1b22644a889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xeedd63aa)) (leaf 0x1a23346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1b235c6a899)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1722dc5a8b3)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16228448889) (leaf 0x144858))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe35bf24e)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1da3a472865)) (.fork (leaf 0xfe1dc33837) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x120890)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1822844e899) (leaf 0x14f86e))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xfcdf23e2)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 17 7 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 21 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d21a432849) (leaf 0x10de14266))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x2023fc4087f)) (.fork (leaf 0x17a2b4558a5) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19a2744888d) (leaf 0x14167b284))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xdd5b3364)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x10d1df)) (.fork (leaf 0xfa1d439835) (leaf 0x13b846))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x11e88c)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x2102202402803004)) (.fork (leaf 0x13a26c4a88d) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x12d8aa)) (leaf 0x1de37c688cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1f63746d89b)) (.fork (leaf 0xe21bc3584f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0xb155b2b4)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x129822)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1021f43a83d) (leaf 0x13f84e))) (.fork (.fork (leaf 0xd212423809) (leaf 0xd159b244)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0xee19c1b827)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x152874))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x102dfe260)) (leaf 0x1e234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e6354698c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0x106e06262))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1722d41c835)) (.fork (leaf 0x1d22a453889) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x2023c4778b1)) (.fork (leaf 0x18622c41803) (leaf 0x1408d0))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xd5da4246)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021c437869) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x11b806)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1722644b889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xeddd4254)) (leaf 0x19a32c6284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x11161b434))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x17a2d4568a5)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1a224447889) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x12789e)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1da39471865)) (.fork (leaf 0xee1cc33857) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xca12422843) (leaf 0xc758730c)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x15222414809)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xfbdf03de)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 17 5 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 6 5 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 21 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1d21a433829) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xf61cc35863)) (.fork (leaf 0x1762bc5582b) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1f63cc71873)) (.fork (leaf 0x15a2744688b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xdc5b1360)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x126645274))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xc05792f0)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x6a054)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xf4de2258)) (leaf 0x3b06e0d019a3286208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1101d9)) (.fork (leaf 0xda1942682d) (leaf 0x11762726c))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1be36c6b8d3)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xe75c7250)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1d239464869)) (.fork (leaf 0x1f61ec3983b) (leaf 0x13466127c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xcf597242)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xda19416825)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x1308b0)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 19 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 15 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e636c69893)) (.fork (leaf 0x1d21a433865) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x720d412815) (leaf 0xde1ac2784b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x19226444809) (leaf 0x13be70280))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xd95ab248)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1e61cc31853) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xbc5712e0)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xf0dda256)) (leaf 0x19a3144684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1c23646a859)) (.fork (leaf 0xfa1b435865) (leaf 0x114621440))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1da394668c5)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1f23dc798d7)) (.fork (leaf 0x13625449883) (leaf 0x14968b288))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xe45c124e)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1021e43b875) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xcb58f240)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1c22844e891) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xfedf625e)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 18 4 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xde1b43582b) (leaf 0x134838))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1de33c5788f)) (leaf 0x1da2b45582d))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19a2744680d) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xdf5b724c)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x2023846c8a1)) (.fork (leaf 0xf21d432835) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xc3d802fe)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17a2744d81d) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xf8dea25a)) (leaf 0x1a233c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1f636c698cb)) (.fork (leaf 0xde1ac3384f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xb355f2bc)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x10f195) (leaf 0x1478de))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xea5cd252)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1021fc3b83f) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xd214424809) (leaf 0xd2d9e33a)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x153876))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x103e00260)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 13 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(prev h 5 5 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 20 6 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 16 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ae35469893)) (.fork (leaf 0xee1bc33863) (leaf 0x1318b2))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1622bc1882f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fe3bc678af)) (.fork (leaf 0x2022043e879) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xd45a1246)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xde1ac2782f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xb4d62234)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12a824)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b235c4b857)) (.fork (leaf 0xde1ac2582b) (leaf 0x110619268))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ea3545a895)) (leaf 0x17a2c45688d))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xdfdb836e)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e6394718a3)) (.fork (leaf 0xf21dc39867) (leaf 0x12a64d498))) (.fork (.fork (leaf 0x9611421803) (leaf 0x11f80e)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x12620c09803)) (.fork (leaf 0x13a2544681d) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x12e8ac)) (leaf 0x1be33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 13 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1d21c434867) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x20238440861)) (.fork (leaf 0x15e2b45582b) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f63dc79873)) (.fork (leaf 0x13623445883) (leaf 0x1418d2))) (.fork (.fork (leaf 0xba14426845) (leaf 0x12589a)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba3546689d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xbdd742e6)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x87)) (.fork (leaf 0x1b62744d88b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x10815d) (leaf 0xf25dd256)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1f23646a899)) (.fork (leaf 0x1da1b435865) (leaf 0x11562326a))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1a233c668cb)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xe214427849) (leaf 0xe5dc4250)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x121892)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1c629451883) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xff5f73ec)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 18 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 15 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x10760740c))) (.fork (.fork (leaf 0xea0d419815) (leaf 0xda19426845)) (.fork (leaf 0x1d22a452889) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x18628c41803) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x124818)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1e61d439863) (leaf 0x139842))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xb8d6a236)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x2023fc78881)) (.fork (leaf 0x1722644a889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xee5d53a8)) (leaf 0x1a23346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1622bc568ab)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1a224446889) (leaf 0x146685508))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xe2dbe37a)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ca38c62865)) (.fork (leaf 0xfe1dc33857) (leaf 0x13d84a))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x120810)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xba1340e80d)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xfcdf225c)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 17 6 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 21 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21a432829) (leaf 0x10d613424))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x2023f44087d)) (.fork (leaf 0x17a2c4568ab) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15a2744888d) (leaf 0x142854))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xdd5b324a)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xfa1d439865) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x11e80c)) (leaf 0x1722d452835))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x79072)) (.fork (leaf 0x1422744d81d) (leaf 0x14c868))) (.fork (.fork (leaf 0x10aa13) (leaf 0x12d82a)) (leaf 0x1a233c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f63746d8cb)) (.fork (leaf 0xe21bc35867) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xb0d5a2b2)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe7dc838e)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1021f43a86d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xa212423809) (leaf 0xd0d9a244)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xde19c17827)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1025fd3f8)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 20 0 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 15 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b635469853)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x106605262))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0xf61cc1d833)) (.fork (leaf 0x1722a453889) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x2023c4778d1)) (.fork (leaf 0x14622c41803) (leaf 0x140850))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xd55a3344)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x108a0f) (leaf 0x11e635270))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xb6d66234)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1422644b889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xed5d33a4)) (leaf 0x1a23346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ae31c4b857)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x11161b268))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1f636c5d89b)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ea3cc72875)) (.fork (leaf 0x14224447889) (leaf 0x145683504))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xe0dba372)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1d239471865)) (.fork (leaf 0xfe1dc39857) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc758723e)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1322240c809)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14e86c))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xfbdf025c)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(prev h 10 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 17 4 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 13 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 6 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 21 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1d21a433849) (leaf 0x10c611266))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0xee1cc33863)) (.fork (leaf 0x1762bc5588b) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f63cc718b3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13e675282))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xdc5b124a)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x125e44274))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xbfd782ee)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x6704e)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xf45e1258)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xfa1b43282d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1ea3cc6a8d3)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1aa2744a893) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xe214427811) (leaf 0xe6dc638a)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1f23a4728a9)) (.fork (leaf 0xf61cc3583b) (leaf 0x133e604be))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xced96242)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x7a0d416825)) (.fork (leaf 0x1c62cc51883) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x130830)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 19 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 15 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e636c698c3)) (.fork (leaf 0xd219c32829) (leaf 0x10960b414))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0xda1ac2684b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1f63d479873)) (.fork (leaf 0x15226444809) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xd8daa248)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1e61ec39833) (leaf 0x12263d272))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xbbd702de)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x2023c460881)) (.fork (leaf 0x1b22e44c889) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xf05d9256)) (leaf 0x1da3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1c23646a899)) (.fork (leaf 0xe21b43582d) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ba354668c5)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ea3545a875)) (.fork (leaf 0x340580a012223846010) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe3dc037e)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x106a0b) (leaf 0x13065927a))) (.fork (.fork (leaf 0x107145) (leaf 0xcad8e240)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x13a2540e815)) (.fork (leaf 0x1822844e891) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xfe5f525e)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 18 3 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(inc h 7 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1be3646b857)) (.fork (leaf 0xde1b43584b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1da3345688d)) (leaf 0x1da2f4568ab))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15a2744680d) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xdedb624c)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x2023846c8d1)) (.fork (leaf 0x1ea1d439835) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xc357f2fc)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x640a813024043084)) (.fork (leaf 0x13a26c4681d) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xf85e925a)) (leaf 0x1de3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1be36c6589b)) (.fork (leaf 0xfe1bc35867) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xb2d5e2ba)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x14785e))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xe9dcc252)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1da3946686d)) (.fork (leaf 0x1021fc3d83f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xd212422809) (leaf 0xd259d338)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xda1ac1682b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xee1a433863) (leaf 0x1035ff3fc)) (leaf 0x10e1d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 86 [85, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 13 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 5 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 16 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 23 6 (by decide))⟩,(bitC h 39 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0xea1cc1a833)) (.fork (leaf 0x15229c52889) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x114a27)) (.fork (leaf 0x2022043c861) (leaf 0x13866927e))) (.fork (.fork (leaf 0xd613425843) (leaf 0xd4da2342)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1de1bc3384f) (leaf 0x1388c0))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xb5d64234)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x110a1f)) (.fork (leaf 0x110197) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xecdd2254)) (leaf 0x1b633c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ee37c6b857)) (.fork (leaf 0xd618c2582b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee35c5b897)) (leaf 0x17a2b45288d))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x19e2bc4780f) (leaf 0x144e82286))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xe05b9370)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1d2394718c5)) (.fork (leaf 0xf21dc39837) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xc658523e)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x18620c21803)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xd619431823) (leaf 0xfb5ef25c)) (leaf 0x1de37c6784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 10 4 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(conC h 7 (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 17 3 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(prev h 13 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 6 3 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 21 4 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ea3646a895)) (.fork (leaf 0xf21a433829) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0xda1ac32863)) (.fork (leaf 0x1762b45588b) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee3cc71873)) (.fork (leaf 0x19623445883) (leaf 0x13de74282))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xdbdb024a)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x125643274))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x11d88a)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x5602c)) (.fork (leaf 0x1b62744d81b) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x12c8a8)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b23544c859)) (.fork (leaf 0xfa1b43582d) (leaf 0x13683c))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1be36c678cb)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3ec3f87c0f71e43986b076)) (.fork (leaf 0x1aa2644a893) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe65c5388)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e23a4728a9)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xcdd94242)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1662ac51883) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xffdf83ee)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 15 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e635c698c3)) (.fork (leaf 0xf21a433865) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xee19c2b847)) (.fork (leaf 0x1d22c454889) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee3d479873)) (.fork (leaf 0x15224444809) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xba13425845) (leaf 0xd7da8248)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1e61dc39853) (leaf 0x12163b272))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xb9d6c236)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x2023f478881)) (.fork (leaf 0x1722844c889) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x12b826)) (leaf 0x1ba3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b235c6a859)) (.fork (leaf 0xe21b435865) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee3cc5b8b3)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1a228448889) (leaf 0x1448d8))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe35bf37c)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1da39452865)) (.fork (leaf 0xee19c2b837) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x102145) (leaf 0xc9d8c240)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1c22844e899) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x12f82e)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 14 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(inc h 7 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1d21a432829) (leaf 0x10de14426))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1da2b4558a5) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x19a2b44888d) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x12681c)) (leaf 0x17e2dc5783f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2023846f8d9)) (.fork (leaf 0xea1cc32835) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xc2d7e23c)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x610a212422843084)) (.fork (leaf 0x17a2744d895) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xf75e725a)) (leaf 0x1be3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xe21bc3582f) (leaf 0x13783e))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xb1d5c2b6)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1aa2744a815) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1298a2)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xa212422809) (leaf 0xd1d9c244)) (leaf 0x17e2f45d89b))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x620bc1682b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1528f4))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x102dfe3fa)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 5 3 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e635469893)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x106e0640a))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1722dc1c837)) (.fork (leaf 0x1622a452889) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x2023c4768d1)) (.fork (leaf 0x14624c41803) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd5da4346)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1021c436869) (leaf 0x11f637270))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xb7d68236)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x2023fc778df)) (.fork (leaf 0x1b22644b889) (leaf 0x149862))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xeddd43a6)) (leaf 0x1da3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1da394568a5)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x14224446889) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xe25bd24e)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ea394718a5)) (.fork (leaf 0xee1cc33837) (leaf 0x12d653278))) (.fork (.fork (leaf 0xca13422843) (leaf 0xc7d8830e)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x19222424809)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xfc5f125c)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 10 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 17 5 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 6 6 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 21 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xe21a432849) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x2023c440871)) (.fork (leaf 0x3543a85d0ac1562884502a) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1f63cc69873)) (.fork (leaf 0x19a2744688b) (leaf 0x13f677282))) (.fork (.fork (leaf 0xda17426845) (leaf 0xdcdb224a)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xf21d439865) (leaf 0x126645488))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xc0d7a2f2)) (leaf 0x17a2d459895))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x6d05a)) (.fork (leaf 0x1422744d895) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xf55e3258)) (leaf 0x1be344678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f637c6e8db)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1f63cc6d8d3)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x2023e47b8b9)) (.fork (leaf 0x16a2744c895) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xe75c738c)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1d239454869)) (.fork (leaf 0x1f61ec3583b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x122814)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x15a29416825)) (.fork (leaf 0x15a2a4528a3) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x101dfc260)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 85 [86, 81, 93, 69, 117, 21] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 33 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 4 6 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 19 6 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 15 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xe21a433849) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1a233c2884f)) (.fork (leaf 0x1762bc568ab) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1922a444809) (leaf 0x13be704de))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xd9dac248)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1e61cc31833) (leaf 0x12363f272))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xbcd722e2)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x85)) (.fork (leaf 0x1762744d893) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xf15db256)) (leaf 0x1ba3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f23646a8c9)) (.fork (leaf 0xda1ac3284d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1ea3946a8c5)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1f23dc798b7)) (.fork (leaf 0x13625c49883) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x128820)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1021e43b839) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xae12423843) (leaf 0xcbd9031e)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xbe15c0f817)) (.fork (leaf 0x14227448821) (leaf 0x150870))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xfedf63ea)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 18 5 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b235c63897)) (.fork (leaf 0xf61bc35863) (leaf 0x1348b8))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x17a2d44e895)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x19a2b44680d) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xdf5b736c)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfa1d432835) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xc4581300)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1422744a81d) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xce19431843) (leaf 0xf95eb25a)) (leaf 0x1de33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1f636c6589b)) (.fork (leaf 0xde1ac3382f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x11a804)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x16e2644b893) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xeadce252)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1da3345686d)) (.fork (leaf 0x1021fc2f83f) (leaf 0x13766727e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x123816)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1ca2b452825) (leaf 0x1538f6))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x103e003fe)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(prev h 13 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 20 7 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 16 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x158a245c40d142e103a23cc9af102622ac445447793560d4450a834c86a30d444d544718d4a26ca237c27909c50c16159828e86030c141808250888b15e44d6444193620fbc1fb808708320962201c309080510fe23f84810cc110f64b286d08877253449a4439853207d4145443392e6251447e8988886326cc49d8a6f126d10be3ee87d704bd10a61de84ac884f173c4d244238796133c251441390a2104a210c3e1105e104e42a825e88070c1c12844018af215d44d280e307fb040c082825887f7283435d43e989460f9e1bc837704a10f8e3e889aa87c326b441581d1105d0f761ab835d04b10f6e7138e3685bf0b7c64f43b785be32721dac2df19350ece16f8c9887630b7c64b428385062ec21d1c283175d0e861418bac871b0a0c5d5438785062ea2157c2af17450dee1578ba086b70abc5cf4359855e2e721a3c2af17350af615e8b80868b0af45bf433d857a2df219bc2bd16f50cd615e8b78865f002c5b8432d858e2c72194c2c716350c9e1638b1886470b1c58b431f82b22bda160c2c115cd0c2e1608ae485870b0c56c42c985862b5a155cac905920aac55d42ff85922ada17ec99f0af50bee4d7888314ce221a17cc94d0aea1aea17bc30308a50bd64d4866b147a19a2179c9ab08fa0bb41a442f180ee094216fcc930002325216dc7ef0fe626fa16cc0f5005203ea162caef15e20afe2bb89ac857b2dd41328b76855f2e5c5cc815b8c0a056c4d442a7970627bc5c2429b97662ed40c34283974a09b45d3428196c22d7c59b89e91671002e0058b4d16b9002e16c829b058e2c7c15c8b11058a2bf41608aed057e0a0c15382af057a0a040058e351c6629f2005c00b15150a061408a98857b0af455142af855e2ac2153c2a715810a0e1418ad0857f0afc56f429b858e0ae40ac82c105862ccc59a8b2116462c745868b0f15fe2be45738ad905b60aac14d8ab915762ad4554815d154d0b6e56480f115850b6616382b902b22d245a58b3716720b4c5978b1d161e2bdc57789db15e10b4e59c8b371642279459142c985922a941308aa685930a6c55442c7962609a458a42b982b20b1457d4159858e0b2415c82ab05362b2c5668ac515722aec55a8aa902b22a9a164c2c315b50b1e1608ae8858b0b1416182bf15b90b161608aea85872b4c0018ad485832b841318ae2857f0a0c15c8ace85070a9c1418abe854f0abc1538aae855f0af41578aa0857b0af415f8e331c6229ea15fc00b15110af61408a9685730a0c1558abc85070a9c1418aac854f0abc1538a9e855f0abc15c8e311c5e29e215cc00b150d0abe1408a9485570a0c14d8aaa85070a9c1418a9c854f0a9c1558e2f1c5a29da155c00b15090a9e1408a9285370a0c54d829b054e38ac7148a72854f002c540429b85022a3a141c283053638b47158a748537002c541428395220a064d08a8c8017267453f4009801228d4005427d801228cc0054279801228c40054275801228bc00542738012288c0054007801228440054005800a273c003426d800a27340034269800a272c0034003800a272400340018002271c00142658002271400142638002270c001426180022704001425f9346267c4dd4259934226744dc4255933e268c4db4251933a26844da424f80162654004424d931e002a125c98d001508ae4c5800a845325bc005422592da002a110c96b00150866487800a842b2434005420f9216002a0ffc8bb001507f645c800a83db22dc00541d78eee001a0eac775000d074e3b9800683a31dbc00341cd8ed2001a0e4c767000d07163b2800683871d0c00141c18c2e001a0dfc615000d06f630980068377183c00341b98c16001a0dbc609000d06d63038006836317ac00141ad8bd2000a0cec5e70005066e2f280028327178c001418f8b36001a0c5c595000d05de2c9800682eb163c00341738b12001a0b8c561000505be2af800282db1574001416b8ab2001a0b4c553000d059e2a7800682cb153400341638a92001a0b0c5290005057e292800282bb148c00141598a42000a0a9c0070a3e00120a5c0070a3a0012098c0070a360012097c0070a2e0012096c0070a2a0012095c0030a260002094c0030a220002092c0030a1e0002091c0030a1a000208fc0030a16000208ec0030a12000208dc0090a0a002a08cc0090a06002a08ac4e10011044e2488008821b123400440d3876e0022064c2ff000902fe17e8004816b0bec00240b385f20012058c2f7000902be1798004815b0bc400240ab85920002054c2c50001029e1618000814b0b0400040a382ea001204ec173000902660b88004810f05bc002408582da0012041c16b000902060b4800480ff059c002407d82ca001203dc163000901de098800080eb04b40004073816a0012038c0b1000901be057800480db02b4002406b81560012034c0a90009019e053800480bf0294002405981460012027c087000101360428000808f0204000403b80fe000201cc07d000100d603b8004806301d4002402f80e20012016c06f000900ae0358004805301a4002402780620002012c02b0001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x12a625489b28947128c4d94667800e1cea331c6671351198633489a88cbf00043a3427584ea244232ec8dd1361196e3e589aa89ef09f427b40df81be26922e5c5cb13491676134859c8cb320c44d64657905a26b232ac0010595161605089a30b09194e41789ac8ab7000c2ad46518faa26aa327c7cf1355193644589ae8c97220c4d743ef910a26ba1dcc3ef136104ce132813284e709cc1dc461b84da186a324c2630111036606c89a481c7038c4d240db81b6269206ec0dd1349038607089a48c8f09840194645911226ba1fbc3f713610fce1f989b087e30fc44d843f587ea26c203cc00300f117b613285ec8c8722044d7434b869626aa320c8df136118fe47089b08c7709f44c4435386a626aa1a4c349135518de49b89b28c6b24ec4d94633926626ca312c8d91361188e49e89b28a0324e44d944a5926a26ca212c4a51365107e1318562867b00242804327883e10944de42c3867a0c9c5b4828116d62d345a88b3d05862c840668b22864f2d34193461983d2185e15882908c2b26bc44b85a505f5184e186830f04a118465f5867517d9123e24789b08c1f0f1c128460d80121402305c85b10c626fa2e7c5cf158d0c9e1938b54897312e46fd4609897237e2162c2c515e516de2db8b028c0f26b43ad88a51055181633189a88bff08f44f882408be31d6c419435f9a160d7c68645ef987a1b9461f45eb88c212041dd84508bd3355442b8d568bcf30f43758c3e8bcb26bc44e852311061e0412a45e38f5214f402589a48bc30c4444145dd8d06079412f800504b1176e63c82b718ed17666258c3d141e30fa2ebcd0b0fbe34322eac85d137d174e4d280db13c203622e8c2ed082116be1e7859588fe12aa2bcc42f0b2a097a295c1550e6226a2255c451143611221a7c9b105a210641f9432f8aea15e4194c9a501c6274c06f431f830a0a5c14642d3853a0a1a163c207040a094215ec4ab13650ae60c28286855f215c4d642a7869e26aa141c2610a550566404880504a9039e07c89df01fd033e685836f1a19002e15385d105060abc1608b95057a0ca418f800b02b20ae41638b7116e60b4c0738b2316422d845af8aef15e2033c2d789a481cf2bdc587832f16422d7c0738afe865f2c745848b1b16622d145a68b58863f0c7c595832f05022d02194c32f05020ca45a28b5b00162dca2e8c29b177d0a9e5ea8bd30ba20a9c5e145d185822e441bd83a3068b0a6c5de42c1868a17441938b5b05820ca45a345d196de0c9c5a68b54864f0b045a18b4105a60b0e1558b2685830aac18f8b2c85570c9c2e885d305820b0c2e782aa8ba70b1457a45d18b6e2c122e7cac300c62b122e6cc85000e321a2e4ccc5000a331a2e3c9af19a60c4466a45c59afa0ebc6bd451f8a3e26c46e688fb1b95147e6e584631b9912e628f8df7097237d228fc51f1365170670b827d1c310cb670f80091c410ca618f8b31065a16dc15c8b0c863f0ca42e082c5063d17062db8b08858b2bbc16289a501222bc22dfccb705de32d212ecc3d04ba30fa2dbcaff01422c022dacb5f16c2177c2ec825e8b67341468c8d1b1a16343467f8a1f19e916c63c0889d0a5e1e8a2cdc25f04d209622ccc2e7061a0b2a2cbc759106516563aa87aa8b271b8436f842e8b2326a433281b702d6097a2c7c9ad0b1a29ac418458d905226b20dbc9a90a9606dc332458b9aaa355c43289ac8b1326cc4998a6b12750bde23e82f6897312e425dc4bb1361129e25389b288ef26ac1ee825900ae11da2bdc05d069106ee40589ae836b26a40da81bb0cc512ee4a584bb136515de2348181089501961fe8259008a0392031c06500c626a22b7c9b108c20f141f745698832106c12c45658182030c128456187b20f5c128445b88b6119c4de455f8fda1fdc12f455d935a1d6c4498807128e155a188c787062226aa2acc9ad105e297c4184557905626b22aac8db1361091e12382588aa7104c1c1855190c2219c12f454f935e2224525888a847708ec4ec823e8a9b0c44227454b8cc226a20a1c9b10836050c1f9454988a2287422545479362106c0a183f48a830b9420c841113e6102a29fc8a9115e26fa032c0650a8e26aa29dc2e5072a0e0a299c00507f914a63458691137d149e35186a10a4b1dfc12a4523935e206c3bf88828a4326bc2d0881d1105147e6fa8df7129e26b228ec6ed0dce26fa28bc47d0a2d146e37889be869b0d344d5451997e2301a124cc3d049230fa28bc2ed06a914563a788308a270f2c288c47d0891143e41989ac8a1b159424644ed935e2274276450b8be617b2284c449144e1132272c47d09c9141e6ef82751bc1141650482868a071dec44444ff8e6e03e227ec95f12c6124227dc9dd01f113e66978d4089eb36141398d8689d7380427544f38eb626c2277c3cb094513b62d2897f0ef6221213cc2791c1513ae13c8e0889d31dec4d544e792f22642255c4ab140e128a142c289140a0a12272c3bb089107460c5825f03a2074c3d044e3935e16944bf888683a3062c0e844e18cde19cc4df44df9b6610746da44dd8faa28f43e944db8f46298c3d042799c0a09e470344d78efe206c3a4874689ab1ab4355825489371aa4353825488f326bc3bd84788933080414244978cc2294c33144918fb21f6c4df41d183a2097a247c75b128e236a210c4211359123640e86a90b42)) (q (ReplayFast.packedGroup 6 0x1ca46d58db90f991fd66b887451ae5105e650875d1945105620b84148fe7160412f47d387fa037238ec71d0e761c846b4872307661f4a3f8c7550f56074c28747ef84be15e43aa844594761ea2093c4450aea036a090cb6116be048409382588fdb17b412a476184be104c3b0884c8fd734f43f4cd4d1ab905ae0b581650cd11f966ae8d688fc311f4229449985621262086c10d13791f564d5842f04be1d8432847d38e5236543e687d19b3e1f3e6d58db88f9b1cdc2db82790d660d1427583a2882b10544de47cb8dc2097a3e2c61d0c4209523e1cc1d18611efe3d28a5b0f4d1ef62b988348f7715540de863e8f67180436f86d88f5b1d6c0b4c7a302d21eaa3cfc1850f3b11842a4479b935a1d6c4ac85568f3314e447c87a28f2f064422447958322120c22444c18e321e2a25dc4c109751e464d685730edd181e4d689590c0d1e3e2fd88ef0c491e36389878b8c3e1c3a110c221137d1bb60d189ed03511b9e21786ed0dcd1e2623481470f1206240d0478988d2051c167874d034114be29782828f0f18ac31482548e9b060412845918e9a1d7c32f41c98cb6193c0e485908efb14c4141477787820efc1284775827605540994773935a15b44ac876e8ee326c44ac875b0cb91dbe4d6875b0e491db63a8865e8ed70f441dd83cb1362252425242bf857e2692307c3c50c1d1da617586548ecf2694150808d01b5072e1ea83d304a1071e0e381cb04b11d961508749827606823a3c03f032a191a3a2c8a513591d0e44989ac8e83230446182548dcf1244373842e8e7f230439ec7630cbd1cee6af8d491a6634e2392c9ad1126155a219c4170992104213ec89b04fa1c94219473984b215a40a6840c8b7f16fc6a546c19a6a352a35ecd351a8d1ac66888d2686170c2c67d46af99ca33ea2e6cce51a01171e2e685c68d5b310c62b46ab9886317234fc38718591a7660c8c2c8d2330646194347868e301a14dc29b17c518c65e38be28bb70a6c5ee45c9978e2f722dfc5bf0d6234da2dfc3b10d5e34a21d8c3590bb6344a1acc30b0b9233f2185c5bf06160d641d88ca88b7f16fc673430b8bba0c2c3568c6e8bbb173c3558c588b9f166c34f8c448b370e1c34e8c2e870f0e1c3488c1a870f0d1c2e78c08868f0cd41c38bf2866b0a6c1a38bde85370cd414d8bc88067003c006826100ba0c040194375875e22ca1b9c3750fc61f9c1b9859a8b8b19ec0ee85dc8a1b098c2bf850c8b83241c3184587930e21b228fc9870b0d13c64c287fa85af13c416b42ab85561b02164c2ab16a20b242e08b66866b0aac19a851f16a512e62e284b88a0f141c35e47378b8a1af239acdb11b7d1cce6d78dbe8e5b36c46de47299b5e36f2393cd971b491c8e6cb8da28e4335b41da471d9aa6358a38bcd511ac51c466a98d608e0735446b046fb9a5e350a37ccd311a811bde6838d1c8de3342468e46eb9a0e347a372cd091a3d1b8e1d08cf085bf318c16f46dd98ca0b7a369cc3b189d1b3661c8c4e8d9330ec62846c798223092005c00b17fd1b160058bfc8d832d4419a42ab8d820aac59446c1964a2cfa196ce0f06590e8e706832c86f7383c70943459c1a384a160c2c117cd0bfe1608be480170b040058be885870bfc5e542c18d820d141d1837b05860b045c946c185fe2f4235fc2ff17990cb6708832c84f3380c13c44b99be612e235ecdf1097118266f786088d6737b430445079b92141a2e2cdc70a0d16de6e285b6876f370c1db43b59af20ed21d9cd77076513d66ba84f50b8a35fa27ac4f51b111ac669286af9a1e176e67c85c98b7e338a1d0ccb107410e36656838c86b732ac1ad45c7994e0d622dfc3b10b8e172465285bf197117262e48cc88b8f171c66b42df98ea0b7a19bcc73066d0c8e63883228b9b31b418543b18d5a0ec42e68c6b0bb631ea2e6c5cd19111ab662a86ab98821a7e615869d982e1a4660285cf97de0e1e5ed834785362f1219acb6505910a6e2e0829b070e0d1c5c38b6306690a6e14d8bb68b832d3c28fcb2516750b1655a82c487b72acc162432d87b60cb42e08e1c865b0cb471243db87b6147c2e08e1a8a3f0cb471145078a0e377428f8dd28a0f141c6f345b78b6e376c28f8dd08b6f141c6f243b7876e376428f8dce876f141c6f143b5876a17146c143b589ea36321d9c3b30b8a36021d9c4f51b150e861d083b30b7e33021d9c5c919a10e862e38cde871b0e341d085bf197d0e862e48cce871b171c66e435b86b60e342df8cbc871b1724666435b8b8e336a1acc35906b616fc65d435b8b92332a1acc5c719b10b7e16f83590bb6320a1acc5cd19210cde1db83370bb6320219bc5cd191d0c8e1da83230bb631fa191c5cd19190c2e1d9830b0bb631f2185c5cd19150bfe17f83a105862e341ad42ff85362eea164c2c9071a0d6419b8b8885930a6c5dc42c5864616dc162830b05920bfc2e7468d80962692345cdd50902375a2eac8c30bea1a742f643e9936613341f4458b9aaa355c2c585d48acf0614169456384c6159c2b14597935a21642cb408984c602340444599899a1742285c0010b31139e132850a8597000416783bf0595135e00084d6891b098c24640098012139a344c9b31292230449a4423884626ca1c2c38b13be0e12335c1a313d6069227dc4fb01f9137626e89aa816f09a405b46658cca26a2334c66b1351) (q (ReplayFast.packedGroup 6 0x26aa4f2c3ab00c203f24f1c80b1359278623489e08a4b1e0429249e1889e23ec31689a8884b26cc2128a2109511b5636b8a510da9277e15880fa830705fc0c18250847f26bc4d6880b0c2901b611c806d047d262e61485ef1862311a474c5b70fa324f43e845b38b6623a22d3c9af0b4e262a44ac895135918be0c2862e848f091412349dd936217e42aa49db935219b430086608d53160c354843c902b20542c1841e93b330f461f85e70dea26fa296c199001a0c2401f852c88af117422b45d9989a17646148c3093a726ac18182f2939f26bc4498807120e148c12a48ff8196191a310c9af100e23fa296c2510aca191a141c5450c4214b414142d9875e0b620f1c2ab1056097a018c29d034500be017803101b1077e0ef81e31379273604d8648939702e405d825093930e744de49c79aba36e46b48dab0766271649e8d9e938706044cb44d5935e148c325878109a9270645d8157108915c62b8825e937711fc203440f88fe103a4dcc5ab0b520952392c0910e4903de07a89e101ed26de0a48624936b259449f49a78ad61d4c12a499b933626c24d1c461077113ee02b84fa857f26b40b985628123024415f499788d2265a4d0c8bb000609624cfc69b129a24fa4cdc65d149e18fa4ccc003072a09624cbc0490341265602b80fc932705542034515935a224c28a4991827e08e24c3c8c1130d26364c689ae931f0a8411c498d8b4a262e44e864a931304fc1dc49878efe1db24c2c187089d0dae1b589bc916726c412a8741116516b62d285ad1302038a4c1c2b70db126062d28971820a269226bc75f09ad25be0a681810265017e07c805f01e925b64d585d71a2925ae3d5816903a6097a4b0c74501c2228c4d6495d8206025c07d495b81b601ac06e41dd97d62fb40ee81e504b1255e0d08083034525564d7877b113a0fba4a9c239010a08f2205c15b0815246e0838109137904de09b88e1829a04ca44cc0c904b122460c181a090cb09b412f47f580ea101a3e6c7410ed91a2e4d6894d1131176e4d688910cad0f6e3458dad0e6a246c3e6434787b62f5c4d288651672176c4d4851911b20d1a38ec68b0fea238468d8d2d1a2a1c723fbc68b0fed1c8634587cc89731a2c25c46bf8fea1c821dbc68b076d13d63fa84f48b9f0f6c35f45c7882e171a1adc41706b50b161ed82c50b9e31721c6c41707191b8e20b86e285ff0f6c17f42c387b60b0a14dc2c507b60a6a160c3db05810d661ed8417058a0d62185c2c507b6105c185469f87b60b1434f459b87b60b142cd43b1858a0f6c20b83b11a4d254616283db0bb517761ed82c50bb9253e16283db0b9e315a4a5c3db058a0d1a19ac3db058a0cd2140c3db058a0a021c3c3db058a0e1c61946c780161b1a2dfc3db082e0b142df47378d161cda283c68b0a0d16de34585b68e4f2384393472391c21c8a1d9c7f507650ed63fa8d6f076925164708d92927b23846ca475d8eba26b249dc9a5020a010c071493982ae04ca016c1a1005a069a49bc9ad04aa20343a78556926b065c0cc825092670a740c281a09263195c52d8652901b2034407825486e7342c1b98d0c925f120c0ca8448912b225c44a492b987a096c61f4397871e0e5c4de491d93661a944b286328d8b1d043628254923736ec6d38da8923336cc45d8db492230ac405e828a921f11a40c2890d889628a4226490b853a061414749098122155a483c78111ff224c32540e1934a03744ec80e091f711a40be844e91db051c024846d035523a667b89ab1a32346c471c35f19fe338467446c59362251c3a9855480170f6c362800b17ae073a005c2ff001523866c783d11b210f6e5c1814917090b161628865134a14f41ed4417882e26b246fc0bd0306229246ec18511b711f422a48d98c222f0a468c2ed119f11f420348cb807a11840a381a0917f26a4300867b0cc122f64d6857310ce1632029c053006e191a45dc8ef11da097a45cc9ab07c606dc217478f8f1e26c245bcb6102162d7a459c7510aa922c60b6815d04a90316062864a8fe31fc44d6481d91262072452c05d113700f43234899935a1d7444ac5750aad2246520850e911b1ea43d5853d08c60682445c19105660a12231c8fb08c626c2444c53d0c8e060a174c2e90ca9125e24b89a8837306e430248878ad2122a442c29d030a0a22441c18509931184225446f899211ba440c9a90cda1804334487f813a096243dc9a90cda180417a47ef885e1fba38ecd2b1a7e353438e486d88c226c23abc42f04be1d5c3d54445888a1eaa434c36504b1115e22b89bc8e9719b412f465f8e96197a164c14f0836122a155cc3d0dde30fa140c2ab05020b22432c3db00960b1242ecce919fd1a1e5f5868717d9215e6d988ef1b69073e5f581cf17d9214e6aa839b1aad213e02186ec908b102c50a840e908736746d4484197d61a0c5f6483f986220f660a8c1c907326a43008661037e1b6a41bc9a90c021b640df86609067051c11c4831896e12b2417c2b3051120b60b986da905730f43798c3e905300940d045519aaa15446ab417382ea05cc329418f831e05dc3294827828e0fd2411c6d703721b4240fc50f0316155a244c4891351105615482b5082920763ae816890330aa4144481183e207cc128480588c226c43ad88fb02d1193e4d5864f14c20f8a3fdcbeb0cf62fb23fbcda709be) (ReplayFast.packedGroup 6 0x2aee5198d2a957321f46064ab790fa302a55aca331a592ace25d84b709492ac6451879a8f97051c25b83f880a3014432343f38dbe1f2a1d8c13d026504560a384b7077104361f9810d077204541f9435990fa28cc54483590d622a741d84aaf849230a2556ca5b04d222ea555c9b3057a07e41f34007800e26f2554cc49182a1a72553c947135917d62fa8906954b094c4de46ab8d560c8a50ac9b312922852551c46d03410ea606480a304b10cf61d4833c95430264120409d813a021c0d4414d8eb6269a09ac14d026a04ca54fc9b3100e287a54eccf513d233da54dcdfd09b237fa54ccc370bb1096e12d825704b127c60fa86d290fb30040fb8c0287ef0fdc4f883f290e721f4439850e952f27146d547858f061e1412a474d83121d32356c6ad0b8d2a562d1878505052a4e54481dd022227ca548c2b1030a0a7405e8290951f0f0c25b8826866b2a245a688b706692a36231844c95171dec188879513552a0e5418a89964203345914a4f983e30c45274a878d02340a413c9b108c2209a542c3c30da52a0e5a682809503183c2294a7f87861e7a4d3c9ad1126143a2edc0910cad15664d685db134e15624c9c1cb05da264a53ec29703ea0ae2448c9b105a20d3c4f883f690cb00f44484861872a21844324a7b809601243d4452f8a8a168c2974a798646311c62d4a7789420a1a346c7a9111a1a32516c9a501c2038c44f89088cfb19f43334337812e0962191c2a306450b7e15186c9186e0b7c62586e318be1bdc19b84f90d021c0c68187231a321ca46968a2d0e41171e15185c694eb0a8c19b46dd85461b72539c2a305bd0d66151835886170a8c18543b185460ec23e9c9a512ae1f4a432c86504b129ae307845f08a9020617685990102101a534c1f5053225ba4efc09f13bd175630185d494cf202c4d645278f02149a4dac813136926ee1dd804d88c2113a01cc039009a0e023e8c15b0c0626ec4d44069871601a41c04635899a136431a46f994de19122d9cce91a0a16cc3728d2d0df234f43818d4d0e46357439483b30fa21c822d9cd050b6510ee4d9880708752996024893294c707ec1bc809b011129864d8814508360fd252fc5e91a8920f662585d90bde20f24c1c06101cd25ee1448505130520964298551000615a23dfc9b30d4a25ec4b185008af310bc2bc85370f7d20860c58825104225aa52dc42b085a096252cc89f0c96201c4d646639352150c3314a5588d2061422548379072291c41b4a538e621a8412a86030db51a3e5f5868f17d91f9e68587e71a19293e1248c46949b36646ce4851885a2142524c4b509ed29164d788930ef6153a520cd0b1a1a033c43447e18fc227ec2894a3f8cd219840318481069128ee15b86a8934326bc4498502933b150c3388664884310844d648cf800a097a428c42b13411fb6467847d0ae3020420844218ae2108230ec9ad10a22672092c11f024a18742f986030fd9139e46184e68a0726bc4558502854f26ac1a989d7054d157e685855f1a1917de2fb86df0cda186a51bc9ab090a01841a44a35856e1cc421c49c9934a0a644a2c9a502062512393c39f13910a8e63482a318cd0b0639382c114062f82160c2c117f1280e5f58bed17b2280c5eb4a339a4634840dd89ac8fdb1d043f6419d82e2067412a4a3183d60f3c49c4a2f80960a840d448178e861eaa3f0c3cb0fc119760c488168c8326c432e8a5d0c81107e2b5841e80d701ac0378059016d28b669e8db91a9a36ac6ae83b313891416282828894570a5c4088286944f13d4512cd591ab617a46a286bc941f0a642b28286933f26b440389ae933b1d642ed4931900e24c24c3cc3d04ae30fa4b7c28713ce0a3249ec9b11263251c35f46d3936612dc21246c98da61b2461e8c3f186a283c6144907936225242aa424b853207d414842218496088235fc9b3094a295c311441792fe0a1a1dac6bf082d0d6e1da841686470c8c1ad42ff85fe2fe2393c2c117f5105e49e8726874324f46d0438d871a105c1d08cf2920b0e346774681871a33b2244c9ad0aa21a0433e858a890f121c4d5890509110ba600a82e889ab296426a47cd82521f32362c6c513611fd6403899e80ef01dc22187f491db04d44b748a5854223b240bc0bb11491dd648389ae8e7f205c39f417982f21dd23a3c3090e8d1a5e40d89868c6324c44d642fd81220bf216ac75d133a0b52246c5cf0c6103ee2b585830919025604a80fa8adb1a5c2b64a2392fe263250fc94d0a0128664b28500942f0f341e78250942b1a6c2524a118f0e1c3a506c3cf07a20f341dd83cb04a226c44d98261128e126c31b499f92fe267a505c5350f5128264a389b2940f1d0431b44c18b4a1cc435284c093ff26bc18888930c8927f620189f988be112a1d9cd6907651a56301869513f10ba60e582e8839326a439881c893f317d42f646638ce2198a40ac05d01f915b62b6881493ef031c06582508f331d6c3cc49d581f6275407e47238d7e1c8a4f9c335129614640e78bd681ff03ec4eb80fe80b30164033823c928b269404783288bc3356427ac9451ace13d2294c8930bc101c65f5852917d901be0378073047901ae035807104791d2e338874a8d431a8c350825482232d840888b5e8fcb1f941d949ef9a160db468649ed9a1a342c1b489eb8bae26aa4f4cd0b143e34321b6c7df06da)))) (q (q (ReplayFast.packedGroup 6 0x5ec5884b2f85021722596cd03165734645584b05913214645894add960a2b746238519000a2be2580cd031a321bec3818b00905b130c4164b0199fe2ac45768d4d16010f6e27a83da962b0e6c1c88b1496432c844d74b299296142a593c6c1144d2c9606482e10705181e07180dd0122181a591c5a913721e1c2ea4b219156291258fc09b01f92c4e60a8c1d0d222c12552c9a5116e2f0c59c89f3182a1a741618be1150617245488c1f0d222c1444c82a119d233ac670894515e1290e6a78d5c83c32fac0f08bec8cb317345768abb0bae33dc35745c7982a166c3568aaf0b8d167e44989a71486196220fc59f083d1f3e61e8c3f04ba2a921dec9b1077a1f3a578cbc30d5a171c4158aef95de2faa55ccdb310a236d255ac147096e01b43e5499397d62b0c5f646dd8026003c4c9412582561a9c092452d8022003c296438d8dba0e32539ca7307191b8e36e86e286f729cc371427984f20dea1a2c27906891bee55a86fa956f2ad469f4ab1956a34f217fc2ff15710b061608ab894eb318453a4a9197ee2ada51fc2f5147d2a3e58989ac944b07ac57847ff944a26b239ec7ff0e79131e26389b28933033424c4a6384022a42297c7810a5d13ce234846308c213cc26d493187a211423e6c9311365048e09187cc86270c4418946478176191a527cab11359262654789b0929702e453148ed879e23b232ac98913590ea603983a8833b293c4c5416182c2067207cc91b01f226f227dc10509f50b76046823881270b7432a408b8126022a2e3c94b0b8d10d621a8db28e1f1cc4349870e963b311c35547e59a9e1f92191c14904710b16162832293d316842d18254851b0a5c0fa828c82ef05dc3184833896e20ca4e8c5190d211fae34e8ad50a311cd639a89e88b172ad43f583b2800f28cc003858a834b069c4e881a49577345c55d4b1b8bde311a1b8c37104b12c660398382962f2d8408b8b5e95530eac554488f935e223c454864c962b077c12c4b138ae6219c31847938f26207a588c2b305212c3e2a1855a961b09b45204b0b8dda06a40a485549613028436d4af7874236aa14ac29505211fde59b8bc315ee146400287f693d336e439045cb82c209520b3c1670b950b4e2b282d292db2aec4f4896c960f33fc576446b9362051c23584bf07712c164c58249188d2c0e6aa8d5707220e644de4aa380922a8a4f8c9f113652c066ae8d39076635241ad85e107b52bfe62f8a7495fb07d44b74397872e0e0a52dcdb314b636d2430c39b10c11f2e1de85690f952bee5fa8ab695f321040f14af7966e26945e1851913e61fec2da430190222a6a174c30105d12bd625884ac95530de45544af3812e0e6c1c14af1827624e2577c5c517d90ba61f382e904a12bb668a8aba95d7012401845638afe158a574c9af112626e417d4ae783f207ec1284ae5809601243d14311862226ba571cd551aae2b2c1cc839103bd2aa604d8380886b10d46da45b38d5616ca1b9cd4506e6187468c8703156a1c8c69e87291a9a2aa2570c519183d2b7e28c869c95bb262c623851912560772304cd551aae214c43044eb8c1213aa430c86710c12b6e6a48ad99a2a2aec69c43659a160d946864ad7957a00140f14ad597d62fb40ee826915852b4e6a28c35107a317c53a86811862311c3788d0318b634641918ab519d21bec67f871c9317307c4c54aa9938e1c824c5cc29131630c4554489998b60c8a324c519183e30c2045c08b0c910e2e1c5806911312b4625f89bc8bbb17742e347cf936211b408a44378e5227143e78720886b10d421b8258955b14d43d24a4993521cc443d4a258eb6251c40f49d59b662ab46da499d933a26a24c4cd3b1a9234cc5124747812e2752156c05b01761d1a07cc2ad01f1142e28582508c8f00fc019439f807e191a152c2a5073e292230cc0bd053218621acc9b1096e2622185c30b06b21ac4563c35f19c1045608a89b0898f131c416c4b109510e3e370882c839b1abc35841c5839a0714287410f837e26c205bc097021e0e3c05b45ed8d4e180c2f643f787ee26c2351c75b0b19107e351841e8933169424c442797ae2b1c4d4416782ce109a567c1f70d4a0a5c1434583858e128a20fc583083d2b1e4a78ac68e7b1d4c39e4ab18aea2ac2566c8a30eb61e8a565c85304b22b266aa83951aad2b1e28c88d913e5071e13481c69333207c217461d9aaa355c42989990aa1108630e8420958b1d4c2ab4ac38cf61a0c12f4ac1827628c255fc7530e7d2af661e825b187d2a6e09d8132952722fc4ed81a6837f051c43e41b9837e06e2544c3e1031e097a028c8a3126d00de01b8050949b0c2c3584a339aaa0e446ab4819935e1ff445586448d670a5440c450b87ce142a259c6b309d512be25784b3137921f625d894707711fde43e8a928b6728cc54d85b287b72a6c1d083db0fee29324f9c87d151227ca16fca3315360b7a38eca3315361c721a3ca8910fa0d1a4a8ca9b0fed1c8654d87208d6328cc35842c5951221f416246fb94661bea27cca3309f10a6e544829a86172a2443e830a8d3f2a2443e869e8b372a2443e859a929f2a244a845dd951221f42ee494b951221f44a746c7951221f44a5428195120a0228cc87d0a310e1e43e8a89070d16fe43e86c6801721f40058c11184d0a8e519887d15120a8c2df4279953609e2275ca9b09d5) (q (ReplayFast.packedGroup 6 0x369c6148a91183a20f46188aff15ba1a0444c8d03065a33a46aa8d5710a633fc4338ab90e3919e6300861a8cd71bdc2f78c29186a312c57f8d331b4e3514340832d1aaa214c5648a8f03ba146460f8ab915a50cb66818d191562353427c8da70e061c8c5808ce9113206746ae851907662fac5f68841138a07946d589d50e6909e613c832c81fb025c07e465f89a20f9c256464f8e42353c4e34499935e225c24c88188c0f001c4d883c308c204521cdc7310d260e6a2ecc311089516ce5658ae3109d058e4d587dd0c9e058c3d445b18bde1aaa2c5c74d089505de2c0885502ee1b5a297c81f12d6143a0dcc1b90db1001e00389ae8a170e5458a4443817a2cc2003c47f000d10fe4828d0287ff34642c543a3961a157a003c00714c604aa110c9ab0ef6224c45582210737180436f867886e70f642b083e713990c862b0850a851b0c8418e85d2844307140ebc8550f7907164d5842f0faa150c32741b5948e1b6a095c481135211f44d58893000e2d146e08cf50bae2f0c1618bd717c229145a682810b922a4461482c1184630d441e800b0d9222dc1b98347131629d41c686f71642133445788a9075e359423d847314521d6c69984f9038a25642cf879b0f220ffc0eb88930f361ad435b86b90eb6256439287910ee6167c5e182c317ae2f845a682810b922a4445b83471316133445788a9075e26a43bd8b450e620a8406685ab12760a3459187410fea04ac09181bd0b220bbc3d787c115e629ec3e5860711661dc40da810b11e223dc110867d04bd0a36449877b1b4e1d6c4ac80cd0f221e6c2cf85d717860b0c5f082810b922a4461482c1184630d441e800b0d9229d41c686f71a6613e46a281f50b61075e17d897f03ea224c23e89ab0ef633d423d84731452369c6a280bd0b61071623e8cf51356175c5e182c317ae2f8444980070ef62d145228b4d050217245488c290582308c61a883d00161b2445b8373068e262c53a838d0dee34cc27c8dc1164213344a58d45115e22a41d78d6514520a843ad8c150d3a0a3423e89ab1126001c3bd8b45148a0dcc24089a9164222a423d847314520a843ad80cd0b5616a452581c5145207d45a141c58e4a05343b7881f12760bf42be851f0b0e16141d187410d4a24fc0de895f03ea207c1508ab5073600140e281d70cbe19045298149087d0e6e435839b072a218412c87dd028229ec22143a3819a1d6c39288930ef62d144d48731054207d43828709084a20b441c84b5085e246c1d1428d85f625fc4bb8deb03ea2d0c369814d103e36641ff828d1b4e14ba2d8cdeb17860b0c5f082810b922a4461482c1184630d441e8a75167222dc2eb82a10eb6109441686d3096a366448d8607065e2b9453d88f70fae14bc4c9869e851b11a4146452f99c21a04681871d19fe33a435582ab13b223c44b544439542067a21fc25b04810e8e53d80e286e711f44d58893000e1dec5a28a45129626a43988a2905421d6c30a897f03ea2d0c3b7881f0b8613cc14687a9085e1edc300870b087d0a3635d84430c0906f6231846908c218fc2aa81bd12d5001e0038a4f1349045e6148c1517ae2f0c59b8a830b92269408b89a88387118c23485b0800f0a344d28b49131a25fc0038749145207bc26682bd06ee11f44d583a303122c42003c9a5051a2d245e182c317ae2f8459b8a830b922a444d48b4d0fee2c4c60a8c290d3a07d46d388930a9e0ebc2d2847d1356140c266875b131a25fc51482bd1686143c40f83ff0da6366421284b513521cc45e182c305822f5c5f08a830b922a446118c15183a30dc2ec800b0d9229d41c68d3306f235145a6847b1bd6359424081850e1619ac2978007038636643ad847d1356140c51484cd057a2d0c40f850f0bae33d45e182c305822f5c5f08a830b922a446118c15183a30dc2ec800b0d9229d41c686f71a6613e41bc8deb075e35946e089a9090216443b6899305de1ebc3e08af3036a097c2da80030a6a0b1452d87a9120a340c1b986bb11da100a003c8930b4a11f44d58503131a25fc5148b430ede15ac3ad86d31b32109425a881f105a1cc46998d4508f611cc6f5897712fa153c6b28dc10f0e095414b82650c060e8c21f818916961edc2a18ce1111a1eac48c8681043e23c461e80070b6519ae4d4873113562f0c16182c117ae2f8454185c91522308c60a8c1d186e176400586c914ea0e3414b870b11721edc335846308d21eaa335cdc10896181467085e3111a1a043358957043e2b8c61e85b28e93060456043ff9b6636d41ff8af310a1181620183210e9106d64d48601036a18140e0864096970c2435d4b498ef611f44d541178fee1a7408b4b4799ee26ac675865919fe33841af8aec851b061453e89e705192d160c28a7d13ce0a325a1c4bb128e10925a0c2c7053a0a4259fca6318512c7e05c8b1e967b03344a246bb88d228a4225857703122cca1f9c69307e61aea59dc15b04852c4614b8616874718544bf83e8868b0d141d1461793ee185a582c1f5052e27dc58842df97860b0c1608c151842307461b85d915fe1a04681800b0d921b8c37b84f90e3a0b7c67f8853159233a40ee8b04966b15ac2ab49b592fe251c4da4b33899a2aac1f446798db6291c3d946778cee19e44df4af18d3a1ab44958af0822f1ab4155892b15e22d845af85b5022e001455e4b31853a) (ReplayFast.packedGroup 6 0x1a6c50f463b92ea250c31d4087810e08da0ebc7fd03ad1c763ae80a5059e15b6449871c86db16a42b6404d82fa01320cac52512d502a639e80a9078606543b886d2832b02a425b83c30e7a120c1b68a13059e109422a819515cd0db63b680a90e7a228c1d584b70786018421281fb06da26ba3b6c6d7134906360ca818c8e3b0d241aa877b0fbe11121b6c75d0906114c38e8463014a1f2a054c73d090626c43ea81bb06f226bc054831106060c3c3b8856111f21db2054c3cb0faa0de4054871c86d30f2c416417983f205e207cc06106da0da407c4081899a02023f3c10904e51f8e6e085b6881f053c20747d587961cf426682bc8f970d241aa877b0fbe1eaa3dec08f01c501ae047806a8997132c4de479b899a234219ec4cb06791dc60fc81fb0c251db640e88930eba109436984bb1362207c29785f90c4a22ec2cc42a588ca0a9239ec3cb135e201c4bf89af0dae26942d289af090614a43cb46d7817a1b5a36ec4cd0db902c605680b106a91cd605680b106951bae35287411369091612286ea8e430ff4194471d890624bc224818d831a0942375c14504751b5e0c882b304951aee40389ae812b040c04a46b999ea26ac37b86eb1a1634343f38d030fc61a040f186b7988e29d212dc6ef119e096a35ac681165904ae23f812a866b269459c83348d63346437d46a99a661af233cc6ad0bde171a335c5c70d3e17bc356464f8eb60452110c461052e08822e5c46308d216ce3ad87a2890f0f0c3ce435f919a1e8a1a3c9ab19ea175c0e64221828e069a0dfc82b033b24ac577403b80760e020bbca4104d2157a0b1c461028e24ca095ca2902c604ac4d784cd100e06ec15e4163825626cc40389ae828726ac67b835f160d04ae0958607136504ae4d781430256181c0b1412b97860b0c5eb8be102562a0c2e48a91028626a4303847d145226bc4d58dc119ea37a46148bc305860b046118c35107a002c3648c5315fe0e344d288971aca1dec40c8177128e25944d788970cd6206439e86370b46126a0bbcb4d019a26c43fb8883033a22644828d030dca33d44d581850bd2175c68c86fb02ee33841838309145505de6cd89b119d233fc5768ab70e221c8c4a889c5076635746a78d331a7104ae4d781430256181c4d9816392fe1a944b2891d0a020f444a389b108c206fa087c947021d04ae0bb86070256058c0a141778c0e26ca0b1c9651452061405e8acf0a02251c4d88461037d04ae09589b1090e26bc0a1860708fa28a40c28461136626ac0df8965115602f44418acf062218dc4d08885056e06145678965136226a41ed81770002071430088370d5206b42e5412b890e26bc0a189a9025626cc6f48965128e11f45148185135602f44428acf056e18dc6d388c311820884234889313421d6c3bd84f302c605744588741106a1aa43008412844326bc4d580bd030a2b3c4a38dc108960c4433589a110ea2d346298bc305862f5c5f089af13560c4454185c9152230a41608c23186a20f457f88b7068e067444c890500161b241c68cf51a061b9459c89a9017a221415b8567030a0a746b285e90eb6175c1108d19182a2a9437d85b315e207cc3928cff1b32181449d8aed19c2058c55b86af13aa1c4435887231a761ca4327466b935e225c07d88190cab168c3a045d9918623044dc45b3919a051c572893287b70a740c288cb14550cb64088a0e82871ad40c28143121e0c2418382de828734cc23e89ab0bae370435a8c5319ea181c6f48d4517860b0c5eb8be1135230a4160800b19c2050c54185c91522308c61a86c9107a0dec57f86f70d0213e46818d65169a1fdc0ce889919d233fc1968d3318a62f0c1618bd717c22a0c2e48a9118520b046118c35107a2bfc3408d031a322ac46a689a9169a1fdc0ce889919d233fc576873b00161b241bd86f709f21c5c1d9835b134a37a452781170d5e1ac432a83da865b26c46cd84df1b4e1c7216fc297102225ba0a1cce11a6611f44d585d71b821ad46298cf50c0e37a44d98d4517860b0c5eb8be1135230a4160800b0286118c23089b11b32251c3ad89af1aca224c3bd852f1506215c15587fb0b921b3457d8da705be0dec611866a82871ad4670847d135637046298cf51452181c5e182c317ae2f846b28a830b922a440a189b30bae33845e182c30582002c5eb8be1150617245488c230d920dec37b8c29186a35946998de91a8a26a44a3832d136606142ec89af11261ffc2ae875b053a16cc4b98979028e24cc0d38ae514f6235c46a87d70dce19e22d9c75b1366251c4d788930d7e188446188c1119a22c43d1432d9b3219ac60a832c8287050c14e847d1356175c0c28cf508f628a46f48d451a662f0c16182c10016308c364837b0dee13e46148c35107a2bfc3408d031a322ac46a687171b361c8c4d88951138a0ecc23585b31ab919e62178ac30cf11ad630389b308fa26ac5148de9135e25fc35a89b3135e25fc3e688c311822ba235ac9b108c2050c26f8d9b135618546b28b4d1a66269445b89ab0bae118459c8dc119ea35145eb86b519c2051c53246b597860b0c5f08a830b922a4461482c1184630d441e800b0d921b1c0ce8a75071a1bdc27c8da70d02340c68c871d156233fc6a68ce90e2e1c8c4a889c5076635744298ac90c3a0774155869f0d55045e5a681168cfb1d0435f432d89f2))) (q (ReplayFast.packedGroup 6 0xa7e14f84f685130adc398828891b7118c2408450876308141d845418e822852252c4690949134e2318548894b0c0c46d440f824a0952164c4a508c206142694055877611fc164805481cf01b435540558a82103c1fe805501cd12964da89ad13621c1438684a5138e26ba252c9b3128e129446188c1137226ba4e3c5a50dae26924dac9c7134a1b5c4da49c78b4a26ba4dac9ad1366201c4d7460d875a18324d0c7a514ba1ea24cdc46109a509164d988070489263e4d583ab05da28da443c8930b651df61dd8886851f0a64408828e8c4f189c3be498b93660f0c4f8498582561142327c75d0c9d259e1e784488f4f1e9c3d544cb898a132a1aec9b114c2284c1ae40f580c60ac407a42ff85fe2fac16082c3178628045f645b189b2259a0eac5b103a9181650d860482f705ec58246c783d22c42346c4450d190e1e3638386819f033c4d54519966626ca247c461091d093e1278518900726bc4bf86208fa31f444d542f385e626aa1aec35d13610da61b489b28de7169459e414d829a26b2101c3d5040624e20dac1b50db118ee47e863a84b71bcc12d465d861e197220fc803083d0abe1578d549303007400c81dc8b3f008c00f81dc869301243b242f18096036a0a8c59f135900b61fa802d034d02ae172815107f9009e055802705e100ae1a9802b069125d622489fb08a525ae22f845292ab12941e8851082cf269438c816686cb0d944d9487f926a1122353c6a702fa0c4424184488d4f1dec4d5440d882227d420642af855e355a016c02d10fd10f635382b705660ac421e860313511e9e51c87a685970bac165495188d22baa48ec9b312fe1f5640987d514e22472497c9490c6d142e4a3876c89a326bc4bf850a8703005c00883e709a20e02488c463089523ee0c3844a8ae3184c28944078ae2101a46bc47308f6246a1b7c36f04b1232e17687ec888326c412c82d1088101164d28045020a037238ec9ad112626c44a388f9029a1ffc38e48b992560772450c7411361103e12c8569081d22366ad84f484e70e9c13948859396094402d80e690eb00d41a8486992960d9a427c31107dd20b61d389bc8a1726bc403861487330e6428543678c260d9a07ec10301f90136241804c903b118c2274809927609623fbc47f11f515be4d881470add15e63bd85788fbf307461b883c8ee70bb403443879506173c5f08afb183e0e1c58d81d4891f118c247476d936625fc40384a4866f0cdc4d747478fba282a2d8c59b0b611c6e08187468df302341b546e9969a22dc4a746ab93620eec2b488268b8f26bc4bf8ae88a331ba437344d3877611fc228443399c20d1a1a8c9ab069628741a843f1935a20243b943658d4a18ca1a6c2a111950b164d786f912a90aee14c81e9122109a659c89a5169a22dc2e341d59506173c5f08afb0b9214645898c150b360b1455786aa821311a446e4107926a186207bc15b05de101a054c0f706221f7c054862113660f2c07b830f0fbe0c44054862109060d9207cc8f90b6502a64d785a90b5602a44d787df07960eec4d989b1100e1a9412240a981ee26bc38d88070e6a0ebc03085a5134a16ac2d480cd0606224c18783110fbe02a424181d50d4a0fc41768245086603e42d289a5019a2c7c04d89810206041c08480f50ad20aec1a640f98c26099409f8155137223443a784d909a61114280887d08ba1ee407c41d5875e01842d585a9112626c42f989470eb623e43a087ad1372266c4ee84450d2e075412f87b905de09a41a58357029e10b420640f981f20d2a38dc0f701520c3c4d785a5134a0fc44d9467d86ae0b8c1a543f189061b74594436f8ad20b8c208435d828a106c1f840f781ee0eec3ca42f387560bca122c9b3128e0d72035c24500d50dae0a3898e86c31f3c1b0825286bb1d04252435786de21a21a6c45707ed0cde3fe8b2084af051412b8236815f0d34057834881ef1f7c38d89b301ee01844d788970b4a201c17d876d05e503de4d8871b06d603dc1e8867c81ef0eac24180610fbe2694176835506ae0d744d986a5128e26bc403850109b20acc3f6833701ed1f461ab87d08e370f2c38d479789f21c0a38dc4830f2d15b64958a7886d726c43ad848300c20eac176856d135d0d9e32e825084a730f461f825d157a094c1b3836a8c771c6c31d47df935e25fc4d983cb0fbd1fd62b983f28fbf26bc4bf84830fbe0c3c1b247df89061e5a3e8c2e106a50d964d986dd1665033e5768b4706ca033c55e86ac8f330ce419d85d28e6b26bc18888930a9d1c763ad89470b6625ac298874113b902c645187988153120c3ae80a9136602c41888303135e25fc4038893131a18842a78445134a03342d585a9075e1ee40308735031a26c417683bb05920d2c1fe836f066e2792058c0a901620f4433e83bb136119f64d789b312fe1f32123c9b30d3625fc21d406b848e01ac12c40b1935e120c05889850eba0bb403083ab06aa0c942b644e7914614e426d418d9366251c33e40b18fa2120c1d58061016202a43ef875d05da0bcc4d78615134a063403083ab05e626bc17689b30d4a251c27387cd11822ba20c6c9b105921c741fe8b1f031a15b41568a6a8fa302a44d98807135d139e27388c30c6a1f422f9c9b111f217cc461848e8fbf02a44d9897f135d1f564d986a5143118ee450863a8edb0ebc271473d9366) (q (ReplayFast.packedGroup 6 0x162e234858a80a301444d649fb95ce26da140c28115f62a445018b2e93e725b45f08a91052a2f0c597483d8d462b845e18611107909fe2df827e8a47148c4d7429b92da0a6a4f3cd1b1561277668d8ab68df7346c37d49059a322ada372c9050dc927364828d048d031a0437249c18d0234124dfcc4914e92266624889885ff0bfc610485585fe308a005c2ff00150b061608c2090330b0461147a18582002a348c9f30d211a764f9869c8d4727cc60f448d950612322e7ca830b9d0a06140848c8cab25fc42a458f903226ba1c3c9cd135907561c381d4898325fc260452b8d4626b21e3c58f135106060c0865482ab05542954139878e065c09c460d8f4226ba0dac1b5135d142e28589b283d707ac4fd43c9856a18321d8c3c9076126de54289b28c4f047c313459d8b021672065c0cb0612066401b43ef87de26ba4cfc00f13b909fe364827e867b0a7419e427f84fe29ca4b6c2810b9d0b8e61485ef0f29076e1dd82e283b32b8c0ec81db160524e640389ae8cf3120423f854a898b131457a459b8b3619e23a2c74501bd0d661e4835889e728bc27981a4914f16944d74879912626ba016c02d10ef02d41dc471f8e3e199a322c3110c891a8e4ac86a290ab0f441e587cc8b07160c4d9484f8e0a135232dc0bd111505960b2865a8dc326ac3bd81c48b3b15cc37088550b391a0e5f58bed13022754341883d839e26a20a1c14312da2bb23edc7bb0a5d1f4626c84cd0c6d1e6e4d5836306a512b61e584ac8d5f2bb455d8a9d0d5d1d1e0cc85128cc7228c3a3465587b22a6a329c15b0b430f2c3cd458f933a294433145578b42195229ec9b310021cf2290c3030fc1080e230820289df33dc4d586e50dee2b1c3404499935a126430340899022022224cc75d0aad109e4d6858f0ca61d74087433d830a141214ac9a917ae184441b427f8fbe2bfa13dc83d186a1864614427185520a52133c47308f626f2101c3c30c9d06d644e852082d7109c34e403989de080c380870702d602f417681b5075e09fc166827b04ce09c401c897f135d00e64d98425099a12ec4d7803910ee12d443c847d0a92118c4d289ad112e133417689b1067a12ac3b7875b09ee04dc56680b1029a293c048852f0a7a234424c813b02b606a412083990dde2c241c143d3802e00444d983d307d11dc618187d0840709fc13d80cd09de1dc44d984cd135a26bc25189e304051dc63b88311017a26944cf85a68ee311f4277827f089114ae0ad852b0a951bc601582588beb0e2c20843d58bea26c2171c2e3083210320bcc3d502f11b9637286f1153a340a291c89d0b4a25fc291852114210e061d5809f05ce0e022e4ca830b911b9e3b887e08a370f9c1c5424f8fb61f64127851b0dcd0aae44e877b055620ac427444f88d2113a080c103012e0402427c42f155a1d5a3d2c7a50bc514d63a387dd0a6a1e92106c20d0422068241bcbe115f520660ac8a448f171cc43c5480b812215723eac48108fe26a430f86648c5b18b44dd47a7831226ea36ec9ad0ffa143a242c4850db91e8644b88188f2b30d4625465180560e2a2fbc8e711d626fa293cb1715ad147630085f68a2326ac67a85d7160d0c7e4d981f513ce0c7a277c0cb018e285a276cbeb17da19fc34289be89c70f4422541b5836a032c0638a1686ab0f741aa442189de26ca0dac27b084226ac27189b3099a06d2271c421135602f427689a4884309fc0668421017a11f44d289af089222744bf884e884326b44d7827b1366108453384ee884309fc28889b2883f26cc27781bb0a2106d64d784a3135a202c5224085810a02640d3416b935e138c45589ab135a02f44d28897083e1ff40da87d5059a26c413f80cd0a4e1524231816b135a0b344d8827b0faa2d0a0b5c42108d21eb454585250eb614d44d487a10c0618a40b544e3935a26bc05e89a5112e1ff413f84e31366147428889ac8a3b0cdc4d545118e6a144a267c9af113a140a0b2c1650ca1080e2948512836b26b40da8337135506d610187d5059a26c413f827b019a02f406381b4841f015c1a541b5935e269444e85110a4e26b449c89a5099e1d6c3fe854908c61c2c4bb897d0f2a0c4430987350f4e229c54d815b036a14740aa820f106d24e649c83ee8f2b11243ca8481106d24e6188847d0891149e4d787010e620fbc4d483110f2914464d787070a4e0fba24cc131025e26c44e089b71271080e10180bd1349080e24c8203135e22ac2764499935a26cc101827f135e1dec24c44cf8a9211a2101c9ab059a26c44d6875b0faa09ec10184bb128e12a426789b284071f5413f854908c604c409782cd136203344d78511018e133c2b889c1136e080a288c7fd136625fc29485108fab0f2c4d987d512fe26ba3eac9af059a26c43ea89b291c326ac67b8a410ded0fbe1f78a6d0c951b4e0a38aa2859b0eec05e89a504f61e7c4d586d309a226b209cc13911c1024e1668092940301b401649fb827e24e24fac8f90c4912961e584a4838f14d429e825f038e2c2a3d2ca5d0f4927964d882cf0add277609f801715ce12dc03649cd903e143c42f825e8b3311f41e585988853133421449cb8042008c4d5830307ba0b8c23e82a689df133427749c7830a17aa274c311089e11f427489ae8a6314c407c4627823a149431349b58c261e52426c58110aa213227bc6130891) (ReplayFast.packedGroup 6 0x177c2934a1f943e2c2453c894f003a177c56b4aaf9b4e2b422abc2fb0aae1f32273c75b11f2139a2dacb37134a2c4456f414b8d6e24ac58940c7982a2cdc5338c1d186226940638131029620ac2da40c7982a299c60e8c3117ae17244d48aef018e2c522dac5b5155d2c560ea852716392c4e35b89bf10562bbc56f4b118ff61a74063814b0b69067660a8bd713522c740ce81d4961b3054341891915be20ac3564b0b89c20bd222dc45b04ce1142396c90f030a0c2418382de855f0ecc1ad85e115ee206c39984df0e6e36641a282af0e5927465828b0b13a223641e048e799ea239c4d54a959b4e1cca207ca95081d0aae60a8a67183a30a46188bd7135226945828a790b920aac47c8bc291a716d434e435f91a60d7a15cc29705712c2e53a8b049613287c53c894f162e2af2583c24f12f52c166148c3114f206fc50f4a678b9e299a40dc3b306b60e8457b87371b721cb41a246899366206c3444b03936625944008500960334cc35a4afb99ea338454387f515752bd6259834495e32d3445b83c08287050c3fa4aeb8c0225ea55dcce9149a1cec55d4ae394f61bb22dbca970e2217843918d9d0e6636a46dd85b6886f2394304843695bb18243f448e9887e33a45268cff0e462bb4394873b11d12b4e1308582855f369c6dd82af1b5114f64d9897f0a79151e4d8846d0a8d2b463888a4315752b360e788368b6f14e42db4ac79a92157c56c429b839e0a6a21bc7030fd21c8c21b45b78b6e0d12474c539076623a41a245b78b6e1442474c8e90a212b0e26f89c4956b367455a4ac199ea26ac2eb86f68877338421d4abb8e460ecc55bc729152e1cdc6dc83450e5b16dc25943a187421cb24e2c9c50e592ad64e28dac9563353c6af47179a9a1c5a3d0cd4d1abd1b363d086cc8017002c36645bf8b7e1b32364c7a10d91286600586c88e6f37a439b45079bd2141a259cde9096514e66f587368a2337ac259434192fe26ca0e3c539038d0cfe19f83408603003c180412d825a1442509ca13135d266e4a38a188d2305f44cd4115822a26c22e6c5cd1351014e187805286b30d644d843c18d461a420c0c1f9030107ae1e081ea876305fc1d846278b56189a471c8e3119d1a8e24686a286770cec070429b85362bea528c4f90e211fd66708a508a7b26cc4b2853c8a23052c3fa443b99d2144469c404d809a0f2c4d9869b135e25fc1e8843b1359013602689ae955f1a7458e46a788c61142221c69b0e2a148a026c443009914a64d68807149d110e35382c9100626b2026c9b3135e01342668529134a07d422145298d1e0af20d2c3ed034904061d580610201013602689ac8a471cc4291404d935e2abc4bf88070592013444982fa809b0b24557897f100e26c44d5852900992abe4c589b08d6b33844d58cf50bae1ad2556c75d150917d612c82e50be915e6449857895572ce437448f591ea14fa528cce90a211c063dc84448d1f278c52746878d0e1a3c380473b9a8a1cec4828d4c949b351438b8d4d1a66292a482c90514a227722efcb610bbe2d7a4c7c9b1096e263c22048cf99ea26ac21f88ce828733ac67f8142931f26c425b8a6091cf175c52646ef987e1bbc61e402380460084520455f825a04bc2af41538296054c2af48e58032006c52048cf8bae2caa13ac27511ce2392380c8cf03b910de1d98deb086d12164d58701090a263a554cab308512a9667f8a9a954715fc12a49d193a229d2550c6af1a7128765f08a1c95372bb44ee4a918d3e2c72471c43f11c5292e6748a4a94bb2b844e84a4b939a29722cacadf149513ae1e5859489930f0c26443b789d637041db4779809a26aa059c207040a184a056c0ad01660e223b3c9a50eca1d9c12840078636001c255473f8ef21cfa547c2510e9a0d324fdc9fb13652a164d8856907ed2a0e49c893e907f30a434c883e855f0abc6ce49e7870e1382471cb2b11c6279a53ac24914f129ce60a8a1e83b711f40ed47bd934a040c3de4a6d8bd235146a445418a8226ca524c47f0ef91d164d2832901c61d1402585b28af726ac23e857a94430c4444f864a93eb0b8c60a87de938333a44e049eb8a5226ba4c1c64b05f60c443f089aa905f27d44d84389870628841c447518566260a2e6c61f1491130e67585cc89630f9c214411588c20452251c1bb100e128a051c4c3096212b2043c0a3010d044605e882e818f1a7456f811115dd022e06381f301151cfe3a8873e91cb239412f4341868203f41ab4773899a1dca3cec79d13d5290652089ea94d71ac452886fa94cf123414a8bc293e72f5c4f94a5d9656279c528ca9d19fd292e58e885c8523061414b82908d8f0614363480f935a203c59a40538332014a4b5c3bb08fa0c0c4b54a4787761e7a51cc3af0c990e961d28352946f24e44f184208bab18a42ea44bd897a2b421fbc9b107760fda246c48d15f62a4450185c8845b08b411a80da8a8f151c2204a2f95be2c72514c6ad03ba2b7a50fc9d114f2226427ac24914210abe27a82af1ab1287657d81ce932f2b7c0e7495192a2020c4cb4a1b903a1f2a4c7c9ab0c26263a32bc9ad12b2195a50ccaab16851c0626682ed15511b4638087070da115ee17683ab0af5285657f84ee8c17182c3a5457b9356184c2bd82509427056430a47ab8eb6224c3d546e1935622ac3704a1198522b7a505c7310da1))))) (q (q (q (ReplayFast.packedGroup 6 0x314c1bd82c1134a031c12182c5135e26b40e18a670fbe2bfc34081f503d207c40f9861308fa06144dd8d9907560bb46d38dc10eb622743bd853509ce055c08b8ce90cb227345358abb151a275402b87ca838707c40f981c2899f29cc0e742c5818e07d416289af123a090a162c0c7134a07d44d982c5134a031c0fb8243140a07cc0fa89b309aa26bc0f88613099e061423e861308920f342bd42c593560b140aa45239366168c31944cf902622744b2877b0e7e11e4267847d12e625e406689e912ea06143018a1712f6017447f8889049e1e9226ac0c703ea26cc4d289a909aa031c4d481f303e226d41e6850889ab0b144d541c3936a0f3428440c78386031c4d989a5135e25fc2d2857709aa26c412187150d36148c38783110ef616d44d544d5934a070c4d780c70b4a22744d989ad0aba200c26a856b1186149226ac9b3100e135428545779352070c0268243018e26cc0e189af12fe15dc4d245b588fa18b22d1ca710a01162e4d689470be115de4d6855d0ad626cc403811d031914361dd879e8387061414b896e833b1a8c61841819362230c6da89191192231c28681c31165031e5a28181135e031c4bf89b6818f26c45a28181135e25fc4d280c7033910de1e588da833b1a3c2104181935a06044d789a5114628dc4c14181935e269406685a514f905ee26f8d98826b2c74415819c818f2d144d289af113a16942bb83d3018e05e40bd40c784862d144d289af113a26b41e58b430b4a15dc4db8a370eb6207c0a683d308420de43a68da70b1636642668d331b822d346b28ce10b9e30541d682c114ce05543ef87e10ae20eac20f82ed09a61b8c1888a25026a2bcc3d580b10f5a30a455c87b9018e060467b88e109f210da2c5c3371076107c4d54577935e25fc4c18807135915660548bc2886f34cc4d68d4511d2292c21b45538a2626aa263c92b098d04563e28a3b0229149e44e8a8b0f4511b623688908a1327dc445413f827e07c409942c5935e22743bd88ab058a03344454243848626c434844f59362117c542405f9356017c33e82588993062453c44c790561a1a16dcd4911ca2b620f1cc3d187e179c0f186f505b5101660a8b4d050230746188b37080a29e444c8005157a2c5c34e44058502307459b89a5186229e444c86ef11a50eb616086c885572b741d940e79362051c073415388fa26ea067c9a9182a173c1608a670fbe30a460e8c3117ae2f0c2e4814b19ee2a1c0ab8ce919fe033c482411f91c6054c595411d935e047c08e85a30bc90a4e49a86130a11045630f8187050902d64d883c3022a262405a8461028e12dc0fa8185052e2802121c9b102aa0eec3cf422999ee2a1a10fc5e102ee2b6a0c4c189135907be60a8853159206245144157982a299c60e8bd713522f0c2e48b04819f033c0ab8aec82a7305401188e502a62af456a8a2e818f26a460a8b4d18522f5c59b8bc30b9207bc5338c1d1862269458e80c71056177c0ce41898dde261c30e4155855626cc5a289ab135a0cdc5eb89a5135626b427a815509ce2f0c2e485cf182a0b0453387df0d9233843718cf50bae1bdc45182ab183a26a44d7877b1a662d3429a84f903120aac4d983cb099a0af41bb87490d8d06266148c310296031c4d289ab09ce26cc1e584cd057a0ddc1bc874d1a6635946e081891366051c264846113f60a5c41441899b4e36640c440c7935230545e18bd70b9216d45338c1d18622c7449580c683131ad46708cf5150e35144d585d70fea33a4474873b1a7236cc6da885707663524216861d0b6d05564d5846902aa0aac4d983cb134a26b44d785a5112e22ac3fe8645121a15dc0c48518843705ac58e41ef95be23642da41a7982a1a0c56f8b1d105624ac55c4181982a2cdc5338c1d1862173c16087df134a1adc4df852702d5055e01181530fd505564d289ab135a26a40aa86290c561c2c509415589ea0aac4d989ad135626941e584cd135e0af44f1823f06ee0de41d6815703ea2d0c0f78935079612ac240870704ca25f44bb8897099a229c4d4846914aa0a5c0c0813b0c8a2a4c0ad840502aa0ebc45482f50a8615142ac855315e6028436d86d1031e08a42e284e1034d07be15589b30796133415e837706f2100c2c54157855626cc1e584cd057a0de41bb81ef013e12a410d8157126a28c410f82b10485086e15589b3099a0f2c0f784a9096a027c26383ad057a0de41bb840310fe24d415886170526086c59d8678875b1cc44d44293926a027c20189f70c2e112c07a829308b20eb441646bd82b2158a306c9af0b4a183227ac9b113160aae4d689ab134a134415543478d6e13d44df4143828634e2157c09f01ea1b3c36584968557061414b89af1b8226b44d28897100e359450f85cf182a0b045338c5304fe1f7c57f8ac11a6613e44d58b4512de07a46d3877b0e5a02c429a8ce10d6a0aac08b87ff068e1fd448c8d390d822ac435e85e90e220aba35ecd45149a1af240dc19712cd07ae0cb81ea8d7b1af4446881a8cbf066432f4a1f8e5a26b44d8814708c20a5c0c283bb12de220c22881e915a2305459b8a67183a061414b896f03d230a461889a5135a35945a685cf0582314c13f87df15fe2b0469984f917ae26a43088a1f1362370435a8b4509be366c3fa8d3915f617a45574afb9b4e2bea568c1a10256009405382de8a4f) (q (ReplayFast.packedGroup 6 0x26bc16985f70796134a2fbc9ad0eb6224c4ac83cb0fc211f433642d3830a17dc26983d707b207d416945f7830a17dc18885128bef0fd44d6875b135e224c4ac852f13c617dc210466d8622081451b852e8bef02cc3f045f38d4e24442e8c0a70255147642e87648a3701344d48601017a1c72098c04d13520e6c18f851a80bb0fd4098894900ba0a6402689a9024a26bc4bc897314de19b428e86df11f226b41f88529029a224c3ad8525088a1e8c0ff804b0bee1cbc38f80bd021628b22aac47d0ba1146e0fa8566826301344d4805d07ea26cc09781310a3a22ec2cc89ab0b9a0c7c0fa856689ef11f427b42f387e217ca02ec05d05e626bc53783f512921e42179c04d135e01744d483f5024a252453788f9032b26b41f8814d11261d6c0ca420788fa0bb4153405d87ea23e44d789b300ba26b44ac88930eb61ff40eb85790a5e26ac18887e0840b081c102827709ed075e4ac88930eb6075a02ec9ad131626cc1fa88f90bfa26bc4ac88930eb618942aa83d1099a01740fa84a30a5d017626683110ef60bcc4d5805d00ae275c2cc847d05da10b440d851a87eb26c44d783f512fe262a1fac2bb07e90aae2b88d450eca09e447282aa86170c2c23b475591b60f1a3a8c8930efe1d3c297415193262bbc3aa8af300d2278c0a8441d80560dba1fac9af135a26c40c284610ea225fc05e83bb121a11443d28185136211844d789ad0ea229bc1dd894d0ec226ac14e88930ef602f420b89b1009a26a40a3821707720fd43ae841d088a147440f842e8f4b04ac05383da8ecb351454d857704f20ecc3d08d3315b518f631e83c68ec30eec3cf4751931626c239dc41d0a3a209239bc7b30a3a136420e84108e3b1b7c14c897a8e330ecc13cc72304f11c5e05e8750809b013432d45f3935a201c2f985250e391c565218a6d15611c3e4d78893100e02f4159870e8da32ad426f86d08bcb27a40da85e48ab71d2c29b855a89ab26cc4b284d48e23292c53c848d0f851c3e3bd80558c9a01541d7895c8e07314c53c46fb878627e2283c297030a25ba13cca97138a141a0f7ca4b09f21c8c39485a304f212cc2db81ef152d1b1e1d98ad90d8d1b461d085078b6e141c57a46b195ee1ccc2d186b104f11b1e6a486c68d97178435e46c78bc20d6c35ecaf70e66168c1a286b1896605ee2db85df02f6210a350c6a10d7a0952357c8cf09f21fa431546a387661a4654b85b68d1f0bfc50c468d90aa2862343c60b10a919f62f888548ce72974337ca7514222262011c02311ca2af232cc801109a1d822cac7e90f4235546ab88531a92219c577859515b107be1d987e90f4207bc319464589862a822b8c52114be15c2321c4ed10c6264a0a1ccf50285113e181844e8c67130c5508d488c5b175c54d43f38bae0fca315c3b306b61ca429c862b068906fe35b81bf068d18ae54b85b70a21185e60a829a85970ddc1654301802e05fc180460b8b9e2b3453345f193e625b450e45df9b761f8a283cdb90a0d16de6dc87e28b6b33ac4e645399b8214e22d1cdc10e6d12e66e084b88aef1ac438b45718df61c5a27cc4f90e2d155e35887028a4f1ac438845218df61c4228bc6a31531133e5708a98894b1abc4ee44778d5e34ea1f9caed1a750bc617889a4877b031c222868d102e118c3b2430b8616239a14dc29b13a106860d089ae86570a6c2674325944626ba18cc99702d50a6e14d883c85ef0e3456042e984fe2b020d0c8ab0f0a190a0c1c74d0949022e4d68959158900ce01980c713560bb41d5832b099a0f2c4e989cb08fa0c0c2d087ed05ee017423b84ab054e0c9403a82e907ce022a0b3cdb51572231c40f4155852e060c57e403380660cac5a240338a2e26a419580c70342269428b832b03ea148438c89af0b4a26b444b84d10796031c51b8b4307a610841bc803302aa15d42fe816707c20fca0d0c9b1034207d44d289af098226da0d0c9b108be0f2c52a8297030a0ef40a38319034114864d289ad135e225c19583cb018e14840c28155095615d44ac8a370931145e063832b032213aa284c7c70a9504261e5810889ab26cc34c892e889b26cc4a68699160510163c18abe875b19bc339860a85370a6c533432b934a26b44d9832b13561344063872c8657031c181890e82130c0c0844033860611f41d58935103611344fb825100ba00cc195851686ab0c0c487414f803e006c0a78a48858b0eac030830306a9090e4d788971366201c2ab421188fe06441dd84aa838f33a45524117936625fc34440c7818e07d44d289ad114626cc08b80c7042e08444d78807038e26cc4d28117135a26bc4038a4e838f26c423083bb0d160ee20e1c46107da0682040c1850ae1013e04085f48077013c01d418188c20eec46e4117822e26cc0fa80c6822f045c4d585d719ea33842e78c15075a0b044d28243135a139c5e1848d0fbe1b8c37b89470eb626bc3bd889d0a6a055416280c702fa060408b89ad135e201c4d289ab12fe18520c0cc5303ea07a40f88a0515fe30a454386b11b4e370423f8d65080a33a43fa8a4d0e760ecc1ad85090d220f346cc86a70a4e114455b87ab1b6636d442b81810fae10ac0e34117934a26bc12180c7135a201c4a381170b4a25fc4f581c2822f031c0f881f30c2611f408b857b079a25d20e1c1f703ea09dc4aa41179aca173c60a83ad19c2) (ReplayFast.packedGroup 6 0x11f46a2824717ae17bc614800b1a6633846b284431006153c1158b390e122d345338687030202cc4fa86b719ee1b8c3408a8702a2106c6d3873b0e6e1e5c0bb83ff033905465e18151152208ca0dbc19514fd06d64d487310ca602ca0cac04d17ae17bc614800b1352017439880b7135a26bc40388931a6600ec6708d65135633d42eb83370d0e134452282fb1a8a2d341718b39115e16ac2d48709116e1b8c0c08da70dee1adc26f86b5150e13e40da805d135a26ac02680b7135e1dec01d894d100e224c17d83bb0e1229144d48731059a06544d6894d135e201c44982fb0ef61c240ba4195830a11840ca8450836b15040ce8d9b0766057c3f48b1d10a62b240ee869f178609f443d8192832b061402689a90bd6118414e84cd077626b409584990eba15cc0ca842f14f624cc4ab84010dda0f9401082e50b8a102c17a4195836e22fc3db8ae2832726a4429861d0aa2122400d854305ea1f540ad877c82eb26a4398887b135a06142f5899d0406207c3f740b79366298c4d9805d135e01344d4898b13620fc405b83110efe1dec29287871356099434a83d108fa1d1c10283e8816f26cc4c580b7135a26bc02e8175079611f41028a3682eb061402e8039135a26c43ad8959135e224c3b7820d012214bc32e84d307ae0b1c1b940b7935e262c4d8804d17ae17bc614800b135201744d989ad19c226ac67a85d7066e02f45a68da7116e27cc33e83cb099a27d437186f7016e26a439886931366187c43d88f902e902de5e18b2f016e278c15e40b7830a26cc1e589ad13562d3419b8d45136225646cc85ef185226bc6998d65149e1e443b78b390122065435b86b509f207d41488369084a09c415a8227096a116c51980b70fd22ae431540b38f92142202ec2bb032626b4059803b135e26cc34c8da7153e257c4b18807129a1afc6708c53009a2f5c2f78c2900160dec02e88931a6635944d489b11b3204c41f8858b0aba14a434488c31786273c29288b116722d3419a864d0b66299c34388b7032a07b446288f713ea29e46da84ed15fe292c4e0866b0d02130c0d1c2ab0abe1d920c9c193135614320c9c9af007602cc4d98699135a201c4a686bf0ef6224c17d822b19c2314c0268bd70bde30a4005837b0d0e0b8c57f8681116e02f41e8805d1aca11841198a7903462ce40a3868b023a06d42ba80510b7a0fdc23583b903260fec10b823505f2242c36f8a89082a000c05b856885a70adc27f895d00ae0dba119cd9b09be369c67089c102be1432115c9b3135a224c2ae8689118622c41af41ff9a66292c42e81d79a6626b43f487a1158e1542059c9ad016626bc40388930076260c0668a7c81670c7c53e405d807626b422683cb135a017401d81ad135626bc3fe869912ca0614059851b1362134c1ea413185e626c202ec03b135a06b44d589af0ffa0f2c0c280b31362134c169805d026102ce05e80b2805b26c42308147005a209a0e1c1ad19ed0706188877b0aa506065338bd71352253c0ca40b3830202cc2b341ad935e22ac3bd88930ffa19320d2c0bf0de1068e5a689f317ae26a43748194833b26c46cd84df04f106560ce88d90c91057e67089ab19ea175c28e405d94c626ca01dc03b135e01744bf80bd0679017653189b280770fd44d7804d135206144d689590076075c3fe805d135a1ff40eb8185009a26a40af8185009a26a4098839b0d32248c28d415f85a6118c0af8185079615220afc4370dc101764d9853d09aa1a644b283d11186146c0ca84d3078500ee1fa89ad0eb626bc44989591a6601740c2804d17ae17bc614800b17860b0c14e8ce11aca26a401d812f10ae1fec2fd883710aa27d437181c3009a01744d4803b0dbe0fd42fd89ad0eb626bc4498959030a08344d5877b02be069423189ad030a0a744d483cb121a236c2f986a702560b5416b83150626030c01e8289034622fc3858a7c82bf06144ac875b041a26ac14e84db15ca08cc3dd892d0bf625643ad829d030a08cc31281c111d61eec10689ab009a26a430086df017a0a242fb86d9045616c417a89690e1606b40af85c10c5d070e4d9897f14de25cc4bc86991b4e314c0a6851b15fe089448f85c90d02123c324890d14f20c444e08a4b090e14ac30086df0bf61d6c44983bb11aa070c30d85e303fe19da295cd990556217467a80bd061e0c3451544879366123c486831115ca241c1dd81c28787236c37042d3935a1d6c44989590a5e0c443bd87e113550696231860107862354353861b025619ec0d242338786070e23081c313090836243820d0796134a106c78f0b3100ee1fa89ad0eb626bc449895900ba061414e803b135e061414e80bd041a07d420b420d80ba01344d489af07ea06144d682d3017a17dc14e8289135605d423183cb121a17cc353812b13e20b5416b83150626219411981f5084900ee4d98a6f0ffe08344d783f513661a64537897f135a25640c2829d0a1a11f4176865d075625bc1ea846309a624c450b87d1007508364d5877b017a10bc297841714f6118c10643d5935a224c3ff875b12b2065446183d482eb1dec4d6875b1126256429781690f56278c3ab8593117a15cc2958175099a0e144f186db0c0605641e582eb15a517de0fb87070acd0b4e1fa89ad0eb626bc4498959030a121c1698a6f125a1ffc1e584d307aa0652169c18507ea))) (q (ReplayFast.packedGroup 6 0xcc00589ad053207d401289ab1246245c493892912be295c4d78621111e1b5c3b7814d101616e40b689a903160bf42be851f0b0e16140038377092a022c11c823d12a61c240a485ed0b8e135c4358073072a2022003c033135e1dbc0a6818b0b7226b4449875b07960a640fa84d9106212b426284b5005223e447b88f1032a0ae40c28a630e561c24488800711b61a9c41c88d7085e178c0714029935a1d6c01987db0e8a0a343cc88d708a5009e4d880b5155226bc3878377112626a4045861f098206840ba402588fa26bc49189290fc20c440128a39112626b2012c4d905da00cc4d7800b00d21f840128923122e24a402c83cb0066010c18882a10396009c07280cd0b4e03640178029069626bc3bd864b113a25c2072c03300860a84013810501c901664d7805912ca245c49384d907960964019800b05420bb4208836f0bea10ac250849503f5072e4058725135a26c4230864e804f28842d68b44804b00cc1508407028207b4249849f0476072c0138099004a06a20fdc9b10c82202c19141ed83f600cc04684070926254a034c1ed136223e44d78059122e249c4948599135a224c03441ed83da0de44d78923122e24a42cc89ad06ee224c49a847d093a1254019800b053207d42898451052607044f583df04ca031411c8a77012216ac2d4893680d301a44d841ed89b2249c48b89af135a07d402c89290b320f2c41889b111f2224c034c75b0ffe01a2037c07f108901a6428863e80b300cc14c80330016259417684d903ea01641d5806880b31254037805907560e2204fcd9919ea233c3f483b310ba2b646a485e1156a2a5429c809f068907ae15080490f11077626f85b6839305a43ab41bd8ca6211c4248a0a836f2a5c3998539068a14442db85df1b6636d442b8843085a087a0cac64d0a1e089429f417f949621743f48ad9076635242f0835b15ee0e8429c817e830312e41db834482ff16dc2888344826321746a2817e825b257404b82a9072d01e60f28078822f26ac2eb8ce119ea1b8c35b86f70d6a13e40db40db90ba26ac2eb87970d6a1fa436340ad8262114a02ec8570b2a1c62026c03d142d00c622c847308a5002e0058355030a002c234804900ba02b434d89af12fe26ac4d6880709a21dac05e803114ca013400580310092058a026c9b1009a295418483070956181c18b8766809b02f4056805d09a226bc403804d1352002c024829d0d3625fc08b8b2305f6227c11880da80630174056869b135e25fc4d688070ed625344d5804d13521cc40c2861f0e261e342e685ab0b5204b402689a9015a187c05e805d0d3626bc4bf89ad100e1dac398800b00920a740c0839d032a06142348a5500760c244e384ab058e00c4239847b04e212bc2584195935a02b402689ab001601744d7897f0d36201c0c0889f053a13444d487310f1a16a42d5861f129a1cf43df895f148a09f445484e105ea180c49b8091051a243a096c9b10bfa06540928741025a1b143c185910eaa097a0c0c04d135e017405689ab135a06f405e869b12fe201c3b584d10016012414e895b030106f64d4869b0e6225fc3c685a90b561734389861f100e25342fe81950e8204b43c1859104be271c1e341b78fd20ecc06e41a1936200ec22f83cb017a0a644e4894b131e24d402289f913fa0c5c1ac41958e261a6c4bf8b230f150606022822d0a8d05fe0ff812f015504f604885c305e104c624083c681eb34cc59580f51359049e69989ad0d822ac41d983b5144e1af207ac57115b21d9413c85e90fc903be521871881bb369c0ce40ad80161cb2045ca69129624d202ec9b300ba08041e9842306f2041a018c9a902fe00c202ec0f5030a002c23489b300920a7402e89ad135e01344d480bd01160e6c1b687fd07960424486845113560c4424088ab0c1a153c44f80dd024e042c2ce80ad0e1618a438481a0815b07242a1841304be1d6432b408b817a03d40c2800b08d226cc024829d00ba26bc02683cb02122434266845113560c24183858309020b1c4f183e711da022c37e870b069226b44ac89a90e6217f44ed899d025a097c002875907fa2254516408b80160c244d983e704ca26bc4f180bd030a0c1c5a08481135a03d42348049053a0174026823f011606140058469009a26a430f8348811702b44d6895913521cc434987130f1a17f44ed899d137204b412f8533011502b6095831701ba1f4c07580ef015903d64c589b0816f02dc53c408b935a0cbc06e889f011502de45b83c08157351469989ad0fd21e8416d8608813f144404ac5df1b4e210a02ec9b3063e01740fa89b280bb10841e98379126a0a64143403b860e0b2a018c3b1027a056c0d586750cc1002e4d780b7009a26a400589b1026206144d68893100e1ffc2c5875b07e2017434d894d00761cc42ea86550a4a273c4dc854f0b561c2434b88c1075e1bac17787db0c6a06f446d84d315e626ac3d787c10bc619942e280308017291c005805d059a02dc4d689af100e224c01d89ab148a0bec1d786ff0e12027c158809513be0b6407a81510e7a02ac3678678815715a41dd877d015610320a8c201077612dc0f5865f0c31002e0ca83bb08fa002c188845308c1002e4d689af016e201c02689a900ba1cc4449869b129a06540db83bb0076113439e84d911a2056c1c785550836106409082ed0756) (q (ReplayFast.packedGroup 6 0x26c40b18043159605d408b847d0f721f1c3e48026805f26bc4d688071a6603e4670805517860b0c019800b182a0b04364848d0fbe1b8c0628bd70b921dec2eb89a91aca001c4b28d451b4e136462982bb15fe30a434087c300ba065401784df02c6012c021810f1b36037c0f7847d0ada0dba017c9ad135e201c6b28055018a26a407c85d70ef62f0c5eb85c90066002c60a82c3058212343ef82bb18521f0c02e819519c21b243718c5315fe1a0469980bd116e2d340c28299000e25946a28da713623664405824312762ce4565829b03de1a0c017410f91260d7c3e6405d80660aec61489ad100e34cc05e81850532001c4b28d451b4e244c48f841703e207cc02e83cd021e029c095845108c2118c07b410f830a220c48880f680bb33845e182c30016305416086c90dc60f6c1b389b11b32017207cc03300aa061414c86d3136211a402489af000e295c3bd890f033e0c241838263018207cc0468a2b082e26b412282430b5629642e940c5806626bc03880c481ef26b444980da818b00cc02a80c503e6061414c80f701f218143fb40f98066002c60a805517860b0c1608965000e26bc062848d0fbe1dec0f48c290d9235946a28da709b2338437189ad1a66201c44980bd0c421c3c5a6864d059226c46cc88b7075e314c12187ff0e362bfc59c833515721a0419581ee81ef001c4d783d1077626c43e689ac818b06144d78033053202f40388305059226b44d7880711260bea02ac055135901c64bf865a80d31bbc4158ad7085e14dc3388b0e80ab00cc005819d135e224c3bd80f711f21eb408884e7167201544d486110b9e0a545eb8c150dd2297403480c50e0501a60ce803300aa26bc449877b01ee23e44d484e70532201c05e880b0e8a042c3d587d901f21d6c038896312be01a44b28d45033a03dc47c89af0ef6224c3d6803300160a642738807017a202c3a281050c1233842e78c1505821b2402a82950fbe1b8c08889a90c222ce45eb86e914ba1adc34085d71382155c45b8b4d024a1eac6b280071b4e0ebc3dc87af0f6a33d409182af10ba171c6148a9b18a605ac3f486ad076610cc1ad83f31a921b2a034c64d12e61384034824f0e5e199c31c887b029503de4b28007033a01544d883bb09be366c67085cf0066002c60a82c10d920a543ef86e3017a359414c8da7021e03146298aff0d0206143cf80f6821f13644b28007033a01544d883bb09be366c67085cf0066002c60a82c10d920a543ef86e3135218445eb89af0ef6201c6b28da712c6257c1008c5312fe1344398888f1672072c374815b14ba043c46886b91382057a100c3bb09be33846d38aff0d0227040af879e818b00cc45b8b4d135218442e7829517ae26bc3bd8807001630544b1895f12fe1344398888f1672072c37486cf0d86297406241118dde20ac3f74055832226bc019877b017a01c414c800714ae13641598111135e224c40380330eda25fc40180550b5216ac450419d833a1cb20ffc811082d07ee354888c83db24044798274833b26bc403897f033a001c52b850b11862304574419d8e5a25944d884d1042226a430f87310c222f5c019800b182a2ce42e782c1033a299c108419d8fbe1b244b58cf51aca001c6a28da7169a1ba445b8a5d021e0e34560819d1352117c0058299182a06140248147035619d417a86cf0d8603120cec43f0bae07b42ab819d07661fa46998b2a818b30a461f821a80e301c439680c500e2314c4a389b109be366c4898d650066002c60a800712ca369c26c85cf0e1e0b0453387df05762bfc1748c290f86037a062c947136226bc4038913032a00cc26c847d119623442aa815b0832224c3bd870f018a28e432689a90f8e1f241fe82d3092d01c64d788071226065426c8071015223444d4815b0e62187c0598a4480e334cc038410f982a1adc263834680e300cc2688947136201c422f89af100e244c0ca84bb06ba02f414c889305f61bcc22080450662043a038c4d11672173c019800b182a0b043648947136226bc40389131286359400389651a8a258c4af84d911261dec38782fb111e2d345eb8a670b9a1c2437f8071039622dc4a787df03261b0c52e8c3f022d03de629850515fe03da0f6c9a912c6173430f863b0325052e4cc844481b726c43ad87da80bb338435c8cf5182a052c35a84f901b6062402e861c81b71ad467a80db0fd2069c38c41cb935218ec30f8b0a833f0d242014195800e0f441dd893c82eb0eec26c8c3f12562b5c55e86c30ad2150c17286790821052636686c90bde305416040db99c21bdc06d414388d201240cf40f798521f0c06f40e590b2216c4c940e39362137c6cd8da719c21a043cb87230e52168c1a284b30b6e2a5c1d987e90d6a291a06fcce119ea351469986b509f21c8c39485a3068a12cc2db8a9707661fa4264813081b3023c08180de805f173c24688190b92133c3648aff071a1b943cb87230b3616d459587e9005e0ecc23e86b1089e17846708632816f251427a407395fe07ba034c4fd11f2205a02cc8cf14960c0c670402f919e1fa41d986b1152e17843998d490b46050c1a2859b09661a0c2db40278a96056c4688026804b2f0c05b4007804a26ac003877b135d00a615b87310515009e1f180f70a95001e01289ab1246245c49389290066295c26c800b03ea26b405e802712ca) (ReplayFast.packedGroup 6 0xa6405e842107a60da42128935096a092c15480a3078e02643a980a50956019444b889f008a03641e58b43146e133446b8267065228b41d3809b007e21841f387e7026e0dc2032c9af135a07d451b83cb168602943a989ab0f0602f414c80a304960aa42a7881f0a1e24241d7825f000a1d7c0e983e30956018c133852d01fa0e741f3813700c902664d6887903ea0f4c49a81070dae26ac04f80310b9a02f44d48a35135a0f2c5a189af146e369c04e89ad00161b5c4d585cd1352187c1e385511852262c6cc81f5079610941b48421017a28d45a189af146e34cc60a8bd705fe1a3c14c88b71aca1c344bb897d0e0e03140ad8603013212d44d683cb168628dc15f86a10f0a0984141853107ce12ac09988d7045e0ca204cc25f12321d641f085970132143c332841303a615146a281ed169a09544ec89f30ad61e543e18b390d6e05ac17b8b1d0d5d03164d4861f05ea125c2a2809904be0afc0c7817314a5027617d89b904ca180c128849700c614b43bd809c814b26b447c8750814726b4240808f11b612ac18888870af21eac3a18792813b1d6c0a54099935a1d642cb89e680630a640fa80bd050e24d41e9809f0dae02f421c82b713560a640fa8287030e21ec4d689af013a07d414c80bd050e24d41bb89ab0dae027c0c38439056e028c43d81990ac20aa415a8197054a100c01889bd0e4e1da41bb89ad128e24e436b89a9135e00043ae80a50132225c407840e81331d74152803103ea028c48d86d7053202f419484cd01c2026c19983910132104c1c2409d8ef623e4449855d1042027204fc09f030a0174201890e813f34cc4d6800b03ea02f414882b50dae26a45318b45185206141388bc3182a2f5c17f868f053233d44d589af19c2175c3bd83371a8a2d344f98b2f04f61f0c0df82f70d6a2a1c2bb83cb1686027c0138acf082e200c2ec8a82813f002c0fa8299135a0f2c5a1875b135e224c51b8909106635941b48425096a366467a800b182a33844d585d71a8a34cc35a80c507660d6c0c2845b1466027c0d38da70c55031669989ad0fd206242ca404b8096012444340ad8122170c3a2409d9272162a012cc1502ae0924012409b8bb612ec55384a8813323ec056408f89021122042c04b0b861ef2041c9ab06ae083c12c406b83b601aa03fc9b3000e0d9203ec06d005901ee23e896680df26cc4a3880d140d019e4d986a5000e201c4bf852280bb11a41a4405587a211f4255404d942e13da023c07f00f608da017c083005d001e02a89af008e009c4d5800714ae01744d6850b1362013413b84e4809b011c4d78a57000e01744d6876d0976142c4d8803300160a6402a8965004e26ac17684d900ce0efc1d5847d0aaa00ac2b4808f009a08f2033c03300160a64042800700ba295c4d78047135a142c4d8876d097613640138055135601bc1d5809900ce01f204cc9b1006626ac176808f011a1ddc23e841c80df00cc4a9841b028a023411d877700dd0216013800d001e00442bd407d90222644128407786c20d8c129405d804e26ac23e8055030a00cc40d8975079a159432e8a2a80ab26bc023802713560c4402e8921122625fc181830f061a204402a8077004e26ac523407781ee01ce0c284d280bb01744d880271356291a033c027135613644b283bb0aaa1064465803300160a6417683ab07fa023404d8b1f0bfe0e0c02b83a880bb011c4d780070f9a26b202ac033079e111c507404d80ce2c62023c047122a24941e88965004e26ac176803309b211f4465855500160a644d783ab017a0f2402a8007123e13644b28027008e26bc18889ab060624944d689eb1b4e00cc176891507a2232c090800b07fa1c5c4d48bd7075602f44ef8c29182a2d344b6804d19c21e7c4d688931a662d344b68c1505821b243718d6513560eac6a289b11b32230c460814d0bca26e45798b3918a623840b386e90c2e01ca02ac3530056044c12c808f12ba025c579812d05520e0c0a6811902360ea44d884570bfe09ac22a404787a2009c4d584d90aaa01544b2802713560bb401984d90832032405f89b11186230423e83ab054e0e141a88b25061e0c3407880f3008e26bc1288077051e26e440189ac80ab0f4401389ab05da1364188847d0aaa02fc153404d85821f7c3ca88b9106d009e0198299000e25946a284d9135e01545e18185004e006c00f859f130e25443bd89ad1a6602f404c805d0066002c14c818512a2175c6708bc30586305416086c9091a1f7c3718cf50dee26bc4d68893100e34cc3bd8141130e09b46b281f303d230a43e186b70d6a2a1c2bb807d05d6013423f812b13522f5c3ae85c90b2a0ecc06e855d0b161ffc410842f08c6178c499407d83e607c44d68893100e0a645478811136221942ae858b08c6208202ec05d135a224c403800b028209b414c880b0aba162c120882108c6021202ec9b10d56088425f805d0066002c60a82c3058212343ef86c91aca11fc23d8bd70b9229740ec811680bb01f43be404d8066101c026805c8133201c0198141030a0a6426c82ed08fa232c02e83cd032a00f40ff405d813a06a403e8408805f026411b40278066002c60a805517860b0c16080f9091a1f7c4d7877b018a26a43648d65000e25946a284d9135a34cc4038893005e25fc398898d0a9e200c0ca8b390b561c242d48af1031a)))) (q (q (ReplayFast.packedGroup 6 0xa644d781f5127202d42b38947101601cc40185ab0b5220cc3a080f6800701546998033129635145a6809f13e62f5c33e800b182a1f7c346803b19c21b8c4d78893116e02f414c89a91aca07d40128939135633d401385d71362366c05a86f709be12dc0a88429009a30a41bb8a3510f61f0c0458a45064a18ec4578b391b4e064c374816b0f2e0d1c39186b50e521fa41d98a970b6e06046db88430bc2352456c885d163a039c001811080ab00cc14c81f500aa26c425b806b12de065c0cc84b080d701544d88033013e07d414c800b017a12dc19b89ab127226bc449854f075e01ac4d4884f037901ae27d806a80ab26bc02a88030b5616a4375405583ea141a01dc109006602f44a58027136200ec49a808b00aa092a04fc1910dae13ac063405580aa26ac26889a51296009c0d04055860626bc137897f0df626c44a380070d4a0154541409b803e006c4d882cf09e90216082899481031a940038a0a80ff26c4230814710ee209a01cc29907d60fb4167881105ba0942018c9ab0bae33d46708d45150e2c042bb4025935e01fc4d486110066002c012803112fe26cc05a8039001a003c040809e80bb12ec3b7818b029900e601c8025006225fc4d981f506f2108201cc025006225fc4d981f500fe26a43088033001602d40c2897d12ee07845f68beb03ce0a6404f85610072152426989ad084a12ec02e80e501e2217c276405d935a1d6c4498467029a21cc2c684a30b9602b409e80d3099500c601889b3063e29f2018c9ad004a061404d8a6f00ba00cc449803100fe26a43088185013600cc1a684610c1e112c22880bd067a17441ed4031936202144a38031079624b403981c101b5021602e889300fe26a40128185013629bc4bc89730ff6210401989b1128e1d6c06180851182230c06280bd006503162b381f109ee26ac3bd83870eb6224c5f68beb0cfe1a14276853f092203943d587a9106a244445889fe810b26c44a38033017a0212061c9b1128e061404d803307a202140618a16810b009401985f7000e10c203fc03300fe1b5c4d9407f804a01fc4bf89ae80ff00cc32d405d80660a640128beb030a26bc02e89b113161b4c4bf8611013626a40428033030a0a6402e89b10da618444d48025135e262c4bf830900fd021630784ab13fa06bc09f405d80660614042805d0c2216bc4d44085830a00944d78085136625fc04d8403121d026e01980130131021601989af030a0a6401281f5010a03041bc8417084102160c280270606144a03fc03317d6030c1cf81b3050901f620b89b280e301c44d94025804a00ca036c46d1361014600580d90c4612ec1b540258016073c4d48611004a014405a894b004d01464d9818500a202f4567405180da01440e789a90c2206140058297010a02f414389b1028e26cc0c2829700fe03141e884bb00f9021603689b3000e148a036c9b3135a201c4d74051839e26a430889ad03ea26cc0288807135d01460fa89b3000e03641e881f303e207dc06e85011362051c2308a8f10fa029c04d4025830a26b401281f503e207cc4d986130d7603740a989b0804b002c4d681cf135218443fd80f3004a02d402889af030a04241e5807311261d6c0e0852e80a300940e789a90c2226b400580b50cba252c2b08b42804b03cc0e789a90c2206140058297135e01440e789a9135a021407989af136606143fd89470c460f4423e844f11261d6c0128461119a153429740259302073c4d48611135a021407989af001626cc0c289470c460f4423e844f10821fec2a88a03182a0bfc34185231b4e167c0bb8ce10d1e224c4278c5306f63664012881d0eb623040368781014901b6449852e80a326c40a3834d00a212ec37c806d01f101464d681cf135218440c2829713621b4c44987fb0b3e05dc6708d331b3635944d980851406002c60a82ff0d1e21042a88bc313021404311884f0362314c1bd805113661dfc3c080a480a318840b88b4d116e0aec2f88c290fbe20fc56b8aff14f21a043888a510e4603bc356816b167204742dc805081df35943228a430766033c2f08d490d8235140e181cc819f366c36889b0804b26cc449884f18a61d6c67088c3118235940058c1517860c444f5864d0bca05c45a6833516721d0445b82bb0a2e00940ae8c2915fe1b944e087a915ae0c643dc86ad19ee033c26181cd0a4e11dc07740f3935e26b440389e3084102164d68007136607d404281bb0841021607989ad000e26cc4d78893039e26a4308800b016a041c3ad890903ea0a5c3fd8841017a19740a6876f103e2bbc042837300e60742083c9b303ea136425d84a709520f6432e83e681f3183c01640f38212001c4d940f181ca190a06ec1f5136607dc003852281b326cc0fb80070b110326449877b0c99029600380a4818b1a940038500814b126c28040a391f215e2026c1870c3e0a1a00bc011002a028c4d98017030a026c4d8804d004d028e019897f000e026c4d889ad128e0a740c28a6f12f225cc00b8011002a02f45a2865b0bee10c44d483d1009a243c48889ab0ef6224c3ad87ab0a5e02761278aea81370f144414099801a005419640658f721eaa013c03303ea26b41e58b43135e28dc018809f0dae26a44d5806512fe009c09286a5127e230457440658dae26ac04f80310b9a07d44d683cb168626bc51b89a90c3e) (q (ReplayFast.packedGroup 6 0x26bc01383371356224c3fe81bd0a9d013e60a87c3010e19cc61e8c3f1302210412d402b861a005a013c033033e252c01389af0066252c0cf86e7020e00ac0aa89ad0796060c3a687e101f2134c1888064805733dc6d383ab05da26bc01d8c15169a25b4160804f17860a043ef86c90066252c266802b1a8a067c6b2810702aa26b4699897712fa28dc0d783cb08fa06a424287ed03061d343f0838d09de036c5a18c2917ae338426983110f862cbc3ad889300ba053454387ab02d21fc448c8af3023e078c1d1808302e6021c5648122809f00cc4a5819f004e26bc019894b099a00ac1e585990b42034c0ad89e306ee26b4045861f0152013c2bd873101662912027c4cd135e0f2c06989ad06ee278c0cf88f908fa003c0fc807512ce044c4cd80db095603e4188886f0f5a1fc43ad805d025a097a015c033033e26bc01581f5009e03dc08389ad13c60de449a8027141e27ac03d404f805607d4066803305320a1c0cb819907ce03da015c0331a8a067c4d7803b182a35940798d99079606c4176802b17860a8416182c10d92369c0ac89ad1a66018c06685a516722d340d78af1091a22dc4a583ab03521f7c614838d0d3a02ec027831106060c3439a861319c21d34438817902761d6c3408bd7026a0ef40d980590f720cfc1d9817319ee0d44391885d00ae2b2c092404f836200ac4d785990796056403180bb006619741d585a90b4a03344d682a108fa0bb432984cd0e62018409f86f3027a0f744f083e7009e01e451f4061935e00cc32e83ab12960a8423e82ed099a0f2c0cf875b1126018405f837707ce1d34132813b103a14941de804b0c9a1ee43de8192817f26bc449819f0eb60eac1c5865100ae29143e580b3030e2a3205dc9af099a0f2c4f180d280c726b44d7889303ea06140e08a370c9501860bc8060805706c4015830303ea11f41e58747103602d2015c02b036211f417683cb0066252c1d589ad00c626bc449819f0eb623e400c801b003a015c3e583110c261eac13281950105018e0ac8062805726bc0d8847d05da07d44d680bb005628da05dc3cb03620564031402b935e224c4f582fb075600aa031c9af135a224c0cf875b03620eac019894b0c3e11f432984cd079602ec0108063017e1662031c0630ef606942fa89e30c99018e01080a907560bb40d083510c26018c1328138817726bc4d6819f0eb60eac01982ed099a0f2c1fe82590302025c57989e306ee02ec4d38ae7168506c6019819f1296009a0d7c03b182a2f0c16182c1169a06bc3ef86d714c62f5c6148b2f036106ce0128033116e2d345e18d45007630540ea8a4b0fd206740c48645167e17720becb2b02fd01860be8483006626bc4a5806107561974309836706421584173875d143506c63e1816683531d240d4407980ae01e20d7c9f30ab20a0204acab5152a025400141a980660e044344159899a232a09cc005135e224c39889ab0c3e189c24b866902b2120410a86710e9604e43bf864d049a06a44d5835703fa0dd43fc84f1116906a63b88444817702ec40a41a780221d3403587a7113619d403187d4834b1cc405486530165068610389aa833f03cc4d8419d8e2a26b20cac9af112616ac3bd89b90b1e1d3c3804193834a0d4a0c7cc2917ae26a44fa879515f220da0c5cd9b13622ad456181dd000506061d5877282ff351456587e882ef292c52841759a8a075a03cc043020a01e20b9c4f914be29420b8c3390675059e60a81be82bf227c44b85d282a735144d5843307e635240fd411b99ea10fc6b289ab19c2175c0d6811a8133351467a88cf026213e404c41518fd203061d983b51b3626c46d384df0181046e0e3811a826709fc09985d70ded021e58e802515bd011e0238087091504fe150813b1385046e67a8ce1006204c404cc7230131030639480c081331ca404c40c18d22000a04cc6a30005022647c85f2802b030400a80888027004c04c40038006046c2d14121800e048209ec483058900e60058038827326e435040c9819226ba09bc1f1027104ce3ef827f142904b62fc88ef105d04ae5eb89a9129e185a001c0030689002e0058032800712cc0018510814b02944d94007800e26ca092c003036d048e001817e824319644d9411b800614e208ac1151365046639f89b2822f203c4d94113800627ea088c4271365043e40589b2820f000c1e940fb80060c7a07cc003083d03de001842081e7000c4c540f18d4a26ca077c63b136503ae001851881d32b3c4d940e790fa26ca072c0fb1365036e001842481b318844d940d380060af2062c4791365002600489b28187126c4d940b580060fa2058c8c1136502b64a089b28143250c4d9409f900e26ca042c8c3136502064bc89b280e725cc4d9406b8e9a229202fc033001626c40f986f880ab061c30f86d2809b26a430081b88007000c4d6402d80660a84016403b801600ca001c03b000626bc3bd89aa8077000c18887e0800726bc0fa83cb1272027c4d480330532002c05e803b1126252c001847d07560bb4035804d010200cc14c809f135207d405e83cb00760154001806b009a0eac23e84cd135e224c49c880b0eb615742c5807301621114410874504da04141fe853b01d603a451a887b00bd02064d884b702a210a41bb86530116153c04081b50b3202842bd8419010a267c39c406b8016) (ReplayFast.packedGroup 6 0x32c6998d451596002c60a8bd705fe26bc0008c5319ea173c14a81330f2e27d457f8c290f86359400e8acb0002314c55e8a7911c60542010c033001606644d68037000626c41a6865d1356173c018829519ea175c67089af0002314c614814906f61bdc60a82c11aca366c4d88da709be0082018c0330022003c00682b3110900860058c1518521f0c4fa8aff01bd000e01989af00020664008800f04c2003405e80490532001c03c8285056626a45eb805b00fa07dc02980771b4e0f442bd84f7000600cc0cc8079017a0c2401f84e302e225843ad80e680071dec06d806d17860d3401e8d99006626bc0008c530016305417f8025058620dc4fa8aff05d233d44d580791aca012414c8c2919c200c42eb89610eb61dec2e48a870e4628b429a804f10ba2a6c01080f707662c340a9800280db139c47c874480b701e402480c30252029201bc033006e0c3c46f40538092001c03c806f00f601da01bc0331356014c4d489ad017a26bc01b85811096021c0d68033001a26ac0428199017a0a6403e807300ea023c0fb8092806f26b400689ab00a6016c4d78085018e020c01989ab00b6031c4d788ab00020adc02989a9033200440078261135a001c507808f03ee1b544118da7006e02d412a87850ec601b201bc9ab135a06b401989af0002314c0058c1500a62f5c17f8a6713ea2bfc1748c290f86001c4d588ab00b60adc0cc89a9011e00240078011141e02f401b82b5055226b414c8073121a11244888473010200fc4e4832908ca038412c821304120e743938327072611ba040c9af0002314c6b28cf5135633842eb86e10ef6093c543882b0f5629e44d88d9b0101024e01989ab1156000414c80070ef6071404e84dc810f00cc4d589af115600040cc8299000e0c4426e81ad085e01f403980750c0207dc58340858092001c50683bb021226c2041c033135e000462989ab1156359413089a919ea002c60a8bd705fe066405e88b700920a640038311061227fc67085d7035a299c03e807300ea27d417481f715fe1b54543824f1b4e13743b1825513d205b459c8b4d015a04ac4d88d9b0103217426f80f480db0594079405b8066066405e89af00020a12029c9ad010200cc02d82b3017a0eac18780530906040412c806d015d02064d5806d806626bc03881ac802700cc00080bd030a141c05f801303e200ac4d580e9006601d403980010cb626a405e80490532001c28185bb13d226843018185160d00ae019802b06cd01ae4d584750f35019e30782510c26024a032c033017a0ad4142405583ee01f2024c9af010226b2022c3b30d5a054c04a403b9362051c4d14001800226c403389ac804302ac09781748003020c4d6808100ca045c44982fb0b5216ac52288af0ef6223c30a8021035a0eec01d814708c226a406c806d00660a8403289ad0102045c30a889305f603342d585a901b2000418d831d008a02da000c021028e02e44d480550e620214019802100ca26b4040811711260bec1dd82a1017226a402a80cd034e000401989ad018a0204032811711260bec05c82a1004226a402a85ab0b52036452288af04ca094404d89e5009212ec55980910c620f840cd83ad05e900064dc800100d6094433a82f502b60c02042c6d303d6050c3a6856f016e07940008ab305ea066c4dc406d99c201b45e1861f018a001c3988063010e02ec270875d088a1ed43db866480db00cc5eb8c1505fe2ce430587df00b22d344d48af102ce00cc5eb8c150d1e0bfc59c860b0fbe1b8c3408d9b116e137c6d38d65135234cc0038063010a021c27681d50132291a024c03300920eec03289ad0102045c150815f05f616b4379856904b2019c03640b980ca26b404081170c2a019c019808d0776051c1508461069e02e453084bb01a502e601980b90e41034e069800700c5045e4d58a46822b00cc25f829e80430b24041800700ca26b404080670152224c05889b107a20bec1888778803b008400e89b105a213d2089c0330332191a088c02b05bd014654d805c804f009c0284067804e019a067c027019d01be013806e814b009c0524007804e001a071c02701c5037e01380de80e3009c038410f804e049a07ac02701e9042601384051365041e013827881f7009c35e40f9804e068a07bc0270ec903ce013812081e3009c29140ef804e0452075c027023a26ca074c0270231039e013811681cb009c08840db804e043a06cc0270489034e01380f0818f009c21e89b2818b009c07740c3804e063205fc02701d102ee01380e6816b009c07240b3804e1f3203ec02700f902c601380d8815b009c2ae89b28153009c2c440a1804e0312004c0270011027e01380c28117009c0584087804e02b2042c0270141020e01384708103009c04f407b804e021203cc027141101de013863680eb009c0404073804e01ca032c0270681018e0138500808326ac03b83a50f9d009e01389a90dae00ca01ec03d0082031a030c0a7130901762b889ac80b32aac4d24027804e016401981990022003c0fa8a0e80b300cc1e58027053207d402c8287032e02d202cc0fb004f26b40138337135604244d680c714c60162001caf70e6605ec001405980c2009c19b89ab08fa1c1402e805880c3009c19b89ab08fa01744d7802711260fbc383805880bb0f2c4d783110382206c0cc80ea80b3))) (q (ReplayFast.packedGroup 6 0xcc4d7800118a633840058c15000a2f5c347837b05fe26b44498d65116e01240128c2914ce27d457f86810012016c059878101d61dd46d3864d0a622ce40ae8b4d1786055c33589a106be221c4e084c3043207f46cc88f7118a129402e8db5020e046c07c83b30f7222b40ce8cf713b20c2a004c0331852002c60a89ad000a299c3e18bd7135e00046298893000602f40248299004a26c4004866f14f230f4495825d001a0244046821d0412088c307828b056a016406a80d101ae0614230807f035604540728259006a0e6413981de801b26c44d7800118a630a40058c15135a001453387c3001229e40c48ce117ae1a3c1bd82ff13ea2bfc3408011006626bc0008c531852002c60a89ad000a299c3e1800914f2009433789b117ae0bfc4fa8aff0092001c5a68b2f030a11840138bc307a2008c4d7889319c201242748d330c9a2cac006822880230044019800b182a00946148a670f8626bc0008c530cde2f5c4498049000e01640c28461004e0f44274864d016220ec2dc80e4802335143f480111a6605ca008cd65018100264d7800118a633840058c15000a2f5c347837b05fe299c4fa8aff0d0227040048853001e00446b280c1001633844d7800118a630540028bd705fe299c4fa8aff002a34cc52540158066002404b8103003226c44d789ad1126338400180bd02fe067405089ab19ee0eac07f885d01fa34cc15482b515b2342c68689ed13de0cfc1a184bd08c2017c54040118a4e148454e885c801f33846998a4a801300240c2400d987a30fc377882b0bce1bd42bc88fd11e900264d7800118a6002c60a800517ae0bfc53389f515fe26c4004800f136226bc0008c53001630540028bd705fe26b453389f515fe00240068011006600144d480bd053207dc01489ad035a351402489af11260bec3bd800118a633840058c1517ae1a3c1bd82ff14ce27d457f8d65002a012406489af19c2366c4d8800118a6002c60a8bd70d1e0dec34087b91b4e137c08d4015888a1d3c04f81610a8a220430e8d3301c500464d7804901921dec670800118a6002c60a8bd705fe299c4fa8aff1b3626c4347837b0d02001c03180a909760f4401680110f72369c26f811a8023001c05483d10092018c25d8893088a1d7401d400f93560eac02b803313560a640218461028e06ac1768874801b00cc021816280132b2c5208d9b135e00046298ce1001630540028bd70d1e0dec4d68d650d02270400686ef10562b5c00881ad1a8a155c3918009001e33d442e8a9b02ea0ecc06785e11a9234cc56c4011801a33844e089af0002314c0058c15000a2f5c347837b0d0209645658065148226b44498d65009226ac67b83ab10ba00444d582e113620c4403583bb08fa13a422e80408023193454d8d3315b206741d98d9b00a21c8c4d888930316178423086ab1a922a1425d8d450eba20ec36e400f935e224c3bd8805009203245eb800118a6002c01287c7001e26bc3bd8aad0cc5003e1348bc30c7a15e2006cce1138226bc0008c53001630540028bd70d1e0dec34089b1086a29046cd8d65001a1dec67b885d1b4e03d2006c03319c227044d7800118a6002c60a800517ae1a3c1bd86811482366c4d68d65000622dc6148b4d001a26b44d78ce113820004629800b182a00145eb868f06f61a045658a411aca06b46a28557018234cc0be400d935633dc42e805115361c8c0068b3902d61ab40e68477033a0ecc6998b27031500360588049135e224c32689b1086a09645208d9b1aca369c2b483bb0aaa03dc01985b900920df441d837f002a019c132851513d100264d681ad159629046b28ce1098618b40bf83b3019e35142f08d491a662b62002c033135e000432d4003806602f40cc8003056626bc000828480070044007800d0af600cc0018199017a26bc000800501da0a12002c033135e0004629800b182a2f5c17f800307fa007400281031482042c0828199135a02f45a6896d13e6063c57f803d006626b400183fd020629044d7800b182a2f5c347801d19c20004629837b000a0bfc0cc80bd169a25b40c78aff0d0230a44f987c305320a1c0fb89a9051204141308049000e150c56b8a79138200841878cf510ba014454d80310f6e1ec4004817f109a021a01ec89b006635940058c1517ae1a3c670800118a60dec3408c290f86066414c80bd050e07dc4d482890ef6224c130830f19ea2a1c01e8a871aca002c60a8bd70d1e0004629837b0d02224c4d48049000e1f7456b8a7910ba014454d8037026200fc4d48049000e180402686d912061ed41278073019100fe12f803f0092001c03a80730182093c02986d502de158a01fc0f1018100f601e830f19ea00046298ce1105629e442e8030807b00f403484450ab629e43ad874f1b4e097c42e89b11b36180443d843501de03da01ec00118a62f5c4d48ce1001630a45e180310b92013c42e40378fba001c050807500e6093c36c86d50c021fca018c0331aca06640008299017a0a1c0fb877b11260124003803100f2296c3d580771b4e23346cc80f4806300cc3bd819913620d3423084450eba2a12004ca3d1aca012400387b7019200244ff8073049e1b54060816f00a500860198199017a226a00ec033033214b4076801d000226ba00ec033017a0a12001c033033226b401b800313620d3401082ad0226) (q (ReplayFast.packedGroup 5 0x415d4003935e00cc00080bd0ace00cc001801b003e002402484bb000e07dc0068ce11852002c60a89870b7e0004629837b00c601c45eb82ff0f2a2bfc340800f1356175c67a8a871aca00942e788370f8629e442e8a9b00a21dec13689ad1a66224c21d819d07660ed40028b2708661ab456f85c91786052c3ae875b10da2a12007c0070092002425d81f700c607cc0f8802a801b000439640098066000c00889ad017a00241e883bb142e00344d840098066004c4d68001000609b4024800b0532001c00789b1001226a400a80010e590056449875b0ef6036c4a9802f03ee037403a8073002a028c298844500a6093c2bf86d4802b00cc0a0818509e5003e0198003002205140a7841b026e26a400a800f08be100c1fc803903322432007c033135a01e4009800304da02f4024800b0532001c449877b01b6254c12b81f701ba1b5403b800f011601ec051853115450056001801f00361aaa009c003003e006c3558033000600444d680bd00260f440068a16802726ac23e80db002500360cc800c802700cc14c800b008d0046019800b053207cc0468952801b00cc03c80490532001c03b80550165002601980bd03220acc1424003800626bc000872c800b369c07d4003806626bc00289ad000602f4004800d1362003c01989b1017a26bc0008c5319c2002c60a8bd70d1e0dec17f8d651852061428382df0d660044230814700ca005c1e28cf508a234cc053879d0b9e11ac01d86f7052a043410587c313ea28cc61e86b714f21ad421d8177033a0302007c03300020f6c0c28461002e0f14030400d935a26bc0048003169a0034019882b0dde1d6c03c8893000202f40248007030a17dc16f801100ee005c4d583d1062202240e4400d806626bc0008c5319c2002c60a800517ae1a3c1bd82ff13e627d457f868118521f0c0048003135a02f445b8a791382004c0078011135633d43bd885d00ba00542738b3902d61ab4219800d1aca369c0874015806600041ed8163030a0f14044804a802726bc0008c531852002c60a800513e61f0c53c8bd705fe27d457f89ad0012000c6cc8015002233844e089af0002314c0058c150d1e0dec34088931aca009461489ab19ea1dec2eb84e710ba2a6c5e1805d00262cbc391813115be011200ac0331b3226bc0008c53001630540028bd705fe27cc4fa8aff19c230a43e18a7913821a3c1bd8681135a1d6c00489a91126359405e88b70532009459c816b0d5a130c252805d0e4600340ce83b3012a00540018010802b26ac67a81530ef6175c2f485e105462f0c0c285f7088a0a243eb8036802300040c28110801b338469986448013) (ReplayFast.packedGroup 0 0x4d780030066))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x44000002000008000004000000004000880049000000820200080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x44000002000008000004000000004000880049000000820200080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x44000002000008000004000000004000880049000000820200080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 45, 53, 59, 84, 87, 90, 103, 107, 122, 158, 183, 205, 230, 234] 0x44000002000008000004000000004000880049000000820200080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j14.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j6.mp hpred)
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
