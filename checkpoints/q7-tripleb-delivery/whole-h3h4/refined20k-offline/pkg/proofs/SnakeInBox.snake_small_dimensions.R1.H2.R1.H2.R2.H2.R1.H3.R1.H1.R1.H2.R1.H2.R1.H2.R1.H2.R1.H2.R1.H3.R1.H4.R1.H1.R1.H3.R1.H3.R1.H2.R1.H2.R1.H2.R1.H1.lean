import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fa2f45689d)) (.fork (leaf 0xce19431843) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1e23bc678af)) (.fork (leaf 0x1b22844c889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xfa1d42a835) (leaf 0x106e0640a))) (.fork (.fork (leaf 0xc214426811) (leaf 0xda1ac2684b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x19a32c6288d)) (.fork (leaf 0xda1ac2582b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1c22844f891) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ba36c6685d)) (.fork (leaf 0x13e2444788b) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x11b806)) (leaf 0x1722dc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ca334648c5)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12781e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1b235c4c859)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1622b454831) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1c2344678cd)) (.fork (leaf 0x1de1bc3382f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xda14426845) (leaf 0x19222424809)) (.fork (leaf 0x1622a453889) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1da39471865)) (.fork (leaf 0x16a2744a893) (leaf 0x13c848))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xc758730c)) (leaf 0x1822e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1ca1d432863) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be3646b857)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x2023f44087d)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1de3446784f)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x72064)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1be36c6789f)) (.fork (leaf 0x1a224446889) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xc05792f0)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1a232462889)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1be36c6585b)) (.fork (leaf 0x11e23445883) (leaf 0x11762726c))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x1ee3cc6b8d3)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ae35469853)) (.fork (leaf 0xf21d439865) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xde1ac1782b)) (.fork (leaf 0x1762bc558a3) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x1e23a472869)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xcf597242)) (leaf 0x1f62ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 4 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 8 7 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe61ac33863) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1762744d893) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1ea35462895)) (.fork (leaf 0xf21dc33837) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb615429843) (leaf 0xee1cc2b853)) (.fork (leaf 0x1de2bc5382f) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb212422809) (leaf 0x85)) (.fork (leaf 0x1c629451883) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1fa3746a89d)) (.fork (leaf 0x15e27c4780f) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xbc5712e0)) (leaf 0x16e29c4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ae33c648c7)) (.fork (leaf 0xde1a433827) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1b23544c859)) (.fork (leaf 0x18628c41803) (leaf 0x114621440))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1ba354668c5)) (.fork (leaf 0x16e2d459893) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c2344668c9)) (.fork (leaf 0x1e61dc39863) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xba16c0e81b)) (.fork (leaf 0x1d22e454889) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xcb58f240)) (leaf 0x17e2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1c631c61883)) (.fork (leaf 0x1ca1a432845) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1e638c698b3)) (.fork (leaf 0x17a2744d81d) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee35c4b857)) (.fork (leaf 0x102a03) (leaf 0x134838))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x17a2d44e895)) (.fork (leaf 0x1822c4578a9) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1de33c4784f)) (.fork (leaf 0xde1ac3382f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x2023846c8a1)) (.fork (leaf 0x1a625449883) (leaf 0x128649276))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xc3d802fe)) (leaf 0x1822e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b633c668cb)) (.fork (leaf 0x1d21c434867) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x103145) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x14227c4e891) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19a2744688b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xb355f2bc)) (leaf 0x1762cc49833)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b635c69893)) (.fork (leaf 0x1ea1d439865) (leaf 0x131832))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1722dc1c837)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13225c4a889) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xd2d9e33a)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [93, 73, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1822fc5b8af)) (.fork (leaf 0xd619431823) (leaf 0x124898))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x2023c4748b1)) (.fork (leaf 0x13e2744d88b) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1ea1d42a835) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xb215c2a853)) (.fork (leaf 0x1de2c45782f) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x12b826))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1422744c821) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1c23746689d)) (.fork (leaf 0x15e27c4788b) (leaf 0x139842))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xb956b236)) (leaf 0x16e2cc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1aa33462845)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f23646a8c9)) (.fork (leaf 0x14622c41803) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1622b448831) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1c2344678c9)) (.fork (leaf 0x1021c436869) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x13a2540e815)) (.fork (leaf 0x1722a452889) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1da39452865)) (.fork (leaf 0x1aa2744c895) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x120890)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 2 5 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xda1a432825) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13e6754e8)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b235c4b857)) (.fork (leaf 0x106a0b) (leaf 0x10de14266))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1da3345688d)) (.fork (leaf 0x1822c4578ad) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1de37c678cb)) (.fork (leaf 0xe21bc3582f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x610a212422843084)) (.fork (leaf 0x16a2b4548a5) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x340580a012223846010) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x11e88c)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1d234464889)) (.fork (leaf 0xf21a433865) (leaf 0x129822))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1b634c4d85b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xb155b2b4)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1d439855) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x7a0ec1a833)) (.fork (leaf 0x10d1ab) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1d239464869)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1be17c2d857) (leaf 0xd159b244)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 103 [101, 111, 119] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(bitC h 20 1 0 (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 111] (by decide)),(inc h 9 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x17e2dc5789f)) (.fork (leaf 0xe619c31843) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xee1cc33837) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xde1ac33863)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a233c6388f)) (.fork (leaf 0xfa1b435865) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xd216424809) (leaf 0x5702e)) (.fork (leaf 0x1c62ac51883) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1c237c6b89f)) (.fork (leaf 0x16224447889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x11d80a)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610f) (leaf 0x19231c62889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14227c4b88f) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f63746d89b)) (.fork (leaf 0x19224444809) (leaf 0x115623444))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x1a233c668cb)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x7e0dc17827)) (.fork (leaf 0x15e2b45588b) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16e2644b893) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xcd593242)) (leaf 0x1f62fc5d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 2 (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1aa334628c3)) (.fork (leaf 0xda19422825) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1422744a81d) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x110619430))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1be35c4f897)) (.fork (leaf 0x1e22c457891) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xde1ac2782f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x18620c21803)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1e639471863)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x11f88e)) (leaf 0x1f22e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1b63346588b)) (.fork (leaf 0xe21a432849) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1822844f899) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x19a2b44888d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xb5563234)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e636c698c3)) (.fork (leaf 0xf21d432835) (leaf 0x105e04406))) (.fork (.fork (leaf 0xe214427811) (leaf 0xbe15c27847)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1da3946686d)) (.fork (leaf 0x1422644a889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xd4da2246)) (leaf 0x1822f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 1 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1822fc5d8af)) (.fork (leaf 0xe61ac32863) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1de33c5786f)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1aa34c62855)) (.fork (leaf 0x1ea1d432855) (leaf 0x10760740c))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0xde1ac2784b)) (.fork (leaf 0x1de2c4578a7) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1a23346284d)) (.fork (leaf 0xd618c2582b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x10ea1b)) (.fork (leaf 0x1822844f821) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1c23746a8cd)) (.fork (leaf 0x19e27c4888f) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xb8569236)) (leaf 0x1722dc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1ca354648c5)) (.fork (leaf 0x390360680ca18822024) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1c23646a899)) (.fork (leaf 0x20220438861) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1822c456831) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1a233c66891)) (.fork (leaf 0x108a0f) (leaf 0x12f82e))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x7a0d40e815)) (.fork (leaf 0x1d22a453889) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ca38c62865)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12be50278))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xc8589310)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 2 3 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2023045c8a1)) (.fork (leaf 0xea1b434865) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ee3cc59873)) (.fork (leaf 0x17627c4d81b) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b235c63857)) (.fork (leaf 0x1ee1dc33857) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1de33c658c7)) (.fork (leaf 0xe21bc35867) (leaf 0x12d82a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x79072)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1a228448889) (leaf 0x126645274))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xc157b2f4)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d232462889)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23dc798b7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1be36c4d85b)) (.fork (leaf 0x13623c45883) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x1ea3cc728e3)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xf21d439835) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x17e2bc1f82f)) (.fork (leaf 0x1762bc5582b) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x122894)) (leaf 0x1f62ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [23, 31, 87, 95] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17e2ec5789f)) (.fork (leaf 0xd619c31823) (leaf 0x12581a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1762744d88b) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1dc39867) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb615429813) (leaf 0xd219c32863)) (.fork (leaf 0x1de2fc5782f) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1a233c6584f)) (.fork (leaf 0xe21b435865) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb214424809) (leaf 0x87)) (.fork (leaf 0x16629c51883) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ba3344e85d)) (.fork (leaf 0x12223c46889) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xbd5732e4)) (leaf 0x1ee2dc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0xee19c31827) (leaf 0x1288a0))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14227c4d88f) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ba36c6985b)) (.fork (leaf 0x13224444809) (leaf 0x114e22442))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1762d4598a3) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1a233464851)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1422741081d)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x10e195) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x121812)) (leaf 0x17e2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x19a324628c3)) (.fork (leaf 0xea1b432845) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1e638c59873)) (.fork (leaf 0x17a2844e895) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021f43685d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1ea3545a895)) (.fork (leaf 0x1622bc54831) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfe1bc3584f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x12620c09803)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1e6394718c3)) (.fork (leaf 0x16626c49883) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xc4d82302)) (leaf 0x1f22e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x19e3346584b)) (.fork (leaf 0x1d21a433849) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xae12423843) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1c22844f89d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1c23746d8cd)) (.fork (leaf 0x15a2744888d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xb4561234)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e635c69893)) (.fork (leaf 0x1ea1d439835) (leaf 0x105603262))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xda19426845)) (.fork (leaf 0x1da2c45688d) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1722644b889) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x123896)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 1 2 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1822fc5789f)) (.fork (leaf 0xe619431843) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1b23544a855)) (.fork (leaf 0xf21dc39857) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xea1cc2a853)) (.fork (leaf 0x1de2bc5388f) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023fc60881)) (.fork (leaf 0x14e29451883) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ba3546689d)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xba56d236)) (leaf 0x16e2cc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x19e324638c3)) (.fork (leaf 0xd219c31847) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f23646a899)) (.fork (leaf 0x14624c41803) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1c234467891)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xda17426845) (leaf 0xee15c1b817)) (.fork (leaf 0x1722c454889) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ca31452865)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xca58d240)) (leaf 0x17a2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 2 7 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1c631461883)) (.fork (leaf 0x1ca1d434865) (leaf 0x12689c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f63cc698b3)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13ee764ea)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee35c63897)) (.fork (leaf 0x1021e42c839) (leaf 0x10e615266))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1e22c4578ad) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1de33c6588f)) (.fork (leaf 0xfe1bc35867) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x640a813024043084)) (.fork (leaf 0x15a2a452825) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1be33c4f85f)) (.fork (leaf 0x13625449883) (leaf 0x13b846))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xc357f23c)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xd219c32829) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ee3cc5b877)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19a2444688b) (leaf 0x13783e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xb255d2b8)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1b635c698c3)) (.fork (leaf 0xea1cc32855) (leaf 0x103e00260))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17a2b4558a5) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1e23b4728cd)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xd1d9c336)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 123 [121, 91, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xe61ac31843) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1f63dc79873)) (.fork (leaf 0x1b627c4d893) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xee1cc2b837) (leaf 0x1338b6))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x2023c440871)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1de37c688cf)) (.fork (leaf 0x1da1b435865) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x6704e)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x14224446889) (leaf 0x125643274))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xbf57723a)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b232463889)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x19226444809) (leaf 0x1368bc))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1e62d4598a3) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xee19c1b827)) (.fork (leaf 0x1762b4558a3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e23a4728c9)) (.fork (leaf 0x16e27c4c897) (leaf 0x13e84c))) (.fork (.fork (leaf 0x10215d) (leaf 0xce595242)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(inc h 8 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ca1b432825) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x10813f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1422744681d) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021fc3783f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x14227c4e89b)) (.fork (leaf 0x1822c4568a9) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfe1bc3382f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1322240c809)) (.fork (leaf 0x16e2bc53827) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1d2394718a5)) (.fork (leaf 0x16a2644a893) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xc6d8623e)) (leaf 0x1f22e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d21e434865) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x14227c4c821) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x19a2744680d) (leaf 0x1388c0))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xb6565234)) (leaf 0x1722dc59837)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e636c69853)) (.fork (leaf 0xfa1d432855) (leaf 0x106605408))) (.fork (.fork (leaf 0xc214426849) (leaf 0xee19c2b847)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b22644a889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xd55a3246)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 1 6 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17a2b44e83d)) (.fork (leaf 0xce19431823) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1b22e44c889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ba35469855)) (.fork (leaf 0xea1942a835) (leaf 0x107607262))) (.fork (.fork (leaf 0xe214426811) (leaf 0xbe16c2784b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1a23346288d)) (.fork (leaf 0xde1ac2582b) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x14227c48821) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fa3746d89d)) (.fork (leaf 0x15e27c4888f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xb7d68236)) (leaf 0x1ee2e45b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x19a32462845)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x13a2544681d) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1c23646a8c9)) (.fork (leaf 0x2022043f861) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1da394568a5)) (.fork (leaf 0x1822c456891) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1e2344678cd)) (.fork (leaf 0xfe1bc2782f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xba1340e80d)) (.fork (leaf 0x1722a453889) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1aa2744a893) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xc7d8830e)) (leaf 0x1f22e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 2 2 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1ca19431825) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xee19c2b837) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x2023fc4087f)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1a233c4784f)) (.fork (leaf 0x10216d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x7506a)) (.fork (leaf 0x16a2b4528a3) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x16228448889) (leaf 0x125e44486))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xc0d7a2f2)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b232462889)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1f637c6d85b)) (.fork (leaf 0x13623445883) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x1f63cc6d8d3)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1b6354698c3)) (.fork (leaf 0xf21d439855) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1622bc1882f)) (.fork (leaf 0x1762bc5588b) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f23a4728c9)) (.fork (leaf 0x16e27c4b893) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x122814)) (leaf 0x1762ac4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 4 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xd619c31843) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee3d479873)) (.fork (leaf 0x1b62744d893) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1aa3144a855)) (.fork (leaf 0xf21dc2b837) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x20238440861)) (.fork (leaf 0x17e2bc4782f) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xd212422809) (leaf 0x7)) (.fork (leaf 0x15629c51883) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1fa3746689d)) (.fork (leaf 0x19e27c4780f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xbcd722e2)) (leaf 0x1ee2dc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1ae33c638c3)) (.fork (leaf 0xd219c23827) (leaf 0x128820))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14227c4d897) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1be3746d85b)) (.fork (leaf 0x10ea1b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x1da394668c5)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e2344668c9)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xcbd9031e)) (leaf 0x1f62fc5d8ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(conC h 6 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ca1a432825) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1e638c69873)) (.fork (leaf 0x1422744a88d) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x104a07) (leaf 0x1348b8))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1ba3544e895)) (.fork (leaf 0x1e22c4578a9) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1de1bc35867) (leaf 0x12e82c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x11620c05803)) (.fork (leaf 0x1ca2b452825) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1a625c49883) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xc4581300)) (leaf 0x1822e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x19e3346588b)) (.fork (leaf 0x1d21e434867) (leaf 0xeadce252))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1161f7)) (.fork (leaf 0x1822844f89d) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1c23746d8d5)) (.fork (leaf 0x19a2b44688b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x11a804)) (leaf 0x17a2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e635c698c3)) (.fork (leaf 0xea1cc2a835) (leaf 0x1318b2))) (.fork (.fork (leaf 0xe214427849) (leaf 0x20230440841)) (.fork (leaf 0x1622b45288d) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1422644b889) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x10aa13) (leaf 0x123816)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1c61ac32863) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x17627c4e89b) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b235462895)) (.fork (leaf 0xf21dc39867) (leaf 0x10960b264))) (.fork (.fork (leaf 0xae15429843) (leaf 0xba16c2a853)) (.fork (leaf 0x17e2bc5582f) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14227448821) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19e27c4788b) (leaf 0x1398c2))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xb9d6c236)) (leaf 0x16e2cc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ca33462845)) (.fork (leaf 0xee1a433863) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1b235464859)) (.fork (leaf 0x18622c41803) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1e22c456831) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1a233c64851)) (.fork (leaf 0x1021c436831) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xea1541a815)) (.fork (leaf 0x1d22a452889) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea39462865)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12d653278))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xc9d8c240)) (leaf 0x1f62f45d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 2 6 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x18e31461883)) (.fork (leaf 0x1ca1b434865) (leaf 0x12681c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f63cc71873)) (.fork (leaf 0x1422744d895) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ae34c63857)) (.fork (leaf 0x1021e43b839) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1622bc56891) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1be33c6584f)) (.fork (leaf 0xe21bc3382f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2402803004003004)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1fe37c6789f)) (.fork (leaf 0x12e25449883) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xc2d7e23c)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1d236464889)) (.fork (leaf 0xd219c32849) (leaf 0x1298a2))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1f636c6585b)) (.fork (leaf 0x15a2444688b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xb1d5c2b6)) (leaf 0x1e62dc59833)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e635469893)) (.fork (leaf 0xfa1d439835) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xea1cc1a833)) (.fork (leaf 0x17a2c4568ab) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1d239454869)) (.fork (leaf 0x16e27c4b817) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xd1d9c244)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [91, 121, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17e2dc5783f)) (.fork (leaf 0xe619c31823) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f63dc798d3)) (.fork (leaf 0x17627c4d893) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ee1dc39867) (leaf 0x133836))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xee1cc33863)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a233c6384f)) (.fork (leaf 0xda1ac3284d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x5b036)) (.fork (leaf 0x1c62cc51883) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1c237c6789f)) (.fork (leaf 0x1a224447889) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x11d88a)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1a232463889)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1be2844f897) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1f63746d85b)) (.fork (leaf 0x15226444809) (leaf 0x13683c))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1762d459833) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ae354698c3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x130830))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xde19c17827)) (.fork (leaf 0x15e2b45582b) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ae2644b893) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xcdd94242)) (leaf 0x1762cc5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ca1b432845) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x10613f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021fc3b83f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1622bc48831) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfe1bc3384f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x12222408809)) (.fork (leaf 0x16e2bc538a3) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1da3a4728e3)) (.fork (leaf 0x13a2644a893) (leaf 0x129e4c496))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xc658523e)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1b633c658c3)) (.fork (leaf 0x1d21c434865) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1c22844f899) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x138840))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xb5d64234)) (leaf 0x1722dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1e636c69893)) (.fork (leaf 0xf21d42a835) (leaf 0x106605262))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xde19c27847)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1da3945686d)) (.fork (leaf 0x1722644a889) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xd4da2342)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 34 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 1 5 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 10 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1822fc5d89f)) (.fork (leaf 0xd619431843) (leaf 0x124818))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x2023c4778e9)) (.fork (leaf 0x13e2744d893) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba3646a895)) (.fork (leaf 0x1ea1d432835) (leaf 0x1328b4))) (.fork (.fork (leaf 0x102151) (leaf 0x1a233c2884f)) (.fork (leaf 0x1622bc5382f) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1c22844f821) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1c23746a89d)) (.fork (leaf 0x19e2bc4888f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xb8d6a236)) (leaf 0x1ee2e45b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1ca354668c5)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1c23646a859)) (.fork (leaf 0x12622c41803) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1622bc568ab)) (.fork (leaf 0x1e22c456891) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1a233c66851)) (.fork (leaf 0x1021c43786d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xba1540e815)) (.fork (leaf 0x1622a452889) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ca38c52865)) (.fork (leaf 0x16a2744c895) (leaf 0x12c651278))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x120810)) (leaf 0x1f22e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 2 4 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x202304588a1)) (.fork (leaf 0xda1a432845) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee3646b857)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1622bc568a9) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x19e32c6388f)) (.fork (leaf 0xe21bc3584f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2102202402803004)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1be35c6789f)) (.fork (leaf 0x1a22c448889) (leaf 0x126645488))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x11e80c)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b234464889)) (.fork (leaf 0xe21a433865) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1b634c6585b)) (.fork (leaf 0x15626c45883) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xb0d5a2b2)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b635469893)) (.fork (leaf 0xfa1d439865) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x720dc1a833)) (.fork (leaf 0x3543a85d0ae1562884502a) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f23a472869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x133e604be))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xd0d9a244)) (leaf 0x1f62ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 33 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 85 [87, 81, 93, 69, 117, 21] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 9 3 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1c61ac33863) (leaf 0x12589a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1b62744d88b) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xee1cc33857) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xda1ac32863)) (.fork (leaf 0x1de2bc4782f) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1de344678c7)) (.fork (leaf 0xe21b43584d) (leaf 0x12c828))) (.fork (.fork (leaf 0xd214424809) (leaf 0x4e01c)) (.fork (leaf 0x1c629c51883) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1c237c6d89f)) (.fork (leaf 0x14224447889) (leaf 0x13a844))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xbdd742e6)) (leaf 0x3d85f0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1151c7)) (.fork (leaf 0xce18c23827) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ea3cc72875)) (.fork (leaf 0x17e2844f89b) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ba36c6585b)) (.fork (leaf 0x15224444809) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x1be35c678c7)) (.fork (leaf 0x1762d459893) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1a233448851)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1005f925e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xea1941a825)) (.fork (leaf 0x1762bc568ab) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13e2644b893) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x121892)) (leaf 0x17e2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(prev h 3 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ca1d436865) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e634c59873)) (.fork (leaf 0x1ba2844e895) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021f43683d) (leaf 0x110619268))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1822c457891) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfe1bc3582f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x14620c11803)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1e6394718a3)) (.fork (leaf 0x1a626c49883) (leaf 0x12964b494))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x11f80e)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b6334658c3)) (.fork (leaf 0x1d21a433829) (leaf 0x12a824))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2023e47b8b9)) (.fork (leaf 0x14227c4e821) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x19a2744888d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xb4d62234)) (leaf 0x17a2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e635c69853)) (.fork (leaf 0xf21d432855) (leaf 0x105e04262))) (.fork (.fork (leaf 0xc214427811) (leaf 0xea1942a845)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1da394668ad)) (.fork (leaf 0x1b22644b889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xd45a1246)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 34 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 1 3 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe619431823) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x13e2744d81b) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ba3544a855)) (.fork (leaf 0xf21dc33857) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xae15429813) (leaf 0xbe16c2b853)) (.fork (leaf 0x15e29c4782f) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xa212422809) (leaf 0x5)) (.fork (leaf 0x16629451883) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1ba3546685d)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xbbd702de)) (leaf 0x1ee2dc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ae324638c3)) (.fork (leaf 0xd219c31827) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f23646a859)) (.fork (leaf 0x18624c41803) (leaf 0x11462126a))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x16e2d4598a3) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1a233c48851)) (.fork (leaf 0x1e61dc3a873) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1d22c454889) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1aa2744a815) (leaf 0x13d84a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xcad8e240)) (leaf 0x1f62f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x19631c61883)) (.fork (leaf 0xd219422825) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f63cc59873)) (.fork (leaf 0x17a2744d895) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ae31c4b857)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1de33c5788f)) (.fork (leaf 0x1622bc56831) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x19e32c4784f)) (.fork (leaf 0xde1ac3384f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x116a2b)) (.fork (leaf 0x16625449883) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xc357f2fc)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x19e334658c3)) (.fork (leaf 0x1d21a433865) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x14227c4e899) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1f636c4d85b)) (.fork (leaf 0x15a2744688b) (leaf 0x1378be))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xb2d5e2ba)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xea1cc32835) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xee1cc1b833)) (.fork (leaf 0x15a2ac5288d) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x105139) (leaf 0x1e23b4728ad)) (.fork (leaf 0x10d197) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xd259d338)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 27 0 2 (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xe61ac31823) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x17627c4d88b) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe1dc33857) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x2023e440879)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1de3446788f)) (.fork (leaf 0xfa1b43584d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x6a054)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16224446889) (leaf 0x125643484))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xbfd782ee)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1d232463889)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1be27c4d897) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1be36c6985b)) (.fork (leaf 0x1922a444809) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x1ea3cc6a8d3)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ae35469893)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1762b45588b) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1ae27c4c897) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xced96242)) (leaf 0x1f62ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 8 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ca19422825) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ba2f45089d) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1b235c64859)) (.fork (leaf 0x1021fc2f83f) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1a233c668c9)) (.fork (leaf 0xde19c2782f) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x15222414809)) (.fork (leaf 0x15229c52889) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1da394718c5)) (.fork (leaf 0x1aa2644a893) (leaf 0x12a64d498))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xc758723e)) (leaf 0x1822e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1b633c6584b)) (.fork (leaf 0xda1ac3182b) (leaf 0xed5d33a4))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1822844f891) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19a2b44680d) (leaf 0x11de34270))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xb6d66234)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e634c49853)) (.fork (leaf 0xfa1d432835) (leaf 0x106e06262))) (.fork (.fork (leaf 0xe214426849) (leaf 0xba16c2684b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1da3345686d)) (.fork (leaf 0x1722844c889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xd55a3344)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 1 7 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [121, 73, 41] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 10 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa52217c579118a2232216c64b152d108e49b893b052910863278a968837146428d879c86471474269432189a60c8c190828e8817102c4dc8aa088330f1c54b440f91722a72206c31506220a3a176c2e705da0a4a1fccf4d1eb90b5616a8d9487ef0b546c943f585aa36421f9c2d51b1d0f8e16a8d8c85570aac65143dd855632821edc2ab193d0f661558c9c87a30aac64d410f821e32521e4c10f19250ece0878c908753043c64743a5821e323215ac2b518e90e8e15a8c72873f0ad46384399856a31ba1cbc2b518d90e3e0058c6487170b146084387858a303a1c1c2c518190d8e1628c0a86bf0adc601435d82822fb21adc14117d50af615e8bda86af0af45ec42bf857e2f32163c2bf17950ace5de82c705662eba1aac2c717550d4e54a885486632a542f6432f95221742088ca9302210256549809480ab2a4c02a40539526014a195ca590b9a1de2193c3bf07590c1e54c8723165e1c82182c62315061fa2020ca970082031a181c31d051d0c0654e84af05ff0a1416c42fd8e4e1aa437f42db8cfe1a04558407380e60a3a16acd890002362a0a4c14915310b3614c88fd00ee01ba161c6ff164a1bf215dcbe317ca021215ccbf317ea024e2f5809315350ad6634829d18d5043e6448c8b021b043435e810f153504360868a98856332cc66142af994a329c156c1330db62a62155cc97054232620a1cc5518a630ac56a8c2c8017002c6208c5080170b340a182c518260adc60282c317e20af45f082af055a0ac415a82b90556002c7ad8f5916e1002e0058b7e85570aac5c642b985722e5a15ac2b517490ac61588bb4855b0ab45e242af85762f4a0a1c2c5056e050415e82bf184e30a460b8c111802300c5fa8bed17b62f3416a82b3055e2eb45d78ba9173a050c5cd42d5977a19745dc42cd858a0adc0a08c3d187e30ac61682cb184630446018beb17c62b245f242cb985a30ac60a8ad3182d0b1e1638b99052e2e6a163c2af17390b16603829f18110ade0a082c317dd050616282c7056e0acc1578bbf17822ee45d68baf17522e740a08b9a858f0afc5e742c5857a2f72161c2c3057e0aec5e842c3857a2f7a15fcbc700062f2215ecbd505322f5a15dc2ad056e2f0a156c2b1055a2eca158c2b505622e8a15ac2b9056a2e5215cc2b905763d647ab8b6e8577002c5be42b985562e2a15bc2ad05662ec2156c2b1055a2e82158c2b505622e4a15ac2b5056e3d5c7aa8b6c856f002c5bd42b585562e22159c2ad055e2e7a156c2b1055a2e42158c2b105663d547a98b6a8567002c5bc42b185562e1a157c2ad171e0abc1588f511e9e2d9a158c00b16e90abe1558b82855b0ab41578f531ea22da2157c00b16ed0ab65c282ab95262e02005ca8f16e500260048b2300150aa60048b2100150a9e0048b1f00150a960048b1d00150a8e0048b130015001e0048af3001500160028ac1000d0a860028abf000d0a7e0028abd000d000e0028abb000d00060008ab900050a760008ab700050a660008ab500050a5e0008ab300050a5654a8a9115590a4e5498a8f15550a465488a9515510a3e5478a93154d0a360058a8d00110a2e53b800a851329d4005427b940e002a13bc869000d09ce433800684e32194003426f90c6001a12ec861000d096642f800684ab216c003425390b2001a128c8310005093e4158002849b1b44003424b8d9e001a124c6cd000d091e3658006848b1b2400342438d8e001a120c6c5000d08fe3618006847b1b04003423b8d7e001a11cc69b0005088634b800283eb1a5400141f18d1e000a0f7c68d000507b6301800683cf180400341e38bfe001a0efc5fb000d07762fc8006838717dc00341b78bea001a0d8c5f3000d06be2f88006835b16d4001419d8b62000a0c9c5af0005060e2d580028303169c003417f8b4a001a0bec5a3000d05d62ce800682e7166400341478b2e001a0a2c595000d050e2b1800282831584001413f800e157c002413d800e1574002413b800e156c0024129800e15640024127800e155c0024125800e155400241238006154400041218006153c000411f80061534000411d8006152c000411b8006152400041198006151c00041178a7e002208ac53d001103fe29d800881e314dc00440ef8a6a0022076c52b001103ae265800881d3132400440e7898e0022072c3f90011038e1fb800881b70fd400440d98532001206ac2930009034e1488004819f0a3c00240cd851a0012064c28b0009031614480048187094400040ad849e0002055c24d000102a61258008814f091400440a584860022051c2410011028611f8008813f049c002409d824a001204dc1230009026609080048117047c0024089823a0012043c1190009020e08b800480f703c4000407381de0002036c0ed000101ae074800080d302ac002406781520012032c0a70009018e052800480c3028c002405f8142001202ec09f0009016e04e80048097026c002404780d60002022c0650009010e031800480670184002403180be0012017c05d000900b60178000805700ac000402980520002013c027000100960028025000d008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xe8c64283c907ba32bc65f8cd519d2340468a8d2b1a820e3c15a8c87021e0aac6588cc319b233b46828d191a5e351454c820f046a045c2a789ad099a0f941ef8df11d2600ac792848d00520eb47398e9d006e00ec01c85b3153200ac54b85b50a7e200c10782351ade3d1410688011e7e356c3fd8d7d1d0e351c79a8e5d0ac237740228e071b9e010c013801f1b82158c2588eff029a3b1c77484870916105c1fe844f01de3aac5508eb51dae1284423884b054a38d46cb83411e1614240c38f1f1a6214322dbca9d09720b7a266ca970a7e20043fd860d0c9a19d4266450d9a6e14322dac99512fe0eb22d9ca97099215744ca83ac8b6314bc2ae854f0a7d16be279816909b116b630c88710c92222c0ee84448b5713cc26c45a786862bdc1a2450d8abe355c6a98d6b1ad235e46bb8d871b0a0b541fb8da91b4a36f46dc8dcd1b96376c6a78dd91bda35946f48d4b1c0635d46ff8d611c32360c70a8d7307ea38c46c08da11c8a0fcc6da8e591b3a37247378db31bae3a046e38de51d1e37546fd8e9b1bc238447538df71c5a3acc7068e411d8638a472a8ed31c7a39ac7718e511cfa3bc47338e8d1dfa39e474c8f071d163a947888e971d623a8c75f8eaf1d9e3aec76f8ecb1dda3b6c77d8eeb1e0a3be47878f031e363c347918f170a19169614a844510de20d444645a3953212e40a545a18e521cb4558459f9dae11bc76c459d9e3a141478f459b940a121a2ccc8bd165e22ea2cbc899114e222a2bec16909bd158e4448b59110d157e79682a71e5d156e43b88f9106a20ca2aaca990e361bac38c44cd954a21c44d085950b0215ac2c7810d153212c40a64339899a2a5a158c23b047a1bda145c58f0ad9062e3b7876d0521062647a8554830b06141f28a9c830b024c01b8a97010a00e4021803b0056009c01489ad030a25fc26488710c1a14fc32687fb100620042a78675041a083c552816302e22a6c40f86610b1e2a642ca856b021a05342588aa2830b26b40498037152e00ec0158029030a163c2b6857d104616020c2caa30086336c0158ca50066314c1c782b5005230540138bb705660afc15e835d06be0e2c6118037185630e454b82bb17d22ffc1c38c1f186a313c63083a3190e043c1558cb100762ea41aa8bbb058e0d5c5f38bfb0706306c6188c4b18ba0e7c64282b119660f241ee8caf197e33646768c41188a31641cc8c8307660f6c6568cbb19aa33a468282b917ee0d8c60c8c2f1886315c1cb8c7f07520f646558cb719a233946808d19198e332c6708cfd1a2a34bc006801b0072062408b8f45153239cc4d68e931e6a024c04285611bba0114703801f1b82373c2ad8d47045608b411a8d7b1536346c04a8d6f1a52025c6a280191aae128c565855f1e3a3a1c29f87fd100620042a78d071ab6083479f8aa51e26343c6b5818b02e206146928d7918ee33cc6988d411b0e31ec67b8d3b1aa60b541d28d0b1a9e35a41e88d211aca35dc6548d371aea361465a8d4b1b060fdc6648d6107ea36ac66f8d731b4e33d46c08dbf1a120fcc6e68d1f1b46376c69a8dbb1bda35246e58d5f1bb235c46f48d7f1c0a0f8c70c8d9f1b6e37246eb8de51c0238547188ec7091a12c477f814d021a12f42a887971c920a2c536834f07be2c3c7978f251cba3a7470e83ad1c560f0419c8e471c6a3ba4243848b1cb2390420b844f07fa39bc72a8eab1dae3ad42508e811cd60a947478e7d1e163a6c7468ea71d323acc7528ec31d623b4c75f8ee31d9e3bc476f85628b2b230c4f8888a8b03198459e86628afb2a5c042820f100614fc4ca8359075915b640a860b0cc115ae54d85510f2e0a2c2b3ca69156115963b487670521158e77e8eed1e0e3bec7888f051e323c3c7918f150a1b3cac790850c8ac33bd44ff8ef68a7f14fc54b455f932a0d641d6455b952e15744ca83590759062654b8085031213242ad855d952e1fcc30586468ab726542accb0f0759155e30986468a8b05ec105452f92fe14ba266c53d0a8a1fcc266455591e60a420a8c151153114ae445852b0a6d154654d87a1169a1e622a7c80302de08322a6c9f713fe2a8420284888a97078c12282948a931c645a3871a8a8f23044618ab08a8b2a5c1078543900614fe3238b3d0c8914f64ca897f075d06261058189041d11fe401847e8a7714dc35186a905220a5443b8835111114de37c8b470ded14d65318a67156114ce42988b2891b27fc2468b19091114be4ca8313075914b654e88b516b222ca264ca970fe61322295c245088912364fb89ff091a2a82293c6f7111609242224515908e294c4e8451396861446352829110de20ec444450d9e663ca479d8f3109f33d0c79c8f4b1e823d241fc44f191f61da430985b889d7117c57e846089cf27dc55044e591f20a42170ca9d05c22bec16e42e185c22a72270c7651549133e153852e81f703ec3598aa0899b132454b83af0c16265432344cb90de20e444444c9952e25fc30c8646891b0ff42464449953a0a542228851117502665508441089202642358292898f2a6408584b10291131625884b30e3112f654d8a6b0f2d121614e875d0d461a72241ca591475120654b821d00ea032a23fc163042911f61bf837b0525052e0a58a9888f729ec52889fd150d11e63df844488a72a945208b631479113654b8081043a032a222c8c5117e) (ReplayFast.packedGroup 6 0x38d472f8d310572143231cc4bf05bd077e0d781df15321544086814d09622a8a316c563052a2104550852b0b6712c455145a3953209b454d803700522a5c01d803900561fcc3b2881107ca2c3c2da85d30ce619d42d980950bfe2a8c5328a690962121c295840b15421aac37b89d70e7e168a2d9ca970b6620441f8860b1532000c54e8b0f08fe16d414a856310822a8455184b10a5516ce58785b28bff2a6c158824b0f3d17be36e85ed8d4a1a72295c52b154516c632c865d0c91168e5268ab08a57121c58b848a8a372a8c25785b084db09b41f28a9c89f3121c551447f835e077433343e99e120a9478543319d1e3a3474d8e991d4e3a947598eb11d863afc7698ecf1dc63b7c7788eed1dfa3bec7838f051e223c3c78c8f151e463c8479584f884db00a40158037152e174428d8019007200ec14b847f152e000c1368a97091a0fc42c788150c16165436b8aa304860a5458785a30b6a28142df426d891a0fc40428537161e16d42ff856307d204ec35586a90d5a17b4550818304da17ac0b18503065e0d040d185d506a206cc2a985ef06610fa61f88b0f0b6a2a8c2c783e90b960a5223fc037152e00ac014852b0c5a200c2b5847e8c5b00a401b8a97007614fc58785b48ba31fcc401856b08fd172e2df8a050b450fa61f881af07d1168e58783e50b6a17442964595835e0774336456b95da0832295c037007600a458785b2891b1234551451b808600ac01381928a232a642888ad9029a12e455145118b462a8a26ecaa3080a137226bce5d0702397a0dcc6751365064e54c810b029a12c45514019808a009c00c819305c106d63f9854e832706d40158029006e00ec0dc801900720a5c0c981b9005200640158039006e00ec0da862d091a2a8a0c9c193091a2a8a0c9ca9b01262a5c29e85ad0bd6206c2fc887103262a5c29e85f910e2222c4608595153616b42f5881b0126135c3fd8803100208340b8856b0d7211140ef86330f39135e0498a9b152e16b42f5881b0a7a17e4438888b0a56154435c844503ba18343244193954a153c29b852b02de13cc0c986b90b9616ec2888aa107fe145c26b4193954a2a6c3d087990326146c288863909b5135e18684d68c730ffc550463394ca29a42a345ff8ac617242e184cb107e17fc14a82910e4e1b5437e452b83be14aa2ffc5630b9217fa318ca3d169e290a316c5ad01262a5c2f5858f0c5a08c42c0462d934217e22ffc5c3099620fc148869f052916b654b853d0fe61b5c12185ad0bf30ebc58583aa836b0064022802705c206e4014802b006e00ec00c8339152e14f42ff81b51536206c049858f0b0226841d783ab161515362a68aa28a8738bc72244f98abe3ca479d85f909f106d654b81b50a860832301ce9d05463a7a300cf290bf117fe01480370076006454b853d0ab906e65518a9903722a9401584b10822121a2e5c445111621c42e545fd8822134a2a5c40509a9149e44588bf0a96149a2e5c313075506e6013802b0086172c55181b900520064013804515320b744d083ab0611172e54c823502962b6c0a841b9954600dc54b80030052009c015803b0086011401c80191532024c29e82dd0c06172c54c81b9096205322e5c5cb152e14f42ff855c8b9718042e785fd0b960434258814c8b972a6401c803b0056000c2a8848d0962172a301ca9902a22b6c0a545fd952e0774324860d0bf9180654b853d0a7e045c401820d02e213341d583088bff14f455187f3091a17fa16eca9d09720b722ffca9909620534086855103be172a2fec309075517ee47788f7075500661f880188abf157c79945f98abe3cc21f8c9ad07e22a722fbc60d0c9117d653f8a8a8033006401b8a97012600a401583e907ca2a722a2c819102a208c2a28a9a8be713b426e45f189ba2bac26945ed8516061c41185ea86cb0d9433345eb841e2ba410545d3952e1fcc30586488ba3094c12a888687d30a2c0c3881910462a6c0b1820a86cb2cac334401987d2006455143598b9213cc1a0834f84da0d3a00cc35906ca0064552841109a62bac26e45b7915a227c44545099082210c41f8aa109da0d0200cc02b091a1424013804506c22a642db8029006e2a5c01c83590b6a00640498043007600ac001822d046a12c40a6810d0aa2077c2df824504921bdc2e7c62f0c6a199a2e5c24b0b7f158c14a8841154216c61fe84868a13009c54c8043005612c40a5434f90962a82121c6fb04861be215ccf1d0a123c7a125c249048a1bda00cc019012600dc54b8045007600ac013802906c20d642d985b50a7e200c1078823030e06145514187935a163c2c04185953a12bc16f41178b622a5a04bc6070b71006600c8aa2812b092c12386f68033009c0228a9906c216dc1b38e491b5a0d641a783650126061401b8a97007600ac014801b001a16cc2da853f1006083410781b5012a025c00c84a30086336c659802b194a00cc6298037185600a460a8a9705760d6c0138bb705660afc15e8be917fe0e1c60f8c3500762ea41aa8bbb058e0d5c5f38bfb0706306c6188c4b18ba0e7c6208c4518b20e6464183b307b632b465d82b917ee0d8c60c8c2f1886315c1cb8c7f07520f646558cb719a233946638ccb19c233f401c85b50a7e1ff46838d0f1a3634942d98803041a05c46798cf71a16348469e835f0716308c61c8c4f18c2))) (q (q (ReplayFast.packedGroup 6 0x32b465d8cd519d234146638ccf19ca340468c8297008a11540c98d1b1a5a2a6c54c8f130ac2007c6e083390a7e157440f87fb0ffa200c4008d471a0e356c10682331a261dac6208d2919e6310c6a28cfb18ae343c1cb8d2518fe35041d483d9195632dc6658ce119ee342c6908d3d05ba178c28485110bf20c24306864d0cb2091408686b7029a0a4425f84c1049e14b216ecaa30052009c01580370076010c01c80ef03262a6c19c881f152e14f42ae853f100608343b584cd0bf1092e16e8aa282a3021454d813b153214f4121832f049614f411581510a220aa42fc860d10e229ec5438a110aa10cbe2ff87650ece1d4c2b284cb065e17542a986e90dcd15464d089708a9f2a6c54c84dd0562092c2a88235029513763f98803041e207c26e42459532381c1228df10b2e14be14282e48a2329945348547111621c42fc4509952e196c32f864c88ab2a64014802701de00dc54b80390a7a0114021803b000600ac22a8a9b08ae1fcc401820f103e142428884dd035e18b2288c2dd15451426013804501de2a6428480290056000c01b803b007203bc54b8a990a7a18b4337864d0c1a17e2284c2dd1545137631a862f0b9e1366596866a88af07b416e8aa288ab2a5c2e881ed0a222a720f6ca970a7a06142fc40ef807200dc54b803b000600ac01480ef154a15340da84550a6e07b43558aa1154613bc0b7840509b62c4426a41ed954a153454b81b5022e07b41f28a9c88ab00ac0778aa5069a2a621c0caa3082212bc27c435987fe17ca1a6caa3082209b625884f883db2a5c0428aa50a5e158c0c28b0f075a09b41ac834d066607b2136c563154a0a54420850915420d3419984dc83db05bc26c4185952e21c4306888b0c9219bc22240ef807200dc54b8045007600ac0138029052e09b454d80ef03da12341988185091a20641f8858f15460f9458781870b6a178c2b18291049e20ec2968aa107fa166a0c2ca9d15f2061455143318e4e1b5434f86fc83db03bc1368039006e2a5c01d8003005600a40f683e515390ae635d879683db2a6c40c83f10b1e2c3c0c385b50bba0a5424685cb1545077e5328566837316ec27840ef805612341368d1b0086336c659802b194a00cc629838f056a00a460a8027176e0acc15f82bd06ba0d7c1c58c23006e30ac61c82bb17d22ffc1c38c1f186a313c63083a3190e043c1558cb1198600ec5d4835517760b1c1ab8be717f60e0c60d8c31189631741cf8c8507920f746578cbf19b233b400c8bf317ee0d8c60c8c2f188e31641cc8c8307660f6c6568cbb19aa33a46828cc7199e33946808d191a5a2a6401c80451c0e007c6e082970b460f946208c4318ae0e5c63f83a907b232ac65b8ccb19c233f468a8d291a8a077c07782350bd503be54b83f1153a2c3c2da83df07ce37c46a38a991a362a6c2b08cb303da1fec3fe88031002153c6838d5b041a083c7898d0f02e208ac6928cf31a8233dc6858d211a7a0ae42da8a9914d629945348a6d0a8e222c43883ad154612c40a684870916115c077836f07020df455782a503710ae6122810d029a12c455141ed953a2a5c1f88b0f0b6a158c54c8a9b0562092c2a885e9029608ac0a885b103da2a741f883df161e2a645328a6914da165c0a680951546121c295840b08ae2a841b786ab13ae1bdc526873f0702192a0f6c79f0aca093c41d852d1542130429541df805200ac2d18a9903be08d42f541df84da346c0218cdb196600ac652803318a60e3c15a8029182a009c5db82b3057e0af41ae835f0716308c01b8c2b18722a5c15d8be917fe0e1c60f8c35189e31841d18c87021e0aac6588cc300762ea41aa8bbb058e0d5c5f38bfb0706306c6188c4b18ba0e7c64283c907ba32bc65f8cd919da00645f98bf706c630646178c4718b20e6464183b307b632b465d8cd519d234146638ccf19ca340468c8d2d000600e42d18a9907e201141f28a9d1882310c62b839718fe0ea41ec8cab196e332c6708cfd1a2a34a46a283e71e8a2c3c2da8df11a8e2a6c2b08e07003e37040ef87fb0ffa200c4008d071ab6083468781711a4a33cc6a08cf71a16348469e81ed0c5a17743cb810d029a12c455141df80062a6415c8a99152e2c3c2da853f03be18b215cca9d15f218e2122cf271c3a37746e78d7d1ade355c6b58d791b0e0b546a98d691aee36141fb8dab1a9e35946ba8d8307ea369c6df8dcd1bb637b47018e191c5e33cc79f85631d0e3d147498cc71532346c54d8cdb194a1e5c3cf85e9048a09343db8e4918f23b646988c7b1a6e0e946a583d11ac232a46b98cb51b0233241f98cdf1b4633d46dd8d091b96347c6ec8d351bd235246ff8d5f1c2a35c47158d7f1c8e0f8c72c8d9f1b6e37246eb8de51bf638447138e431caa39c42cb860307d22a640a68eff1c923cd45518ee9090e14ac205845708aa2a8475a8eab06de3b1c4238e3505720e0471e8e5f1ca239ac7338e831cfe0cc2286c8710bea14322d8c5b1152d192e2a381b983722ac22cbc4b115450546339873d1051052e54c815115b6052a286c547111507b61f486031e7e35f46b785631d0e3a4c54c8a9b1e6a37746e78a6b14ca29a45368e491d8e151c792862d111619bc2ee88710cc639cc5518ee90b2e16dc2588daf1e020534243852b021a113c2058aa11d6a154476b8eab1096211c0f687bb1b2e) (ReplayFast.packedGroup 6 0x196c32f82ab021e0af464382b5070e0d6c0058141056e0b146328c6705960e3c60b8c1518aa314c5f18be5018218ac54b438f97d6300c1c78c1718aa194c5fa438f98222ff46078c2518723104626435b86b6307c1c7814318690e1e1c78143070e30e4627800b18cd197e1578cb08cb732cc66143a3855e32ba15ec3a30cb60e0c62782bd070e30ea32dcc63070631046244383857a30dc61a82cb057f0acc60d42bd85660d6c61042b38706196c32f82bd057e1964159465f85762fa232dc62f17f1196632c8bb70b262ee232cca9d0cb22ee42c88bb68cb32a645dc8051176d195e6bd80071af919566e080051b85193e74883f11d2519363268aa11dee27e477a464d9dea06d477b459d8b3a3c7c27a8f1c8b3b2a842ce464b9e7a0aa479f438b9e8a00247a3438786b630941c5862f056e30021adc3870c960aec1ad464b8c5e2ff231ccdaf050e36b20e0c1c1153507ae69881eb1a6518be5f9809317e918b66298c550d161a2414a460980f201ba303c87912fe15c444445ff954a290452188f90ac917d62bd897f0ac517ce4bf857b10ee22222eacaa514aa1d4c52045d184fe095a2e7c5750e01172e41f88908b7f222c448857904a60a522dbc98b130a2ac22d8c7a90f4e1112130c00104c2095a2d6c5c70ef1168e304856f0ad109de5508a9d108a276412c82771169165e4d788568b2b04340498791038115f630386090521159e54d85dd0cc6078c3ce45619dae11c476c418195321c7411e81810529079e55089d516aa275a0e1c1c303ce198a2aac5530f82151a11eca99032608f438e45538f861f1c222454f9532206435d8192838f2a6c29182451536071c2a6c08f0525091654d8103048915165528a3916be2902181c3190605072e0e58a9a8a7b2a8c25784908a5f13d45504511902a1982286c28508b113d652b84f515491426332832f09e319c414a44e582ca059c14744dd892e127c55744cd8c9a2a5a260c4fb03aa0692255c109038112760b3806e88d707440b280f50351115e235846d052502ce05780b3051d115620f841d051d102e54e83f105c50ce646a88d705290cbe33281b10cc1027e043809f08bd0b86276840509bd093e4e88aa0848b07440e441c78382071c043823583a60a4a0f6c1a3158a069a0dac49d1545064e38c8a98830b2a8c244415188c62b6c22e41178a3a15f2077c40b091101162e1864680871d143a58ab0807723ec272403990ee0a4201bc4af0a5d00ae4a0893f052900a6281833e804f1ee45584019807200dc54b8045007600ac013802901de0064552854d036a045c1708537154a010c35584f302de2a8455184050626135208bc02b00322a941a68a9880872a5c29e81850bf10066014802701de00e401b8a97008a010c01d802b052e00642a681b5022e05442a282e10b1e09145518a9b082207b435c859b0e4e0d3438d4151952e2a64127819305c2052c2a7823503060542127c45715310066014802701de00dc54b80390a7a011401d800300560a5c0068019065e2a6c40c82e1091a163c5518563049e166c1fe8aa1108220ec2b285f9134218341af829506621aac14885370bc6115419c424f807600e4013804501de0b840148037152e14f4015848d0ac60064551858f065e2a6c40c8297001a093c39386b906621c6c258852b15421aac41d85370aca0a442f184dd0671093e014802701de006402282e10b1e00ac01c848d065e2a6c40c8037152e14f401d81ed049e18bc2fc89a110e216541ae424f865e2a6c0158037152e00a401380030076011401c80ef05c212340f687f3100608343b5853d00322a8c14b800d067212ac2b1858f103212c425785550d760a44437824f116626842fc44ab8b7e19bc326860d0bf1115631a866c86bf2a5c33785950c990d76222888a8673181c2f185b909e223fc1d5432f8032009c0778045048a0b8216ecce119ed092e69881d71a65091601b803b005203bc54b80390a7a00ac2e8853f0b1e123429b85ad0bd617e41168823030a1c9c15886ab0e362a84502852a803300ac2468a9901de0114013824b0086336c659802b194a00cc629838f056a00a460a8027176e0acc15f82bd06ba0d7c1c58c23006e30ac61c8a9705762fa45ff8387183e30d46278c610746321c08782ab1962330c01d8ba906aa2eec163835717ce2fec1c18c1b1862312c62e839f190a0f241ee8caf197e3364676801917e62fdc1b18c19185e311c62c839919060ecc1ed8cad197633546748d05198e333c6728d011a320a5c022803901de11540c98d1b1a5a2a6c54c8f13003e370416e854f03062cdc0a581510fe61fec3fe8803100218bc31a8d471a0e356c10682330456344c3b58c411a5233cc6218d4519f6315c68783971a4a31fc6a083a907b232ac65b8ccb19c233dc6858d211a7a09144d085f8848b14f454c8a9b0a22158465986650b6e17e4184850d076e091415383b90782043455784ab02990b7601d8039005200dc54b80ef0a7a158c0218cdb196600ac652803318a60e3c15a8c15004e2edc15982bf057a0d741af838b184630ac61c82bb17d22ffc1c38c1f186a313c63083a3190e043c1558cb119862ea41aa8bbb058e0d5c5f38bfb0706306c6188c4b18ba0e7c64283c907ba32bc65f8cd919da00645f98bf706c630646178c4718b20e6464183b307b6)) (q (ReplayFast.packedGroup 6 0x1d146b1459d8a621d0c6a645318a521cfc69c452987a21cf469143d187a2196468643d1874a193467c43a5872e0f446714397855e0e9466642af872e0abc65c406f853202bc03b817900dd025e47a85c105321d7c2f2809683730a642ec81b889470a744db876d0bdd044e294811287bb14c425142b385660f72163c2b3188a0b1c3258c5a872f0acc1cb862f188d0fa61f4859c8ef70fa43bd47758eea1dea3e3ced31dc91f0e76a8ee28f833b4c77147bf9d663b123deceb31d851ee674083f68f67396c73847ad9cb239c23d5ce5b1cdd1e9672c8e6e8f4338bc723479f9c0638623cece051c311e6e7018e1a8f33381470d479787b637b216acd5705a91e4e6ac82d48f1734bc6a147859a5a350a3c1cd2f1a891e066818d168017002c67743dd988a0e5a159c3dd056630721eecc1918650e2e79b838a87933cd41c543a39e6e3cea1aacf351e750af615e8cd480170af40058cd8857f0d5465d42bd8f020e8c1ee83c9057e0af4642478186aa33023bec35519790e2e79c838a8abf3cac2af459d9e3616723bdcf190b391a3678b868c8eef3c5434643e99de60fa23bacef107d1149e77785268c9f3bb429344919dd612421fbce8f07ed0fd674683f48c073a2c301864f1d2d180e3018ea28ee739843b8ce4b0ed738dc3a7ce210e97382c3a3cdf50cb718e46ef43db9b520f6a1eccda507b10ece6d083b28cab36741d4463987c6196c32a8d9b0c7236c232ac6551b89196e6e78dd285ab35ac16a43999ad20e621b1cd6506c5195e6b0835687c71d141f186571abe196c6b846578cae35fa3a2cd490e8734d439fcd1f0e7b342432cccf50c9b337c1e8ccc9074b0abc65a439798b20b1a157c64b055e0f441d28c7b18ae0e5a157c2af1951192e621862f983230ba15dcba905750fe65d382ba87170fe41c5864b1e850e2e1c58f4a87f30fe4317864b1e8118be1c58f4887d30fa4783864d1df90fa61f48f108a4f149c782864d1df5149e1f48f0e89231244781864d1df112461f48f0c87ef0fdc3278e9a87ef180c75343f587ea193c74c43f58c063a921f9c3f30c9e3a521f9c6031d410f6e1ed83f30c7236f21f9c6551b990f6e6e78dda87b30f641ed86391b710f6e32a8dca87b3373c6ec43b387660f6431c8db487b319546e443b39b9e375a1d4c3a9076618e46d943b38caa371a1d4cdcf1ba90b5616a83a90cb635e21d4c6571b0d0e661fb83990cb635da1ccc6571b090d8e1fa83630cb635d21b1c6571b050d5e1f983570cb635ca1abc6571b010d561aa83db057e32041d94355855e32b2163c2c707b20ea41cc8c7c858f0abc65542bb86c618bc15d8357058e0d5432c448b9dfe12cc780432183c6149a082caa50a3a0c82039caa30916124409c807281e70a74096810501e51ce614c807500dd1cde1f889530761174600085d08b9f1cac2e745a3852e168a2f6c29d0bd91cce14c809100dd127614c849c8e630a6403b830f00dd1cbe14e812b020e03ca022ca970c2201122adc0010ab51c9614c80968e472a9452a89b51475121e2438aa28a830dc457e8372801312d400483eb0a81019e025806706dd192654b86491666108229cc20d15be08421e2c3c50552127c29c47219042002450189ab151516662cc8a9c8e3b1c7454c471f8e462a6226dc4db1549134e2698aa48e371e7c54d47198f362a6a38bc79d15351c4e0008832854b0a94505470d93a62a82384c8b315391bd615485388197032c54b46478c8e2a5a322c645152d1bce3248a968c0b0a7c3024111821a044212bc00104ad16a600185a88de30a8c4d946ef917a2a72376c8bb15391bae45a8a9c8dd322dc54e46e7853a03ca1fdc2a307f51b4e15086d28db70a6403740c7818e2a5a01ac297006905360a68a988537001414d444388862a82223c4471541123e2478aa28913122455146d189162a8a34ec29d0d3907160e28a9a8393072454d46cf89222a8a366c9d515411b2e4eb8aa08d93276455046c785522a1a171c2e315390b6616c8a9c8d8b28f455246c394822a92360ca3915491afe4e78aa08d7b290c55246b3947e2a92356ca3b1549135626a8aa48b730a642dc439f801215021c1caa113ee13d412742bf873e0e0c62e8c5f02860afc1c18c5d18a619dc62a42bf952e31046228c31057e02e660a80b9182d0e0e62083828d3739740158e5e8557148c08582aa8ba72a5c2bd85d28d33336c3978cdc8d2f0c2423e83488a2b14545504695953a268443888ba8d2710241474691801215022b4c29710e616342b4468f891e2a8a32cc65917750e0e1c18c488b3b1674791468d8b3a3c8215dc2bb17cd18be3178bf68d171c6c54c4609817605b43044689834a2b5c0d442ef9c0e0bbc704460985320c5430446819a621eb4699467f9cba24f472f465f800a0a4a32dcd6f046235b2329cd3f1a8234c46998d2515e23472315ce07118e38222f8c7971535172e1d58ad107691436000830b0ba1106614284628083106454b80b7008112f65518415088312c424343ed888a172c14a414f829e2a621dcc30907610e3e55281df1562292c51f4387954209ac281844086f3148c0e0435b87720f841da42df953617a425e42318462207c54d42cb87da0b162f48660856f17c455242b585be2a72155c4bf0a19050614b8568821f0df41bc8aae8183381c17d8e088017) (ReplayFast.packedGroup 6 0x29ac3604a0f8eca2a6a1dcc3c3077114e610e85388b4f0f0c2d34a0d98aa19dc62940b9982a305c05c860f152d0b1e71a84d7058d282e07d86b1035126e63f589b905212826098822d0425281e7708ec71d9527fe2b789f98ffa1be24f9ced713463b624f7c2bb137a0e5c16e83a50d32331a175c48916321b42174c2e905d62aba4f6c99d12e1276654c822d13af042c0a74215845a08524eac2ef1bf6274e6ee8de493a321bc4398290939f02dc10e8538938f0f1c2acc559075d270e1f2830906d526e65508a53107a093a005c9bd196626e400549bf95463aa420b8eaa937b31dc07d8c788917122c55148b99d0e3a1445c89bb932a2a5a4dcc2bf057926ce30e85e30b71045622c845d022a11a24d8c6210b1221124d7c285135b12bc22c49a5816e23421accaa50a2e0d624d1c9eb13d20a521e7c3cf07aa2aba4c9c3df076d264630e85e30cd5261602789a1153926061e183b692f320ec1274973850a0f941ba49598c3a188414848a7914e2a6a0b9c17302fa198a4a9c667028e198244eca970ce215dc44e8b310de522ae54d85dd1155253e33986751561227644e8a96929b19bc2ee866a92930a542c28508928f19bc2ee8666809300640248034928b12c424947258bc61c924a0ca970ffa15ec29f493d93f206d249cc9f70d6214da0dac1b5154124de131893084bb222c12e8888926b2a640278a99097e042c097814892630a0412b468b8b0a15262f48580847f152454c408d847e1a2a038c08d00e124be33d8679156124ae1f285ca92532a6439386b90e3d233622288cd0529027622c846104fa0274149492795321c9c35c830691ef111447b47b39c4e390c72a87b2924b111414a88411121248e05b83ad0785238e4718890924312cc374491f85ea0a4a48ec51909bd0bf639386a905fa2ca4380491b892a2aba46bc22d11ad078e0db81e30cc524663938294922f07740d7866282bf336c0af8cdc922b34c43db8d32858f38f4159ce511ccd050e1598143058d0fe62bf857b018d0aee1fc857f0575244e6f28dfa80cf336c3a08cdc8067032c063806700660a4a488ced713d63b62487c0cb0066031a1c4ce5d0712397a486cebb1d951cee66d873b19b9242e6838d0e921313bc26f47bb9a621eec69949078bba198a482c28308b120e641c8712920305dc0bc828e91ff05ac0b6828e881f2a743748b57081d1cd666d873519b923f66cb834f1b3122e674283d71d0d11a623488b88d3f1a7c34e48bb94d617a416f823f0e2d1ece3d987df0f7239f43de83f5117523de14a83ed107e238e594888e91c3315462980d781ae037414948df8d3a0a42211c2950846236e428893291b33954735407180e21b6a46bc131041505d625786ce828b05d40a286628ddf2a74222829510a21bba468c3c307592336420888c885f27dc21748c996821bea45dc7c11d6222ec75f8ecf1dbd22f60988a9887230e4414948bb8eea193c2af877706aa18041e448b988ce2aba45bc7a9052922d61198aae91671b5436c82909163343c69248af91162d4444648ad954612c443f48ab8f521c5a454c5730521229e3d485e10e2d22964d385e90b1e1982450c5c10b71091e12782470d91227e3358b390cc922762bb86710999226e33785df0ccd226627984d490eb21d455148978af622564fb888891272a5c4c6857b152e17343fe864690ff2a8c09884f890eb04c425c84f890cb086c11482108a5f1fcc43245078a0e14ba05aca970cde171c21640b1816202d4147486d8fde21243f4486b852221640a0486981261982433c7ef10cb1b5c3f444f589da13d2431c26906f60d1a430c4b3095e1c223dac13702720c0a3d7c4450f6a1eba42fc0e101be2aba42ec5dd0cde19b242dc5710281216637186e105211b96372848890af024c3304855906e2134389472d95322804396871c909708b410b41818e121ba412a818090931b7c36e8290908b15cc0a048438806100414748358462024c3304833820e1b9a24ec31d01621272418ca9b03a6023c0e2482f836e078c333482d952e1724337842c90572a8436486cb10821abc14a42718d9609c4127482990761c4a0acc49b103d054e0a9815908f9209e10e80b702c6085a079c28f09ca03ca412c41707fa10445508a550d59072e54d81c9159a072a411c4f309eb13d4356481f89122b843674693880e1a4a40dc25f04ad204e141825686b30d6455245af8b5e2a92404c8111535201613182568a0b020419f449d812201d424e44f589ea141455047ff882a1f5a3fcc61b0b711fd65938a970afe260406380808fd726d44db82908f5f151c3d784448fc726d442987128fbf39ac26b47db89362a8c1fe853c88f711a42878462855325f415487ff08f51f5e291810908b101f654b80d700fa032a3e7ceb91d991dce75c8ec887e73ab474483f28ee3398c73a45d98bb2394a3b5ce391ca51d3e71c8e4c8e973834711435786ae37da3a3cde11bed195e6f08dfc8cab195c32a47459a6e352a3a1cd371aa11cfe1e88d208e7b342c690465b9a16349a1d2c3a519ed0abe1578cd08cb332dc668464d855e332a325ccb7199518e631787731ced18be2f787711cc917be2ec876b1c9d17662ec874f1c7517661f1874b1c490f8e1d487471c1d0ea61ab865b1bf10d5e2ec835707520f8c6cf45d98c72378a1abc59d06ae)))) (q (q (q (ReplayFast.packedGroup 6 0x2a72404c165082a04ba3fac88d0fea224210bc231042e17ac0b18808963f214c2c58290963b17a44a9475b876e0f2c1de8aae8bfb1d343ac875b15362a9428c83130bf91c3614382810e1105d620881748d972a843868b530d952c6630d861f05212c5e4b583ac960b0c241f28b048ad715ac1074b1591fe0832425c16310952c4e408860b0ccd2c4630587e8961b0874059820c96171c9c35586fe960f087405b820c960b0efc1da4b039076225a266c4cd152d2c0605b89c6899b172433784cc9597104c20a88028f17269c2a441a9834e2b2c0d4415d91ca1e2a0aac15502ba11f257fcd3103ca34ca57ec34515960d1a578caa10f17294c40f44db954a13bc26d47838f161e0c6988d331a5234745788d1a95f72a8452a824e959325dc472897083bb1bcc0ee86469453004400b830304fe0f941b5481f954a1ab45a686bc8f7f2a0c1064215826208523dec319145114f6551881f0a7a1b3c259818087ef0fdc3df43b387ee1ef21b1c363076528de15e8cea8f7f28dc3df4639946e3b021f9c6031cc639ea1edc3f311fa0aec4de863887b30f6447e83db1bdd2ade1ec8dea94730f646f446038c0628e21face7f07e9200e05d8ac8844f089c4018a96884b10942148ab6953f087447f8210937326e455049b1843a02dc098884a926f0c4449b45058a06141236cc6d9136128860938a20940b2a8c50283fd0d9d28960968a24917722ec54d47f98c16201c33986648fc723cc3f147578eae17143fc4a4b88020a0c402415995460562419ca9707861132414c4131495168e2c485a28e6723e441445698ae615a22b0ced71db2158454f45d1880e0c2c13185d0863b1054419417982f202ec18e873284c3100418c828304c11f6e3ed8aa28cb31df432c4af986120f94142837292e70c244b941858af614dc4fb893d15421a4c0c24af794d61aca579c413082a0a3a577c7590d592bae2bb888e95cf294c5524ae58fd61b12570c61915bf203c3b2852e95b7126c2444ad9882624c256bce7d07e92b562c7819295a7013c01a4ad1843e0864557469d8d761a72564c0bd051d2b1e46e8aa4930f02dc068469d8d4e1a72378c9870de11a7e35a869e923b05ec48e4ac5843a06923dcc0bb0db516463dc87bc80a301442c88a989587399c4f0ca391cf2180a0b0c9e11db1010e66d804319b901a666d816119b9019603180690349017e02f80650349246654b842d164a13323b1c72b12311d863b1876105212b06011802111c2283454b4a07940e193a55fc62b15392af67038b071c111dc63b883f2807321e401c44db954a135458884da95772a744d086e98b1e1ba255cc9a10cc122864d0897b12e1179e3a885e711412ade22b8061834201840d34ab59536346c3408d251a7527e62bd89f8956712c422f8afd151d06ae281808103552ab65358a9a846b074411a44618626116627984de819b1164066846091e302dc29c48ed91da23c41484aa98272003401e8aa89237126448d46539a82194c68d8d2485c30c3428e82e0952b2a5c3fe8a949557104c4094aa9851e02cc01a456f8b1a1b642b78140954f24543dd8294953f11cc55745698db215a254aca9712fe15ec37945a38db2168a255ca9b0a4612aa3e2cd310f8a34ca549ca371d7d2a462588458951f12c42304833825a20ca546c0fb0d7d2a2e1b88af906dd2a261a38ac706812a1e1348292950b20442f846c98d922a8253cc7f10b9a191a53bc9a300060a4a364c70d16861b2253ac0f7034120a64da8877105125e655082910fd625e2264ca970af613222adc84d0ab529be03f834294db2a743158e1094cf0f0c18b83ac94c324f43684a5f932a0c241da4a5d861202dc1f2898094b719bc2784a578cca2cdc3344a518342022c0d240fd8b1e199207ac0f501fa1b9a525c30b0506206a433c0d90525164e40a88668a972a94276854a80a301442c98a9c948b2a8424d8386948731040a14a41881a234251fc61f0dbe162c4224a3d954220ec1c149bf937e0cf2509c0811426140c4dfcb09067d22e615082948f672a7450088c3081d122e24588b9137e385c7158e110f651ee645c87b887e726fc45c83f28923122c24846039172180a3bec9bd0ef9195647e8654876723f41d94531937a0aec2988d5087b323f41ec479791fa1e5a15fc9bd057d0abe15d89bd055d0af64de82bc875326f447e82bb07510d5e15d89bd11fa0d5a39fc9bd05761cfa294c9bd057614a22f7c2bb11fa26f42f743e3857626f447e83e31c45193615d89bd0c9916764de82bb0b3928ee15d89bd0a62352a1d2c9bd05760e921cbc9bd05760e5a0a1c9bd0576050a1e8c9bd05760f44693478180161e022ecc9bd11fa0aec2ec477589161dd21f4c48b07d11dee245877a8a4f122c293464f8916193a3dfc9bf0f7d1ef64df87bc87eb22e41fa43f791723a0c1fb4a39937e3aba51bc9bf1d6128d63088615052104be08486e6825704ac097828e946709ac1df8309067d28c654b83c7121d28be551849b041a122405d80bd0d2528b609b8139051d28ae1258d3e944304a42c185088f93173c2ba872b14411f163e487c5052928a61f283aa85d30ba41fd8aae944f23a44758290944b12c4083814881a7034c1494a238e0228865a186fa943b2a5c1e38a1b807a031a50bcd3103d234ca509c0810a060cf2508caa50eca) (ReplayFast.packedGroup 6 0x12c17443758612043c1ba4bf99aa60e62584c0bd06062c225afced716be3b6226cc94714b613625fbcce517712c2640188128ea30a1418189311611073604781cc8b8b17143a84bf59c222ef25f9c2a116552fc632582dc8d2f020434b47518ea226ca5e0c2dd1a212e566208a0d07a1254616e873c86e311f41b843859cba397c1c483848d1b17745e046018d1a18023a5cb950e950e164a8838497df0c241da4bed9c222ef471e42f59c0e0bd47044beb83d20014553448b9bf6122a2a6cd110a992ebe002862c8a9b346c55a8d25175d0dc61ba837104f215325f4cd4f06c5219e16e8d111a4901761ba805d10cd2f9e6158a971882283439f405580a2015213fc27f04ad16762ce865497cb15dc4454be39532203c4934be19dae2ec476c4bdf8e4e1aac37e4bdd9c7e394426b8e668aa72c64148858b028111e62a98478806b00f401a435786ae0ea43a582ef1bb92f6e1e586f497971d1c3a540a18416028410647258aca1c92587cbd1161e2f2a5ecc0f70dcd2f5e2ba86710c912f561f88bca86470c6c19147018e4e1aa43804219845608641094bd394b619225e8c99512f60eb25e7c3f1128d2f362c68140979726544bd83ae979302f447f4bc782c628224a3c94712912f1609489489787170c39243e3902a0f8a5e0c13d0276296c3358b2d128d07a669881e91a652efe52d8a210b062ce659c866a82fb0c6c15b4147828e05f438e4899954a0c4c44c4b9d853e0a52124c309064d0236124808c97370c0c1d54b3b86ae1d2a51bca990b1e153a3bbc7770c010aee373880281732cec5cd80b905750f6e59d80b917360f6a245cb3b173a122a4f7cb9b017227ba3a5cb3b0e9514c605c8b9b0a611e8659d87a08a872cec2a142af81720aba1abc0b917360d5a39fc0b917361cfa294c0b9173614a22f7cb3b173602e451b85ee8c9b02e4326459d81722e6c2ce4a3b81722e6c51d43a581722e6c1d2439781720e5a0a1c0b902850b765cd82dc87a32e6c05c83d08f032e6c3c0400b9736002c6818d188bb32cec5cd80b9146e17622afcb9d0abd18065ce8600977b2cec7134bbb973633fa5dccb9b19f52ede59d8e2a976b204452d855589b2199a23cc55508f2151a45bc7a7116d0f8e30589a7113625221d4cb9b167602e41d4874b173e0f8a5d9c24b1a352ec65af829f134520d62838081137d091654d810315360744122883503892ebe69e8d070e792d9e0408b66975b148c5484bab8b1e0cbc0c041e183c22aba3a1c74306c52bbe5528a5515dd2ea607b8b68974f268407e43ef87de0e7a5d2c5e3172d2e8e54d810b03952e8621b843b067d283e28b8523141e2a925cfcdf1157a37ca5cecf250a4a3c9a329cd2b0ca505562228339153a12bc14283e505c5054e0a98155021d2c9e42c88150fd110b62168b27084107a60f481e50525136e0b784da973733c40b88cf294572a6c68e8d291455135655284ed06261352484c0b7078e0eb22a5caa50626152a28ec51d12112e665498ece972f21ec43e8290972b1d1c5c9c7450ca901be048830f00dd185e30b887d0add2e463498a2d09112e3e3a7877086e70dcc566837491730f4c45c4b8d98aa314c3438685156123b649e86d08e270a444768712971725fc4ca83b4971302e46208a0d072d290e05c8a4296af34446928b56969728e46ff45af8a3a0c342d74b09851e02441b54909880a0c6c484433386660dd2509c40509b51b6643c86d89297200c1f28b7290bf217c332484b8262212a3e8c2310fa217aa45cc26b14250e161c2894b11712a1e2c68a8684d32a84149826901312a1e30b885a85372a1c23e829308ae0a6a4dec3631a76353a47ec30b051d18be04d829286db0dac584836c8c072d2c36042c7858e278215dca370c0626f447e82bb0c5e39ea1b1ca3706c50f6e51b83da8cab28dc32a4399946e0e623c9ca370f250b5651b82d4875328dc1d44357946e0d5a1f1ca3707c52e1e142859896972d2c35e4b85948e253a450c60d11412e0e149847d04ca0d125c0c60d12fe25c20bbc4ab02ee2a6a5bfc5070d7922e645c8292924312bc4904275861609d412b40bf92de02fc1d64b7d816e2a5a5bdc22d04152de605b8a970c1e22925bbca9d13420602126c271049a0a52232c10b08c901761ba805d06d52dd628b85250d852dce1df8309076d2dc649e857b04b929665528a5911ba1b125b7c4b90a55120e55288e509052db630587f10fd1111e55080f908da111a485cd3f0ca61a044854b6b888a0fb42bc88ae89df13bc28b831b02de137a5b4c50303412d9e2838a5503412d7e23a84770525105e20b8aa296bb162459b4acf94122b3c46b4b5b99b61d2466e4b599532163c40a823c919f381c4678e0896af092c69d4a7788ee29da452c81911492ca67038e090182247a37fc70116521bfa5aac0050529164e54187590b2529de23a8a768347069c0d18227010a191a5a8c5e50cc12d1639386fc9687046c08f86d50d4a1aec59a4a9182162a420e7c1d5039e2aba3aec75d0ebe0a425a0ce0706723822592ca99045a04c426344cd952e1334592882c946f35741138d5a857b28dc15e8ae3199d0af615e8ce895c7336c66e8cc715c6331259dce1f063e387259bc61510b52cd63f588de96670c4c4684b318a0e294c1a14b2b8cfa1a0c14a4b238c162a5a590c8c705ea)) (q (ReplayFast.packedGroup 6 0x27821cac39509b9320e487847c849f0d3c131824f13ee2a82178c2f1039d32063588afa98ff054422e8a99021a237a485c871159104ae147812b15a50cce6878a2b1a56242a196c32d066521161488959108931f6028858f060131ee1d585cb0c1e2a5a63cc3f1133e0ec235bc8190c1a163c55c454d82361ada052c0510b1e02921e8ca430efa333c5fb8d1107a2153416e4c77882a104c0584c758506104c5d64c73954a2a0c47286ac98e31b5c17e4c6f8af627dc3814c6d9536204445d44a989521b42245cdf1156e122a575c8c515d52ff62948bfc9477347451d4c6b952e26340224bb395460ff445647b18f621eba4ddcaa307fa12c424746db9bba306a2edc5db0b710f361e689ba82bf01e436d415799b6337434c8a9902be055a272ca9b051e139408481c88a8302c41e1830907590d8e0b6853885bb290c3be8ccf17ee192c16e85411a0e14a41b18bb30e85288e2bc8a228fd3188c3f4464593ee3072236ca97131a15ec322444381f211b4221491f954a294c48f4c6982621b421bcca9b02160de2633ca25052114be40a852e8747126411283a2923f1fac35642fb85f6247a052c0a502911fa640887e8878b14041e24c6590221d94588486994b6246217ac8690e6109fe18c827e85cf0b9c17a4c638a861e92630c5c312310bde11a82f7039d317e05883ac916b019c5ad82948e8f08ac45a42f584f20b8a060cbf50e8e0bd406081e917251b4e3a086d298bb1cac37e4bd3952e182c3f9824317a5316e2f48a9a814b02940a64bd3952e1fcc5e94c5993ee1ac428a4c57887210d40f64b3f8cd22cfc3314c51931a15ec2b14bdb954a294c5ed4b118fe62c42627caa113ee1a944db851495ef2a943b28af6989b2e5c4504a8f82162a3a249c1310925312e62286fa989304b4147804f098d055e0ab829288e70354624447188e611c45574c49818a116a1e5c3cb121d0bb614982ed009a0b92623c0b1078e0eda622c93d0d9d04b609a812c98873ba4327416182c23b5a61fc6ab14b530f640882c4987727ec36748cf855a13e2096c12d051d232e1f283b68f3737c454e879f0f36381c70488cf1bfe232c51c8aa7187334ec1cc4c378f5216b25ddca391775122e6ff848a8d6f1adc3508b3491332a5c2bb86710de5122e724848a8c2b2a5c30a8898986b19dc0684c1f9486307a619c5e90e2d30c64088946985f0ef41ef83b09853089c37944b389662a8a613ce150f4130966158a9718822f9c5068c2397261a040f54c2183d61cfc3408b9289172a746ee862b1bca38543d0848a983f19645fb4c1d908e22224e0c9c11111306e54e8df10c562f2a14fcb29053e2d022b8c98d0ae2158a60cca9d1be60bbc5fd4c178b1e2ae260ac8710fe92f6e3f5881e89ff2a9c00181e8874713fc5ed438b87460e2a2a8ca830aa1304e1de89929823205454e88710c46268455d858f1809303e2f1866088c305a42304bfd8e862ff41b14b378b1e0cba377c6ef0a5916362c68b36811b023438d4531824e14c22a8c6230aa10fd673383f4981b2f741fa4c0b956e37fa604ce6907e91bbe42988588b0f2a7422286ef0b0e103a46fc85911bd2f5e279830d022d2e9619c88868e8f37cc54e8de70e8e37ec6ee82ef17e90f263a688b70ef10d561aa83c896372e9455c4147828e0a524f1c9e305292ad655a8be894f331545958c5291332a5c4c6857114f1124644c8b1b09212ef60a1864a977737fc2d5ce1516e1134e18d84d289230c4c2d543e99d7a3b2c770864f07d20d5424883c8977313cc04081a48caf2e4c32b44d38a2e134a300c58f10321e2a248c60109223b6c76e859f1d6a1dca5dbcddd0e8d15066838d0f0cb6150253bce571cd51d1e32b8bf5177a18ac6f9874683d7341c2948b93176628ea0f0cd311a6607ac0f0471d9dae29dc76c45838b061c72192c32512611c9609081190e49297e4bf8a5e968705bc5834aa982461d9c5a147938022003c55443d98f260f6216ac2d507b11e5e3c987968abf0b543cb43a38abe0e8a1aac55f06a91e865db87a097232edc7214b71976e390215ec2bd17750e666aa839896df339c5dc469787861a5a5aecb9115452d5e5eb8a968b5f16bc5524a8790f22a1a28ec1690a3913be1ff84ee94971b8c5ae417582ea2a8a51fc49b16e1164e311859293632dbc551493786fe148c18483e5011e0a141bb415d82ba2a92473c1631361171647385c484eb10b454b425b84b609d234fc6d50d3d10062008936944b21cc51f4745944a2a62185c30b1495014e02880528a9b2d5c2a646558e8a1952602c32f08890d5e62a8c5306ae2382542ca9b0bd22a1251dca3b0ca906560ca81c88fd31d343f4405b8382016c0e44bbf9a761d0a5abcc0516ad14c60948bbe86c714c41b14a7994f22a5a59cca5b16721422603c2dd0cb51d1639f824b0e890ace15983f4977b384c5de414b80a2052a602cbfd1a751d4629183e50ea10d4e14383529807111455d41879032061a5f9cc5518a62fcc4704c0187be2aba3abc5e30ead2ff63408d1c8f8b2ff432a4357800a2caa0edc62d06ad07666988d330f8a076c0ec865e97ff18e47674bfd92a21d1255ec58514ad29b65de8abd14d92fee6fd8bf481c331540708c528a8315341258d3a89b70c24087854089172a746f8862b09150ba626d8aa482fb2a9428b817c8097) (ReplayFast.packedGroup 6 0xf342b18573144e1fac627843108de04c41b1446f953222cc34e8b3515360434291845c8663185405b8331145a11bc30a8331145a02dc47488eb090202dc10e856a89032a6c5548291052e087458a446f95320d8c14b821d162911b654b88930ffa173459e846c86c712c45138c4f0a550cc6472831f12562a7430a80b7108e27dc47488eb08de15c42c5857310e6158c457898f06620d8c54c88b309022f7c54c4481890a20644838480890b127454d446f908e27dc52a86b111d61fac4ed8a27189e11bc1fe88e5063e24ac54e88e90b9622b454c88b30d3a163c2428a9b021a148c275845d09660a1c16b461591ca0c7c5b0892b153a185447588e910921d643588a5513ee211c512851513b6289c59a83fd08de04342758ab309662a6434e858f1536148c63f828705ae172a30ac8eb11ca0c7c3f586151256289454e493b8ae61912499c57b127117862f0893b1265250e0338b9d02ad1bd60b789ce8a6714cc54e422384461bd2001c69b00060c92378c9430de10dbe13e837b06dd333631781010525332e4d088711701123e49e84b3091d33066608aa499932aa41484c8f8102323a483c8bf02aa2cac4834cc3954a23a448f4cc18fd629541c44cbd93ee3002651cb53111d2c8e312855907862c8a641cc830685323655288e5123d3076143852c970f25dc60e4b7d850e2e1a419cb7d106532061188819039120e64e8883898b708c41168c5b0cc131261058b7b189131a61848ca4989308c43c58a9a980332045504bfd93c2135c7334bf18612260235ec08103422d9c27986bc974b043408585f085d32a9420282e8970b212437c4b61952e182c4494af59546105427c4a7190862f62485c9a112152936552841102f9292e2e0827493af2a6425889d692af00ec552493187ce0e7a434c049051d170e54b897b0b8621a22ebc5bd0bae16e248cc2850fad23565218bf0910f2a842238af50885216e439885a90d704f409d8a788ca3092c3dd8a9a8b93182c2e4898d0cde15ec3f98650908b0a442c4886a8f6324ac54e42d787e20b5c2964737844e1fc41064725857a32cc15f46e98a4a29c2250c93d09411b0e01c88448c632ff416e45db98922a62216c42d152d0e46208839087a3328c54b43a5874a0f42060c0c1153916ee3f98cbc851b0a343d842e785ce2a722c6cc691545110e2218aa08a5f182c29744d38dc61632248c491154910d62698aa487132a943618b610d590dce3188aa4867323ec6464331879a1cda192c3891cb90b0e600837485831ba454e4267803e006c0ab4021804a00840ab426584ca0dec57e41f38afe031a067ca831496033a0bac47d06e5033e01d8b8080630b8c01882d880d716ec2ed406186622e1405b8a9712ae01ac31389190cde0e8443880bb017a2a8c22a88ad153202dc54b8a9d04ce12bc1928281070205d41a782e3055a07cc101893d058200c406789410af6221c46a83390ec60a845ef82c305262a8407d843500c10cc65c280b7152e255c0358627123219bc55183a712ce0e845528a4d174a2a6456584f903fa080c498872510e20cc2498c871153a099c498828105c600c406781c686632a744988281066132ae24d86ce878b087c1e24ba5949a2a8c565887e949b2a8c2578871153927d63f98ca08d8f27d452686c6970b21c405d8aa3145a2a745658aa3095e13e21cacaa309362d72136caa30d5a105c136438d871a0e5257dc66f1231237e150869a90f329345c2407b8ec60c1a035c8df10062bec43c806b00f62a6418e8aa28c5f053c653862e95f721e454c88ac91bf21e454c8aa30826237a43ccafb10f221c454e80b7152e02ec0428961074e255c1d08627174a2a8454e8aa3095e30ec27c82ad145a32ac56c828104ce0d3c17180510af6221c0d78bdf06710cc61a78a9d154612bc36782e3058215ec1988038997f28b427c4ba5817a100440188ff175207cc28d4331988a0b8c1988ba495f72b2c55146c790021b1a43cc871153a02dc54b85c110f22b2c551487990f200044018aa3026e12bc27c487990f202dc54b83a7052222cc14e8803154632fc351840115b212bc550834f18762bea65fcaa50d4605d449e89f895f71fac57d4add84d600a20d7c66f035e19a246fc87110ea2a7235ac2270fe60842350c6b50d42237a22fc46315ba117a65ec227178d118646285a88723146423043899cbe0e241c84cbb953a21442964cb994b60a542ef86688a23162430f8510996f1fcc2bd86f8996b09ac2824cb182622b2c4a2439387260a4a12fc25f067d32be05d80bd10061a4c4024cad8d4627e2537c3c300ee0cfa1c9c4fb072629ba655c25f15b132a612e8a5a994f053c0178148994b01fc1bf8342942328445524ca38162287414747c98fe61b5c3e44ca18dae2c2a64fcaa10d6229541384af7954a2a0c4778a1195ee2d945084c9d8fd62a9264dc759193329543624c7394a631ca64bca83160900fe1e9803f1705325654e83e50601324e28384f30d8527ee0928127067106d64fd81b48de724f424444218c9210843798085079a0cfa648c2ad0911300e54e887118052fc66628a9919661a645f84c8f82de13cc52847018ffa1c02646c7691365322e54b897f11393226263814f005e0272133ca9d095e0a0416c409995420a4c1338098990f021404084c88a6726742994c859cd2))) (q (q (ReplayFast.packedGroup 6 0x2a3654d88190d760b7a544caa511ea284250dc61d0bc6305a507c99f04a51da63b48bc280f327dc466402980f200a2481c9030df927e655086a50d9220ec14849e58412232a4efc3f113420ed24e7ca9701020f4c10e8a1a8f6f10443db49158eda205458847b782de0c322b9caf3135d130604084c08a8b29ac2b286c088b32ab42a24119823a04644fb85731709083e115820e83af1edc0eb8a9a861b0c3422c42f385e60bc217fca9d07ca0bfa39cc8ff0e7118de2c7863691bf29ac61948d59032235242ec81910b923562c789a110b9218e54c8cc50d32203233dc33317f1093633d860483cf09340f34859894a12b455745d791f6175a427c18b0a5d1f6665987d88fef235439e459d9a361672268c4170a4a13441b947ed8fda1fdc55847af952e2d8461f85d284131ebc1048aa3095e13e23d7cacb15450c9646f83248f3b0f0c62f47998f321e745cf8dfe8c97290c325466d8bd218de4d3866c851b042c31b40279186230414680270f5d20de4bf88710f7516c63d385b1106d1eee48a87bb109b111441bcbe51249208657588c50aee273a406cccf17ed1f9658c8c0f05211d0e0878a888e272a5c4bd861318c11a8608d811f02461db435045f78966276a2d4c081034a2ee45bf409d994e02740a74551952e296c2fb4229845208bc557445d951e117c22e810d0955151e438855089ab058c10e8210898b0aa42a344ab896612bc21c8a9c886b213c41b8712883f1cac2d4441d9a5234fa1adc9df13ca2ac21acc80d10422ac2162ca9d1be218ac5fd4259954a0c341ac425390320b12100cacb154507be55181ef154a080420f841d10050806103843503df2a8c56584c509662a8c431835b159608243778a9d0402131425888590c4a20542c7832f0cca02dc54b84d501ce12ac0a3825304b21bcc0f782090dde2a7405b8a9701ce2a844db8b1483df1b340f78b148a131d0c55044c5841213e2255c85904122b2c3778a9d102a10e44564201816e2a5c431820915462b2c3778a9d0516024c2c78815040e08042f18a9b06f2148c2ca859b047d0d6e05b8a970c4a080410388630002200c255852f0002200c26a8863102a02dc54b80bb0412081c10086250fca2a8c56586ef153a163c426835b0a121ae4262848689572a5c3b288150956024c42b828b00a23254551483594a620d24ccc84918c9250e5ad894282eb0c240ba494595961bba173c3e505cd1f66683824b0b39049609287d890c72a645518acb0962082427c402d95e600b426344d589aa2b2c55147d9824e2f12381ca5b0e051d165078b7488b3145c22c44d589aa2a7455188ad153208242cd858f0a591d0e07d8a8d16ca1b3226ac2090ddd0d6e54d852309560d6c049856d11d108f626a88ad016e2a5c54c823d09aa082455186ef153a0f8c4d3858f10a214b42cd442d810a10b2381c7f1084118de31b8a988ddf2a8c25784f88dcf03ec37c4637897e052211ec23d016e2a5a11ec63709aa08243738aa3134e163c40a828b0bca22b427c859b047a12bc37746e789aa2a6445646478af61bda31bc637154514462888a988c6f2a7426a8209095e13e22aec6ab18dd13565658aa2896b19d44cc8666890b1ac43814409954a2a0c4778824880f1cfc1258742839718bc0e540e781ce2a8c2038409100510e656a8a988843171c13a43fb90920f864fb86b113f10d6e028858f0e890ca65608067175e055a0fbc49b1289069e200880283270f9452f41858612218a073c209040e18940fb8aa30a56122437980e7093202f405d80b709aa2a5c3f9857b0326108443a84b5153214bc36b818515be1d6412180fb15362da42818085190e069c3238275039e0f3433b8a5b06b60f84002832905ee0fea210c19304122b6c05b8a970af61fcc10384d5017a1bcc244862503ee2a7451286e7090a108413a86710cde2ecc54c852f0dae062c12185a48843140c54b80850c6e06845d48439081a1082242c6e70a06082405b8a970af61fcc379820703ee157404281a1090a22b454c46e7832602dc54b820709aa1d6429788ad15310b5e36e8cac8327082456d80b7152e15ec3f982070a5612cc3798aa30c4a1f943ec86f9048603ec1848b9d153a2f3c6568bd3171622b454c858f05ae064c143810d0dce32ba5e9ca25152e15ec3f980b50aba22642e085a505212f3e1048b9d153a081c29580b7152e1f943f9857b0de61be407d83090fb22a8c31281f716d202143238b8b115a12cc10482071532163c16b8193050e04345ec8cae973b082428d4b618af61be25a9c3e5179e2a7241fca970fe615ec635898d18a2132c41f884917a52b6e56d8aa2825f03dc09746bf93ee1afa5a4c7ef1271051e5ac8146967b024c59ac8150c46305a58ac29113a2134a4edc2ad09f1273e5a9888a82ff0cbc332817f0529263e47d88f91091241e1fe868e92072d2437b48e99532042c2588c75011e04b46444467894a119c22f469d972e156230ac3f113420ec22f8c9a7187906de38d81b70be1172e31189a1065d070e2c781c28ae32a8c09889b0890b03ec29b433186622a8a240c3c307f111be08384ea886308b41bc436391fe2c1a198c33111ca2c04236433191ca23a418f89f7108e11b44958331153a1d742b9856312050cc642389f711ca23a418f88eb0d6224ac05b8a9d06620a0c2098aab0ab2) (ReplayFast.packedGroup 6 0x2a5c54d812300a212fc5518c9509f2337c63b8cd082470c345528a9d15462cb42c7858b0b0a32cc54d8a970962337c091831f06620f0c0408151033a105c27c41238efa346c54d865913de28ec54b8aa5153a2a8c2588ce11ce63ba4663812307860c24040815102ae105c27c41579d6a31045528a97010229547638c2d0efa002c34087851bba1e5c6f88a9d0c561e7c4fb864b0cb21ac43f788111e262fec5358c0f193e0d3c1e489bf068a06641bf837b02ae2fcc5e0873f1a4a2efc61c848b13e62f8428b847e833b0cc404083c313ee1ac43f78a55181e327c1a7883b079226fc0ce8199170a02dc1fc45178c4a243a0a8cba11375048e5518a550eb21d5c42387eb181e145c1fe89bb08562acc0a8810d050e128c091829099c3121c63b89c699bf2a942c587ef14aa1d6454187e90dba00ec1364a89954a1d645448cc0861b0c34102834c96ab2d540ab49e18db61d3a3a8c75113c1336671a84d7171d335e010835699ab20a4147430d95461044186482b934620aa669c6550db513b6497866685f332cc03382f887ff0ffc2764441954604c42204cd187ca17e2058c3c30162232a4f8c5b50ac51c0e09e87028df727c437d4ca38eb22a9245bcd1d19462a6a2d6c8b70b5926265e08c7e89db0c4c276891c8b5b16b414a48c197ea2e42445c9891182222a667c619150627b24eacc0b13a918b6033862c99873794661432997820ca45214ca39782328a666cbc1180d330e61f815e8487090c1ae4441954610442204cbf93ee321a65ec8fb0fd532d64bf803b0a8d32ae43789e693db23bc4f64b71902a03f25b7ccc5153231ac3268b6e8f8b2a6c68e824b0f89000e0018eba93ab16ac4ea8b7099473494638c24b137930ce5368bb6944727dc585876314460a52223c44704d10dde23e830906ed292e3f88a4a97c728ec683833297bb379461949038ec60a542bc89028d7f1afc5504b9f826226ea594c6d717c52b463f78c70957f24f44dd47038e062a5a1aec1dd06b927b64bf89ec91fb08c4408820a861f0c3c47e4a8f882e121c2588aa293cf20ec3f1491980a232520a3c58f028e03f2421ced713ce3b623a8ce4917b917ee5948abe88cf309c08287a088af04c42978a98884f2a84147884301ee0e1a1d5c69905f32ef44a8415f8b562dc4082cb9f1bf50396048830f02bd018e1188815041500262918285095e0ff4233891905f211ec0318457020a0f9401886cf0a36126421387b5027209fc3a88901051e200c2fd8091080e0eac1bb83cd01ca151c114800915a1041614284af154a05ec547810495a32b4410842e182f60b8264dc3fd095e32aa5e4c91b0d9d018e031828507fa0be425781790d9e1bbc213827f1459018e1f2808f07fa0a14291806306ee1ed43774b6f8d322f02082caa508221f5c082402f953204c44ec802f16492d864fb8b6095c7084c5e485ea8cb319645fb8b6f15c6192a2aac0c701a2182c33b8554890302042404b21869e14224d6cc07137a2fa4448c24b1911000e4f080031ccd14161e1850485cf0b9c590889084f33104506864c82eb32cc0a1401f87ca007c13c8174932f0f0c1e689408a33265c4ba897088bf32cc39e42e7953a0b9a140c413050226b217cc4af08bd0bde14c884885e30bc417c823485e30bc417b44df93de28aa0b4c51902d2137a499c7fd1265161e54e899d0b0d322668d8950990f15ec4bf888a98ff2a6c68e824b18e7349461c49cd8a4a14645fd49c9939227342b1414382862fdc5b78ae3177931ae5e28862983f32cc34c8c1e98c332cc521467b8f0219ea5e7c00b13de1e0c51d8bce98bf002c4f7878314562f3a2d8c7a90b610abe5e282ae96e3385c5b84b919c2e2e423d0ce170f412ade70a8b908f332adc3cc4c3f956e380251cca390f3130ce51c8e00873334f41cc4be99a7a2fa2392c7251a2530663928d14857b0af468949ef857a3452005c2bd0015196e4f7865a8e7b27bc39e4a4393de344232cca430cb11df6521877c8287050c32c4bb9927a12cc3674435886a0a42203c7b511950e961d2840691d3024447449f9999a2a623aaca8317711b863aa86e0922b1b7448a45458a8a2a9241cc9f90d9507de1fe81f68247048c41c4a71802629c22e1c61d0b85211658c88448c630e94318454d8ece1532570ca8315c1235630688d4920f241c551432386462a922ebc61d0bad12ae25884aa82cb31cc552412f82ca04ba509ca131549303e65e8aa0824304846614bfb99362a92301c603154923ae02882310cc91da647587688d4326dc35044d390e6134a0a3c32f028d121636b8763090927b643889ec97cb105c45648f58076332a2f3c8f50bcd19ee3c1867a97b30c445164bcf97f20b5233dc67b05a92f160a1877c95ab103456a4a3b9536346c340841c8de319d437843d78a5228ea065ca9707ae032a51dcc2314752f0e2228ca31099099618482649773105c208815c975f188c541890a973b15fc37c41ab81f208d40d54587953a21c42c341dd952e15ec0ee4b8b9dae3b644f48475128529b660c8a6d17e9145e29285170d89241e258890696d302045b44b7f8c4e18641054b7580260034206832696db32fc55144df89e612ee20884de873f12ec1cf4b1197262bae1338b5b17d52b561e98cb4951f2a8c09c838084e30a543588a550fd609c2370c6e116d9)) (q (ReplayFast.packedGroup 6 0x135c3db8e51102f0ecc1fa87c29017135c37448078efa218a30fcad707ee187c5ff854d1dbe1fa631c835485370a6c1494723954a23e439147e1954a29ac52c47d3983228aa3e5cc4102e91f0e7638aa11d6e167c34847c198161be23d6c081121d149e29085270f3b13f41aa429b84fa0a6a3c2cde5061a11bc34a47839ca229dc3c0c3f507661a423bdca9d0c5637c415f8659179e1e7c2a189ef14762fe439f87ab0b22377468d8a9b18c22ad40968e3d14ee2b5c5cc865b0f8e2e2c2a68c2106aa306c27e876b0c9e2b0c4868ee08ef3206460b43b987e226841dc4777934218344a343e98f8e0fa2254caa3092e12a2261c99f16390fbe26183ee8eeb0d9c72443ef84660fba1e7cbcb0ed50d1608783cf06890a964ee82a485b70b6c14a477399661962276c5dd09d91d7e551813106991d36405881d15611d2615887188e5f05cc0a286f6871b39741c68e5e8e07269c310858b18b51bfe3158ab68df318ac61346ed8b3e3ad2001cec71dbe3b8476b8ed912223b2c23b80028717135c3d58a7707660e2a374c7ab14ee1a52336ccb30285196e3e3866c8c23153432d45e78c22179a370cdf1153a18ac3cf41199546046455083fd11590b166ee82c487171f0456b854d17320e2c76f86388d4f1cfc3d288d90d2b164456b86918f822e64336c54d1dbe196e1aa86398c9e13f205cc5ef1cd202e21f9ce6707e518963b98edc8c3f18e43e1461b8c723b422feca930f85176e72b8e6c8baf39543d645bd9caa39b2005c00b0f0916e63c087848b2f002c3c1454d9e261dd2290cf130ef513f67898776892702142dc447995062a92220cbc91545051e0a38a98835720ac550401d803a06aa20dcacd11d108de2908236865312b434842f382860ca2146c28d15310bc617982f0803f009400f4415902a1b82207c00f14e1100e188881a82cf2ca454c40e582ce0392175c2eb15450ebe64d8aa2856f0adc32d412f8ebe175a090c403025d047608e8120862f27540a842b78cb2290a157c21d090109ee1fe84b1092501c6038828e82fb204430583c8823304645514135855e2fda096cddd0e05048e5db8e3c82330f0c0968417051212c4208841507fa31dc2fe8aa5081229541c4817d14820ebc09a83f115a623b42bf87ef02321ac460786f9024620ec15b884882fb0a2454e89a7025a104455284170bfa29541c48a7d1502102463b83fd082a104c0be810b09621fbc3588c0f13ee1b2c41d879d14820c5c09a8049139a0dcc5318119024609ec44086f9056e2e1213dca9d04f620ec4fb86b10fde2314442847911061de45c280950b7a233215bc7e10fa62d4208cc097023109ee54e89a7056e103c143892d04f6116c59f82db17610e0654e89a70a5904b6258817d025a13e215bca9d134e1bb20fbc3f9127105f654d828902fa0adc57b8131070105f654e817d15360a240fb8a890b16187c2f841f788222a6c258817d0fde233c3f480b7166505f60be8a9b03ee0ade258874d05120adc20881310ddd0ade5528a6b14aa04c427c8c77082e299c36241f795362a740be828903ee21bc43982b70786189430d8b3309fa2c5a15bc1310be20d340918aa5012e0fea0fbca9d03ee2a6c40882890bd2269c3a684410c162c4c44d863d0c822f0c63687a7154a106c2088313056d110654e8a9b10220a242f489a70e9a048c2f887e10f96187c2208a6b18da279c45587e508921a9c0b986fe88830a2454d8a9d024617c4312817d154a2cca0fbca9b051217a4258817d0e9a07dc312861b0c3e0c9c59984fc83ef04c42f881f7024611045528c6d151e23b464f8bb489fb0c5c5528a6b0fd62fea264c41709f105f654d828915ee1044541817c858b37941628e3c898b25fc426448589363ad21e4c5850ce219b21a9ca9b1a361a046394289954622b41e48413082a15041fe8aa108222a9420b8c0f1076210452a86b10d961d64209841508a6164c27e82890462204440b88070dd22a6c539806f164a165c2ed805106a62a74262869487930f2454d8a97115a2a8c1fe8aa10d621fbc2088aa514aa12c420b8131181e27dc09d857b0d96210424289d90c8e02543a48294879322b45518811152e182c1fe8aa10d621fbc2088aa50eb2295420b8c0f13ee210441d84c904122b2c1848a9d144a153454b860b0b82292c33883c88a9b21244bc854d0b5a2d4c44e83cd076113f63f78411154a1d645418305131e2092264ca970eb22a0c26485c110d912663c38b1288670c9c219420984123342219c3bf13be07ba1a3cc390e7d075e0eb84330e5d098e131880506960d1a1eac8e51141088e24c84fd07aa088a498cc390d0231fa348c51f0d21124e24d84928fbf0c244c04237846e24c23abccd30e9d1cfe6ee8a9d1be218ac5dd47039bca0b122d5ced71db2244423b8356898f01442c784c68a2f19540ce411995421ac452a87f113ee046416b89788917019c5ad8b5482772a5c305813b0e0511be724846e88ff0f945b9446f8fbe041472a430d9c921e9426b4105956e04145c841519be22a746058150811f023c1bf8a8a83af100c237419d9bce37ec53641998c562cea0abcd3303ae34c2011c025004617ea09fc13d027e2d0200dc01b003a17ea091caa30262048a096cc75093a04b2091ca9714ba2a8c0288123153a163c11684c682a318ac2d54123861a) (ReplayFast.packedGroup 6 0x38f43b582ad1166176c77482130462286c60b8d1d0bca17bc724830d181202e41d984ef9d76186c27745278c2e332228eca970c2e15ec4fb887112fe14dc35585130c260d720dcca9d07d2039c54b8a9915361adc40c85e310e225fc54c89f7160622cc54c8a8710e225fc410857b124e06e446643e9998a30ac6208a97141a19341f4824b1ce60c5475a8a9d0c5638d43be8d07057a201c1998d4717f21cfc6ee867b0dc2150c6f88d0f153232cc34c83d7135a1b6c6f38bb71c7a1dac2ed8ad70a3a38d454c86011c920c3476384d706121d3c2c8816917321f1c56187711d761f3c3128ee10a4d147668e85ef190a3aec30d84d70f561dc42c887cf1dc23b1c1c887c70c4a149a277cec70f6e1f1c765854d1dc21fa21f4cd1b153639cc18a8eb50efa341c15e88070666351c5fc8df11bba2d2c54e8e350cf61b842a18d0f198a2a6454b8cb30d32192c4d6812d1bca38f43008c251c920c3423786db1d8e135c728859115ae1d3c5cc8ac30ee23ba41f444279d8e0fa218ac31515450e9e4e289c084eb19bc13a431581ce2a7454c8a9713ee15ec18a861712fe21c42fa8c87160627244e289cb0a6e089c3fd880109de2f7c15688b3074e05bc10982311436147454d43a7953a109c54d82ad153a21c41fe81210ad617dc1d38803195e163c4d0870c89df2a7407389f7152e0c54438897f15320d7c26244278aca18cc229435f952e163c30689a1035d06e655481b8862b1edc71a8d07100e343c6a38cc51966192c54c8699135a04b471e8a970efa0af41998bf90e7e19ec3708543084e092c54e8ee91ce62a6434c859f1a8e341c763831506be3472213cee90b3e3b1c54d8e731c6a04b471e8ddd1bca2a646f88b4b153a1804724830d08de135c72882e08717089c29b431592a20c521afc59f1ce62a6426b87ab14ee187c5618e510c02392218ace3517261b6c3b585db09ae1eac170cac30c3d039e5518aa105c205c42a58a9d05c20c540738a9706be2a64551861703162a5c36b8aa107fa291407d8001093609ac1df8029196e109c09c848c81cf2a8418a835f01ce09221afc2e1062a1db454e8a99152e134c65a8a99062a0b8455084ef1ce638d468388071a1e1df415e83330eca31fc39f859707b21b842a18d1d1a4a2a6c1258b4f198a32cc34c864b12a23ba45df812d1c7a0e2a18acaa315320c541af831510de0c5454b8a9b109a092218ac31515450e2e75b8aa11d8e167c1c54315862a13bc55043159c6a341c4038d0f198a32cc3258d4715321a644d6877d057a0ccc5fc867b0dc2150c54b886d15322a5c18a8e731dd238d468388071a1e3314659864b1a8e1a644d6812d1c7a37743be82bd06662fe46f88b4b0e7e19ec370854305c22a6c68d89511056206a18acee9062920ae54e8a990c2e15944388e35133a214c2cc88bf118a2a9c5c986db0ed6176c75b8862862b3314659864b15321a646838e35100e343c6a389ad025a38f43be82bd06662fe439f867b0dc2150c41542e195420b840738a9905c20c54551835f953a163c1df80bd01762a8424d8693070e281407b8803081a100c4ef8c1c862b2a8c1708a9715323ba418a869918561df468382bd100e0ccc6a38bf91be237745a58e350cf61b842a18cc5188228346598631025a38f440d8a9d16f20e4454d43159dd22a6434c8a9718561df468382bd100e0ccc6a38bf91be237745a58e350cf61b842a18d0f198a3104506864d196626b40968e3d062a206a0d7ca97035e2bea18ace350efa341c15e88070666351c5fc873f1a1e3314620864d135a04b471e83d70db61dac2ed8a9d0c56377433d86e10a863adc6f88a9916f22a6c68e824b0bde30243e184d70f560eca170c2e1154500a618a802885c30b841af886f81ca1222426caa107fa126c54e8a99140a32442c788190c1a23544d0854f163606021afca9b15420b8454b824912fe15ec24d8a9d15320efc1848a050c2a163c40c860d06be0ba20dcc1b905211226550849b07fa20a4516848885d3300c35c823e85c32a8455182e105d10c16763880a85c338d46628cb30c96341c4038d0f15321a64603884d04962a5c54e862b1be237743be82bd0b2e0ccc3cb879f0a862a8c61c886f1c6a1cfc54c82e11c6a1cfc54e8391199e3ba47638e731542167c54c869904963adc71a8a9d1a0e202c71e812d177e25443008d1c85c3392426b87a511b220547748aa105c21b5c3f9859f1d6e3b1c1828e730d2921be71a8cc51966192c68388071a1e2a6434c8c07109a092c6a389bd15461df415e833318722a743158df11bba165c3cb879f0a862a5c436ce35025a38f46a38ddd1be22d2c39f8a990d322a74683886d1bba2a643008ee9103521b63e286db1c6a1dac2ed8eb71dd20e44431c4d7102f1eac40b484d95362a644268a9d152e341c4038d0f1a3634945518e350c5637c46ee877d057a165c19987970f3e150c75b8cc519661a64570864b12a239cc1cc873f10c62a5c54c8a9b0c022a72431ce4909ae175c46c859115ae3ba43db87c2909b2a8c6ee8df10efa341c15e88070666351c5fc8e35153a18ac2cb87970f3e150c6878cc5153232cc34c864b135a213454c8a971536180454e484d9bba37c45a5812d1c6a38f4774881a90573b1c550859f1d6e135c3db86e8903b0c2c516481b9bca3adc724830d08de))))) (q (q (q (ReplayFast.packedGroup 6 0x163c4d0860d10520f142a582eb127a126c24b822915960184401848711422184490829d101229ec53f825501f626e42e187130cea19cc1ad88470a1108a61df830902c6148c5b985eb00c602844c983e70452215c08781cf09f6133c0e2844f08a2121a1c3ca530ed21adc3f5878d0f2a114a07bca97153a157409281630a46092c6628c2b18822834326882909ae1df468382bd100e351c33d833317f21b846f88d0f153239cc1248309078a0efc2a58acb10060ed42cd810902420f9c1ef8cb31d6a1a644d683d718161be40ce86ff0f56164407b8a990b1e20640c38791047d03de68e81991c7e29dc56b82eb072a125c56181cf1ca21dd40e240e590522a8424d83fd070e03dc244880301c9049654b8a9d00d633146158c41141a193454c858f0aba135c3be8d07057a201c6a3867b06662fe43708df11a1e2a6c68d860110321da469285291c922fa460586f90f4a172c529812511ca18342728aa90c2e149c1568b1b0fd620f442a82eb0eee24f424d8246824b2a746f885cb15322a5c3008e491032163c41487b709ae351c6628e7304920c241df860f017602f4565880313be21740928a2d11fe27cc2cd8cb30d3208fc2078c250d7223640ce8b41156d103e54c88190b1e08fc763810d081e3ad477486948b972a6454b8aa107fa126c1c380f704d6172c35b8489012618222e5cb09049115760358a9d152e039c75b8c2b0efa341c15e88070666351c5fc8df11bba2d2c33d86e1153a18ac6138a970f6e135c6628a99188228347748cb30d3218c41eb812d0db61bfc71f87ab14ee0ecc2ae8a990c02206a2aeca9b1a3a092c2ec83f50f85039e42389f718a101ae5518a4d00d62a8a067c60b102a17ba05cc9a110e2033a035c5f71536157405c806b152e039c54e89a103de20a40728a2d153a2a642c788150b96268454186190c2e14bc48a82eb0ede062c01d8b97127a1fac42a89f5129117de05c806b15322b8454b455d95322a7407380b9152e01ac30c897f10e22a5c3f986d70af627dc0ee835d04ba1d8c2ae4433861210ca2f7c5df0cde18da2edca0d07510b86534872080d702e454e8309086601ac72484d71ce638d46f88a9d1a0e30ac4038d0f0efa0af41998597198a2a6454b8ddd0c561e5c3cf85430f4a0b8454d8d1d18fe092c692873f11b23104506864d0a522efc0968e3d1ca22b0c73983911dd23b1c18a45298d322542248cd07171627cc4a886511725121675e861b084d0b8605c8a99101e135c0358e491c6a30ac3be8d07057a201c19985971bba1e5c6f88a9d0c561e7c2a187a501ce3ba47398d0f198a2a5c65987c90d32192c6038c410b1e283430585290c622534763839902a204b44f988d91c7a3944170406b861202e4035823d064d01ae54b8a99153a039c05c830900d5000e561800280d7134c655818b0fe61b5c2bd89f716c21a9451a8b15031201ac51188410ac608f42da400380062ffc75a859f0cb5000e75d861b0372000c30840b981722a940b78490862b2b5c1fb861f0dda13ba170c7b705c1098e56b83f715862ffc30f87c70b3e153475a8355000618e205cca9d01ce098c55180b9152e0c5415684e5153620a42a543159c6a30ac3be8d07057a201c1998d4717f2343c6628cb30c962a6434c89ad02a237c405c8a97141a31041eb819d1c7a135c53b867b0dc2150c3d583151c9239441fa83f7153a039c1318aa30bb626843068ee915462a6446a881914423b1c4f987b705d6121434845db9536347412581990e9e0fcc1ca8eb509360baa272c60d1532163c30b8aa90d6e206458d89290076178c3bb85270fd621521cacee909de2a8a18aca99153a2a8c05c8a970c022a6c18a88290a950c5654c8a97153a180454d8aa301720e5454d81630462018c10980bb017a20a4291828f062a13921cac3950bb63ad424d82ea8bb7351c6598a990d3202e41318ee91c6a30ac3be8d07057a201c1998bf91a1e331432589ad02a237c454b8a0d18820f5c0ce8e3d09ae29dc33d86e10a861eac54c8a9d0c02347454d824b03321dac1fa83f7134218342c780e7065e28844f98ec70d21152e09b8a2d100603921cac41117ad0c560c8880884c72a8c71a8c2b0efa341c15e88070666351c5fc8d0f198a32cc3258a990d3226b40a88df1181602e41df8e730cf61b842a18a97188228341eb819d1bce38f412480bb017a3ba41318ee91a0e02e471a8c2b0efa0af440383331a8e2fe46878cc51966192c54c8699135a054418a824b077e37c46208a97141a0f5c0ce8e3d1ce619ec3708543153a180468e81990ed6176c56b84d706121eac56183b507ee13bc1a88eb504d62bf2131ce4908de135c18485d71ca22b5c56183b507ee13bc75a8503072a1a4c13141999be2066454e43e995322eac54e4315817238d43be8d07057a201c1998d4717f2343c6628cb30c962a6434c89ad02a237c460583bf1ce619ec370854301ce2a7454b8a9b1a36180461288191c9206746f38ec709ae092418485d71c7a11bc3db860f13be39443468a21158627cc774861e817302e455141b99d8e1f1a05cca97153a0fa43068a0d188206e40b1824b10e225fc18a8eb50c5638d4615877d1a0e0af440383331a8e2fe439f8ddd0cf61b842a180e71be2331454c8cb30a3a1a644fb857b16060d7c318822707ae131409686db17be) (q (ReplayFast.packedGroup 6 0xf7402b4353952e2a844998353153222b2099c13307c10f2656588d686a72a5c1e4862d154a2a8452a8a9706a61abc20b8a9915462b2c09887370af61b2a1e4c93315410d4e5518acb152e2a841a98aa311ae24cc54c43539546105c1a9871915960f221a9caa1152e24cc54b8a0d1a8e377468d8c2b0efa2a6c340800b0abe1c6454e862b1be21e7c7248ee91546105c7398eb5198e1dcc62089ef18c228ec1a98ab5169637940968c2708de0c341d98ad70e26263416384ee8e2739cc6ee8d4718561df43b98a97141a31046308ab51bca37c44f78a3b06a62d2c096846f15ae2a743158d1b15361a04005855f0f3e309c1868eb5076639243168ee90e9a310454b8a0d1a362a6c5508aa5185632cc23689f7193e22d45f38c231c6a0b1c36d84d70e250f263168a9b154a1d4c3f08e3515362a843168aa5152e1dd440c83c88eeb2a5c5068d471bba346c615877d15361a04005855f153a18ac6f8879f0a8618b45528a6b15421d4c7748aa31ce63ad454c81310f96310462488fd13de31842c288a714760d4c55a89f30e7e04b432b8e3d1d8e19fc34a474d952e171c4a0471995462b2c668427584ea2a5a389cb8f0909112e1168ba280bb3b5c76c844b08ee0172386ca9b0f4e22ec2f488190e322a6437d82b08d972a8436589f7012909d62e382748df704c455f46f99092216c14843fb99560fea285c7590fe2182c04b8b2689c72a7454b8e3d01ce38d225dc4e30a1612ea1e4ca9d0b1e2a6c3a98a6b012e269c65588a7089e27442be83c90891108654b88bf088a296c21045778aee176a159ce4909ae0aca2e0c80311fa2e92253c67f15ad125625384950d9d155e54b85c10aad1bb62cf8eb48d6f1dac5fe467f89ae29da32bc4d70f55193639386ab0dae31ba31cc99f1135144e4fb85630a2620ec5c2452985ba14a45df41a3846a068a31bcc2b17122a5a1a0cc411966341c615873d0681136676b8ed91086058448889e90e9a1362316c7b7154507ae6838cb31a361cf454d8b1103d50e2e54186d9109d068e0d181a501f60e2a2cec5510d5614da25bcc2b1882117a011ca9b049634746838c2b152e31045c4873d0cae008a11bc4b7046d04fe54b860b0fe62d5a011cd0717ea30cc011813f0b3906e611681b882b305641fe8aa288b305c40b1816f08b1189620683bf076d00a613580288c372a841fe8a4482cf379c0ce81668c2713fc0cc45df9856177a308c8df153517ee55183fd115909665508259176517de30689ec8bbf0e5c5608d071966196468789ad0bbe04f424545ef85420a6a2efcd07185632cc32c8d0f152e0e5c31689ac8ba7182c2e945db8ce211822ecc6711579174e408868c8ba317444018cd08b9723ec66544618b0a11822e4ca25150632d408f89988b873794096840e8b4307ac36d4243952e15ec12142ff953a12fc02782fe83a7113c54d41cd8a46058c116810b03a607322cec9430f8915761df8bee872f341c65986591a1e0adc1cb84e48a6b013c47f44e5937a285c2724529942e122a272cd07135a26f4328848a830b0c242818ca5030a0a4a267cbf51866008c09f894303d50d066ee8df3153a076c133802100ce2d6c5f5829f0e95076e6208df3153a30940ed40c19be62fa448980c080ff140c03f837f06120d02200c2bd0b2d09660228aa31542096425784010452200c668425995422a8c0228259099e0ff4200854b0ddd096612c8aa0899f1df468382bd100e0ccc54b804515462a6c54c8ae11a8e2fe433d8d0f0d32331413c89ad0f32310468d860d15420ff477483af1bba32cc6f28c25187e119c5db84010dde28b430480930d6e37cc0ed8e3f10362a6c5078051192900a61df802889132a5c2bd85d31852084a1c3ca2d0a550d962ef836483b7341c6158a9717960e1c09f82a115fe076a1c8cde51be637ec1c8440f9c9238f4237840e88a3168437d8ab0889f1d9c54643879a0e2f2c011801b0bf607a41c343a998562a5c62085da8723341c3fb80c0870f2b041d44279985609e454b42ef984e119c17789d282cf1bfc22740e597d61672022c045149a2a8a035cc3911220e62022ca9700d60e444c680e5070e2a7454c87f30dae059c073857b154201142c7860b107e2d5c2e4893d11ee2744502854e87232a5c1c380e515322a745708432870f2a8c1c38a9b07210e1e54c80e5102a2a5c3058a9d0b1e01ac269848911ba227c4d386730cea0a2c2f2838714a6114448f87eb14fa1b1429a892d14020e021c3c387153212247638a97153a0394035867f175e39cc6f88d071856201c687877d057a0ccc63f8a9b049634746928a0d18821fdc5df8c0b025a1bfc2cb83d90dc21be47748cc515423adc2cf86e91c7e1b6c34c87d8891337c468388071a1e1df415e833318fe2a6c1258d1d1a4a2a5c3fb8bbf18160e1c0968ddd1bca11bc2cb83d90dc22a7437c830d00d603945d78e7315ae0fdc77480e70f850e1e54b8a9d00d603941c38a8308650e1e54e8a99122a14bc3b78387086511463b6876f19562c52227ce4908de175c34a442795ae39245c783d6881f39443c043d79d7a186c18683f7084d0ca61f38328870f23946264229826e2bd20dcc139017a17aa092ceb7102d03960728aa281ef3aec30d81b90a9a0d5450384fc81cb2a7454b8a9900d6157407b88e5024a1edc0728617070e) (ReplayFast.packedGroup 6 0xff445641db8cfe135c32b86e9062a2e2c2d086b68357048c55181ab19a1048e0178d471546015c31681db153a12bc1148ee91d8e377454b8cb318562e2462085df1bca37cc6fd877d1a0e0af432c833317f230fc200855f1472119c5068e730af609641f2828518fa04941718031198a048c5f08325099e04143d581d71c7a1ba453b8eb504c600243b58d1b0681076e54e8aa3024a2a620ebc3e51c6a17e41848acb10060ed419b850c80af2a8c6ee802f1a8e310454b8cb318562e242ef8de50efa341c15e865906662fe461f8057025a11bc200855f1472119c1868e7304b22a740738e49058e18b47638ee90629015e1f28057154617e40d5ca970af600bc12c89f70326158c1a780bb061212bc5658ad9145a13e2092c13105fe014a02bcaa3152e37740178d47188232cc6158b890bbe37946f98dfb07ca1df468382bd0cb20ccc5fc8c3f0802157c51c8467061a2834739857b04b218b476384af192a0a1401882e300a2015c551813105fe014a02bca99198a133c2378ee902462f845f587850c3e3ad43a880091a36015a091c67113f6107a029c4af128a08a402940f18efa341c15e880706662fe46ee8de5187e10042af8a3908ce0c342c88ec704b237cc1c8846f15ae2e643e3854d06aa13f43278edf1dc23b5c76c89111d9627a423b84751d760a7c27f87f701e1015e68387f71726015a078c74b0ea1015e6628a991bba37cc02b401b850a00c2001cddd17d2379432b859100061a6c0ab89111726048c40540039be6030471e8a770dd22b5c5f084910006006c1e7408595ae0fdc5ff865a80af076c5e580210e6a0a7a029c3e5173500be54b805312fe1ff42bd855701e22a74438812500ae00bc0428a970c1a014a042c1dd15460ff4042856f02f20ab445988531916163c29d848f0701021654b87fd153208b404241798ffa0bf454e899d10e211142c38599165e214c22482910d46173a078c12501e200ba092c62d154a015c54d8a6b0ea6014c4778a9712fe00bc306899f0bd22a8c3fe857b0e1a15440928aa30c1a2a6c2b88a99141e0f9463e4125953a21c421088db04de238a042ca970af62a6409889d70df60d7435487410ded015e0298125153a015c0178aa3152e1834645897f07fa22b454c86170ffa15ec4a081dd0aae021429d8179061628b4379412580ae00bc078c0091545015e31680530356135c7248057183e2a5c0788ee912661a646598a9d0c56351c6ee8d1b18561df454d86810016157c4f78a3b17f228e46f88b4b184e2a5c4b788931c6a1cfc46c81251ca238f40968ab517122f0202bc05303562a8c02b802e81e300bc02981ab03ae2a743168aa515460ff454b861712fe1ff42bd855715360d7c3068c8b11ea03c42c7853b0daa153c5dc41d780a606ac0178aa300af12bc1fe8a9712fe1ff42bd855700ae276c3678c450e4e32b401c8a3f0aa106ae54c802f154603c625883fd026213e2075c5711531015e55186ef095e0ab4625405381d62a743158df11a8e37743be8057183e27bc2cb855f0f3e32cc34c80f117f22d2c61381ab1dd2014c75b8e73005e18b42368ec71c6a167c39f880b1c7a04b46158a970c022e2445b41ab9a8e32cc02b8c1f0d3203c45fc8e4901d62a743158df11bba1df44f785970abe1e7c77480531d6e39cc316846d1c6a135c2a187a50b221cfc46c8ad70f8503c63be89ef0ca618dc5e040eb805e2a8c2e884af0451015e0178bb31531014e54b8933005e2a5c54c813300a62a8c5bd80bd01761a4c456405380a62a6c54c8a97026618b455287530bd229ac0178aa3120e0c2c1fe84b10856075c2e08ab280a72a5c029862b00ae24cc54b8aa3032637c44ca898d141a310471a802f1a8e3774615877d1532331c099866d13de31842cb86530abe2fe43cf873f0a86195c05a88d7017a2a8c05d8693120e042c185843d057502d672484d71c6a351c3be8c410cda27bc630865317f21cfc46c8e7315ae0fdc7748a9b1a362ad409682c7090a1dc43a78cb30db6308413380210309015e54b893300a62a5c54c813300ae08b45bd82130c1e089c44e8275154615ec35889f70ac6191c42082950e82275a02bcd471bba30ac3be8a990ee627bc2cb855f152e28346208c610ca62fe451c8053005e2a6c68d8ab51bca30fc233830d0ae204b42378e7315ae0fdc0178a990ae23ba454b8cc71c92351c3a68cb30af627dc07385631c6a0b1c42084d7090a22d43b88c2513c1014e54e802f152e15c44998a98805f2a5c5508933152e0d4c3168aa1153204cc0298aa300ae00bc5044057954a23bc52a8a9b0ea629ac3628417115900be5518a9916f60f2401740539532014c1168a97154204cc316835312fe2dfc109822701d6089c2918a9902162a5c550897f154a295414284bf191602d44fb8aa300ae2a42075ca9d10e215ec35889f706ba1bdc3a089d71545015e22d84170355014e54b862d154a2a841a984d71c92014c54e862b1a8e37743be8cc70ee627bc2cb855f14762fe451c8df11696309c3d2887112fe208454d8ec71dd21d4c52a8eb519661ff42bd86b113ee039c325825d1c6a16b4488806717822ad42e1405395320d4c3168aa5154227dc3588a970af61ff4099897f14aa1bbc20b8c9f0d961542017c0bd153221d41168aa3164a12c44eb868f005e03c407580530942))) (q (q (ReplayFast.packedGroup 6 0x38d4763893109ae150c2cf86a680c3182c4088aa50eb20a240988a6b0be217a404b817d0b161fc42bd8abf05ae0a442d287a705621e8a02ecddd18561df40308c1f13de165c26f8797152e32cc5c48699131228e4017825908da38d42a180570e7e34746208a0d0c5a2a847748a9b1d6e39cc02e8cc5074a167c0968e3d0609018654c805d805e2a8425881310a55015e0118208806f2a5c30585d3108605844f985d91132266c4d587ec805f008c01786d7152e1fcc32689f70af618b45528057153a00dc55485d30b1e134c40a87c91446169442087e50ac60fc452f4037805e015c7398a970c5a2a9401180371c922a7407384d71c6a37c43158ddd18561df46208699141a04d44f7859709be1e5c3cf85430f4a347454d8ee90af632cc5a48b8905e6341c0228989180e117c125873f177e23640968ad7058e0fdc27785fb1d69015e0118208806f1b5c3f9864d153a163c06783e3134e00dc22288510dd6128c352870518dd00de305858f1956269c2b685e50df100c62f383fa805f2a5c0178a9d01ce135c0188e491c6a30ac3be8a990ee627bc6208a0d18c2194c01b8d1b1a4a008c1448d07096e0e6439f88d91bba165c3cb8df10c561e7c2a187a51ce62b5c1fb8a9b0ba63ba454b8a9d01ce28346638a99185632cc2fd8eb509de0b1c294812c806f2a5c0178a9d1532008c0188289039a092c68380e709ae38d46ee8c2b0efa331c3b989ef0b2e31045068c610ca61e5c6f8862b0f3e150c72487a51ce632cc15b8c390e7e236456b83f70bf63ad41ca82c7025a0b745df848b096e174c68e4031952e00bc54e83090046289430589f70af618b4552823d134e32ac0c58031005e2a740118309153204c411689a7047a2a5c30589f70fe612c408584c70a4630f40e0805b03960d9c42b800507621f544ca87ae80632a6c6368c31108227c2017c20900472a8c54b802f04b2008c0c9897f13ee15ec01b8057004600dc36c802f152e09640c9862d154a00c454d8aa90522013419c4057953a0114438835f098a015c5ef8a9b11661c2c50d404d8306206454b860d12fe27dc2bd83e518fa2644330863512c2013202bca97004625fc017825913ee15ec46b85bb00c2013612e859c8063015c1f28285095e2a5c0178259004600dc026803118fa148c306897f13ee15ec00f89c303460c241b8823501260edc1508103190219ac0308ca8809b0f9463e8523050a12bc30689f70bea26841a78229138603cc42b854b1006018a01bccc700ae351c615877d005e341c15e8cb30cb20ccc5fc8c41152e2e242ef8ddd1bca30fc200855f1472119c1868a0d1c92008c12c89f7012a2a6c68d81eb176e11bc26b807f1bba00bc6a38c41152e32cc6158b890bbe379402b877d1a0e0af432c833317f230fc5068cc7012a07ac5db846f0802157c51c8467061a392468d8a9b04b2008c54c813100ba0f94306897f13ee15ec43880e70bea2684643825d069e231c4518309006e295c0268a5b054211f457c8afd01260e6c47e8ab880bb0d0460683f709620a141f280310c5a017203fca9d1be21b6c315887101ce17d441b8e3f181a321c71a834f1ca20fdc463874f07e63ba41eb84ef07b63ad4133802100fe0a6a02ec30907ca0a1454c81311d8e3ba44d888751d6a01743484095953212c4098802f152e008c306897f04b227dc2bd822d11ae16ec4ec848903ba226404a81231531025654e8871098a0c84355809505621b4a02bc0571545064e4fb883b0be5015e02b8a9d07ca12bc142803105c60c040288023152e18344cf81930262316c4a2820a83272a641298a9b0a4609142918a970046183414283e512fe00bc12c89f70af624dc1bb82fb0526215c64380050462018435a859c83232d9435940f386222b6202bca97005e0964073862d154a008c55184d71a8e3774615877d1a0e10042af82bd196619641998bf9147238d42a1857b10e227dc445899d11de03cc54b802f04b2008c551830913ee17d41a78871190e228c2578ad900ae2a6428e82270452200c10686b50a9608c43c58a9a81e7011439f80f30cae31045c4860d0c0228345c085e90bbe331c7748213017a29ec26c812d1d6a07ac71e86db0cfe1dac1fa83b31d8e1a4205ec3c91159015e09889451891008e01780571546008c05e804501e72a6c116837907920da45d640bd804602f45518a97005e09644d389f70af60c240c983e519a2158c63d884101e62a8c668805702462a6a079ca990b1e06bc3b185db19722f7c2578acb13b5008e01780571536351c05e8aa301e62a5c12c80e709ae2a6c1258d07196619646878d1d1a4a26f46ee877d057a0ccc5fc8e351986392446c8de5187e10042af8a3908ce195c7398ad707ee27dc2bd801f0326158c50688410046250c1638ee9072a109c75a83a90ae23312079c0450262235c0dc8a090432087c05d8a9b046e08b42918acb09622e8c0ea819101e60a0c658846501d20b0a05ecaa300ae2a7466880bd07ca2a6c257828500a62b2c018854b03fa096c0e341a3953a007c1f284af0a460a144b98031065a0cd40d1412395960aaa02bcee9005e351c54b8cb318562e2462085df1bba1df468382bd0cb20ccc5fc82590246039c71a8cc300ae18046638a991546379461f84010abe28e42338a0d1ce618b476381ab025a38f40ed8eb50427) (ReplayFast.packedGroup 6 0x2ad40968e3d05660fdc5068ee9154615ec4fb8047009a2a940018a55152e15ec0178a9d004605c44bf82a910e232fc30683a7152a114c3398632809b39cc05a82c7132a265c24285630b8e025442088b5184a1b6a023c00309ae39240178e351a8e30ac3be865913de2f8c5fc873f11b22a743158df11bba346c54d86810016157c3cf85430f4a331c3258a9718820bcc55a812d1c7a0acc1fb8eb5009a000c54b87fd005e2a744bf88710c1a208476381dd008d013673982c709dd011e4f98690805f2a8c017816f004500de72484d711b100be01b802f1542008c2e8800f00da014a01bc02f15422a5c4bf8003095e0ff42bd8c450ffa155c07585370d521a8c01c825d0aa100be017800300462a5c01b89330612030446583c1095e08a414283e5154a29540b88a99026621d420b841308a614944b9836b07de011c0a98af310d2013c23e8101029900de54b8aa5000629540118933154a05c454c8875082e104c2298aad15da24d4480402f81722a6454b893300072a8c526804d153a2a5c12c80e7009a2a74017800315062a5c4bf82590b9603c2001caa31a0e008c0b18d1b006e000c26b8e491c6a01346a3877d1a0e0af4022877306662fe439f88d9153a18ac6f884011bba157c3cf85430f4a008c0b18d1b1a1e34945f4812d1c7a0acc1fb8e51152e04c454d802f04b212c4476883717261b6c3a783f31dd22ecc079404d9546008c0b18a9b00ae00bc12c8a9703262aa436c8291009a0ce202bc057154503ce75a84ee80af015c0118a9902da0bfc579887480af015c55140f18af61fcc512851280af2a64011825909722a5c017897f10e20f9465f828500ae231c29a82e4806f2a5c50684b6805f2a8c01780f11d8e00bc0798a97005e182c0018023040e05b42ac899502c62a6c12c8037188208140b782eb127a3ba468d8e490efa341c20082bd1bba02e44568bb30cda2bcc75a8d0f0666012469287970f36040c423857b0ac5040e7398e3509ae17e42a187a507e21a542ec88d917d60d1a079c045041103c654e8208819f211c52986c8805f000c0178a9d004605b40b18d1b153605bc6a38e731a0e2a8c77480c1024a12bc3de8807070e343c3fb8eb51a4a2fa4078402f84b2008c0b78aa5005e033c0228163153605b454b8aa3026212c445688ed15962bcc2ac8297132a15ec2b1883b0bf2061c2f18aa90521033e0118cd101832a8c101894481732a8c43a8acb19a100be54c802f153a0494551402f9dd237746a38c2b0efa341c15e8cc70ee60ccc5fc802f1be22d2c001802302c6346c6878d25152e2834620845f17d23794096846f0c5610042af8a39184e39cc724825903d6039c36d8e35058e135c21340959c923362017c3e515322a8c43a8acb0bf1000e011802f0006096404a8a9b02de2bda04ac163004501fe35d85ec80c70bfc579402f8046058c0018a97005e01140b8816f040a07ec54e8aa5153629ac300860b150a17c408680510b660522017c207005d016e55281910d81015e55180f3069e225a001c02302c62a6c0018aa300ae2a5c300860d141e014464a400380ae008c0b18a9b152e018c55180570046058c54d816f154a05b454b8819089e000c47981890afa0a5c2c482cb15e617e410186ee8007377454b80570046058c54d86011be6351c615877d1a0e0af40b8825902de05ac552881911760b7c55184af000620645518aa514d61c3c43a81310a92105c47689a900b61b12001c80706662fe45a58a0d1882346c3fb8b6f1a4a2fa46f280c1020a10042af8a3905de331413c81d71dd2000c3078cd080c7180454e40039d8e2a6c40c86011ce6346c29883e5000617e40d38eb480b717a440c870f0e221c1c2a483f10bf2183c3358b3910f2234c1524057804605bc0b18ae904b205c454b8a9900ae018c54c8a97004605c412c816f02c62ba40b680571546016c43a82ff15e5018e54e8aa50c1a21c45518131096222b456588ed042e22ec31c84c480c3135c1fa405b954a2a8c25c813111da18344bf88711042251410b857b117618e446640579bba351c615877d1a0e0af454c877306662fe402b8df1169610042af8a39153a18ac613802302c6346c6878d25152e3104506845f17d204b437f8a9d1546269c011816315362a5c0b681311dd205bc12c8e7315d22ecc4568eb515962bcc10b80490d160c945f084e31d8e1ba202bca99154604c44a28cd0805f0f942fc4023954618b40118057005e016c54b8ae11549016e54b8023005e18b4552805b04b2015c5508a9b00122a745418415017101763d2878280b72a5c3168aa50046015c01781930715015e54c802300ae0a24316802f152e2a943ac8409154a0a2466788751539015e12c80230c5a00bc02b8a97154a064c02d805715320964011862d005e0a1454b819309622a9454189990b920a641f282d9009e2bcc43a405b8b922a7202bc259152e008c017861912fe18b455287f313ee016c011802f04b22a5c0c9805680b72a7443882430dba1b7c65a405793ee2a5c3f98a991536042c258897f026208b4291828d194e072402d804f13f2001406687af05ee2bca017c02f154218b47398eb704b2015c02e8023152e2a7409d80611dd22a743158df11bba30ac3be880713de165c6208a97141a2dbc32987970f3e2a643008e49198a32cc34c846d172a)) (q (ReplayFast.packedGroup 6 0x2a5c5528c650dbe1b7447a402d9536058c02540239546011c6a38c2b0efa1dcc4f7802d1a0e0ccc5fc867b18822a5c50683970f32013c54e8df1009a351c615877d1532331c3b989ef005a341c1998bf918822a5c50683971816000c13d8eb5004604c410c84b11ce63b1c774858d115a127c56583c9041615640f58233077615840b34053849220a4401404f80062a6409884b1008e014c2c68229128a0034008804e80c70c241df813104f6092441483c504320ed45658cb110060f7c1f386f3092e041c18e810f15662bf42388b20808f2a8c54b860d008e25ec2668aa511ca00b412c8a530046351c615877d1532331c3b989ef1a0e0ccc5fc867b188228341cb87991c923b1c00184b1026209ec54782191d6a32cc774858d095202f424f8a9b1a3607ac40f8de714f629fc4b18c3f00c6000c098894508fd018e4568467153a37c456585d9033a082c4f9810508de08cc2eb83b30d2230341df8309132613740f082a70332019c45a804302aa1bc2023caa31a8e30ac3be8a99198e1dcc4f7802d1a0e0ccc5fc8c41152e28341cb80471be2302c33d87991c6a150c72484d70f4a0c2400183bf00463b1c098827b078a086475a8ee9115a02f456581eb0416264c6f3819d04661584207404780062a6401180471545012e54c8a9b0896042c11681cd0c5d011e1df826508fe0f9402384bf050a04c441483c5159632c410c8803092e03d41ba810f09b60bb4287804a80472a5c5068cc704f231046a38c2b0efa1dcc4f7802d1a0e0ccc5fc867b1a1e058c68d8d2509ca1e64011804d05de30fc0f58de680472a640428022809b2a746f887c08047351c615877d198e1dcc4f7802d1a0e0ccc5fc82791a1e058c68d8d2509ca310454b8a0d03d6379c61f8cb31d6a2a6c12c8e491d8e000c0118e73009a008c0018b04809b37c40ce810508de175c7748063009a3b5c76c8b8b0ea211d44f4861280c739242eb869511b2135a011c02d04b22a940118a530006351c615877d1532331c3b989ef1a0e0ccc5fc82791a1e058c68d8d2509ca310454b8a0d03d6379c61f8cb31d6a2a6c0b6816b02e23924763860d11ca25ec5518ee917ca22b435686c5099a12c4098806308262b2c579807314f629fc4b18a650bb201241c289f317d6013c6f8819d020a017471f8199116a010c45f86f0809f0a141f2812b009e0b241724023805a000c6a38c2b0efa331c3b989ef1a0e0ccc5fc82791a1e058c68d8d2509ca310454b8a0d03d6379c61f8eb502d6392471a84d7077e0c240af87a5006e0ecc04a84d71c6a00b40018d470efa2a64663877313de341c1998bf904f2343c0b18d1b1a4a13946f38c3f153605b40b582591d8e2a5c3068aa31dd222b4098806310522b2c57989a10bb2252c0248df117c2008a04ace73160a0eb456b8df11006067441482c71dce03da016ca99005a2a84042caa3096204c41fe8486805b2a94042802d010a2a8c54c84b102622a3c551848707fa05c454b85cd154a29543fe86b10662058c19586c515361ea43c3877f11da079c5ab85750e5e183c5ea853e805b2a5c2e68aa3153212c40988a8f14aa1ff4358802d0ea630dc1958aa3090e0ff454b8acb161e23b429f857503cd02160428aa515322a8c25880030262121c1fe8a8f15960efc18486d1095223b45b980a1093e30041f3834f021e2bf2042caa515322a8c0988a8f09622a8c001848707fa0efc4768c01069e00ba023c2330a3e0e7a018c233065100be0c7818d137d00b654d8523153208b408581c1012204c420d802d16f5008e0ce840e8007000c0b1802280072a6c54b802f153a021430080470046000c54c82050699000e54b8a9b005e2a740428601152e00bc54e804715362a94042800315322a8c0188aa107fa22b2042c003008e0a2454c802f153a2a8c54b893315420ff4042830915a2008c1038205164616d424682d717a50216023800305122a6436b8a970fe200bc54e802312fe18644388243040a1bca036caa515061c8a023c02302de011c2368002809b2b5c1fb804c80af2a9452a87eb08a5013607b86ed0109011e551802302c63ba40178e351a8e30ac3be8c41152e28340238a9d153619b44f78be317f21cfc0018c61156a04b471e867f0c5637c46ee8d1b0d02002c2af879f0a86195c5528a6b004605c42bd87fd00da32cc26b8ee9005e38d46a38a97008e2a7454d8601153217a45528a6b009a39cc02b821280db2a8475b870d076601b47398ad70f8501b62f48a6b005e2a744d38003152e25fc47788710c1a154421088db04de223a02bc003152e00bc6208c2b141a2a7454d8601198e3ad4763877a809b27dc0018a970ffa15ec54d802f153a008c0b8897f10e218342d8874906b9011e011816309ae392471a802f153a18ac6f88d471bba346c615877d00062a6c340800b0abe1e7c2a187a5196619644f78be317f21cfc46c8a97008e24cc75b83b318822e241798ab5025a38f41598ee90f85011e7748cb31856331c32584d71c9200bc71a8d470efa19644f78be317f21cfc46c8a9d0c5637c46ee8d1b00062a6c340800b0abe1e7c2a187a5152e31041798ab5025a38f415983f70f86135c724802f1c6a351c615877d196619644f78be317f21cfc46c8a9d0c5637c46ee8d1b00062a6c340800b0abe1e7c2a187a5198e192c54b8c4105e6) (ReplayFast.packedGroup 6 0xc0148aa5005a2a0c011804b153500b6551802d004600a454e8aa500062a5c6678432807732ac633402d800600b40318a9a805b00b412c802900462a940018a11047a0122016c02d15362a5c0148023000600ec5508045102a2a8c3ed849b07fa2a7417586cf0dca269c145820503fe12ac2918594808b00ec550800302b22a6201dc02d154a008c014803b00061ac411e8aa314aa2a5c04b860b0fe20124193805d0bf20c441f88a2d05d624f424d80451532205429886d71942226c4ff8270808b2a6c0b18aa3115a042c116884b09a2065201dc02300522a8c5528759152e23bc541806d15de142c22b8a8f153100b654b802300062a8c016802300522bdc5528a550bd229ac54b809700062a9411e80490bf20dcc1f887eb17ca1442016caa10fb6126c54e8601173e2a62014c029005a11b412c402d80762a5c016804512662a62025c5231546058c1e2804700a6157425684a502120f7c1b381cf038900ee01d8aa302c604c425883c9090d00a601d81630006012c55082591546186c0cd8197077e00a45178bd915b9012e54b804b005a2a64499804480972a8c01d8163026212c41e484868077008c54b802d153a2a6c3008a990076019c0428aa0807700b40118a97153a2a6c300800315462a64552804f00462a5c0168a9d1536180454c8aa302622a9401d80030962121c56585eb04661634115838d134e08c434584a9078a0efc0428eb518563104506866d0efa27bc5f185971a8e2fe41ec86e11c6a150c5508a8f009601340a886571be2331c0f5819d1c7a19fc1d98d071dd232cc2f48d1b1d8e29ec53f896f0c7212d44f9869107ea1dac18489930e8e078415380430331019e0118aa511ba2a5c0168a9d0c022a645358a53154604c454786c50ece05c454b860115322a8c09884b1090e02143b488dd0bd229ac4d388ed15961f446248b1f0d16162c2f089b90d56108a025caa514d6012c565804880bb02ec5ba404d985631041cb404b954a1d4c64c402d805a000a01dc023154a00ec46e804d04b2294c02e804515462f94456881f08b2012a02ec02d000501360018023009a2a6402e8aa1075e2a8c24d82eb027204dc1fe8c9100762a742c789a7152e1ff450285cd081a32ec2bd853f0e022f4452d860f0c91017654b8003004601344998a988077000c01d802d1539012618f8048809b2a8c552827b115a2f945508a55071205c43a9804b87922a6a024c8ef064d00ee00183bf00462a94184803b04b22a8c0168045115a2f940278131159623bc2f58b73045a1c0c1a88a9b0a8a2bf443d834f0fc500ee1848023134e2a5c0018aa500762a6c551802d10521ff40258aa31536012445688ef017a05c4412404b9532163c025849b07fa0bac2bd8a05192204dc09c8a2d0e0232ec029890101221ee452d860d0859012e54b8933154100ee0118aa500062a5c535860115322a8c13d8be50baa2a82011caa300462a841fe80030096008c12c8a9700761834449404b80a604dc56d40238096000c039804b00762a94529800300462a5c4bd860d099a019c54d804d005a000a026ca9d008a01742c789a1096204c4026809310ae23b4334870b0e2a2f942dd8b0b04ee13c2039cb05008e12c402240678076012c0018a97154a23943068a5300461da440c8aa900ce00b40014067953a01142c789a10c2e149c58d84b1026209ec3f5883d10aa23b412389468097008c4998a9680772a94001803b00962a740338a830865019e025803b00462a94033802300762a5c3058adf1549019e54e800308662cf42c9805d953601140b184308097000c016403b9c6a30ac3be803b100e27bc6208a97141a2dbc32985971a8e2fe41ec80730dc2150c6f880671542167c75b8cc504f2135c0118e491d8e000c04a8a9b1a3a012c0a88ee91966017434c85171c79025600180671542098418483bf004601cc54e858f00762a5c40c8aa309360ff41758c9113be281409b8a2d0b02153c40182990bba1a7429e407380ce2a841d7800280cf00ec54b8023000600b44998044805b2a8c257802c809734746928a9b116e26f402582670e760762031c829050a12bc3ff894a809731042ef403b80c600ec54d804a80c70214550404b9546058c05e4049953608b4258824900a62b2c0bb855d06c21f5a01dc03b0046012c54e8a9700062a8c25880470c1a1de4049881914362a945b18131097a2a3c2438829077e0c244b58acb0da212a44c98527093e21543bb82650c1217ac150828f0e8e01241c9404f80a605ac031404b800612fc016403b8076012c54d404d954612c424d83fd0d9d012e5518163017900ee0018aa30962011c0258023154a2a8c09884b10006013454b860d155220642c78a1b0c2e2c6c4d088d5174e149c3f5803b10aa25c43bb87630c7618fc47686ab0ded01360168a9c809709ec5504047954608a4029402d954620a4114894a80472a640118aa5005a2a0c0018aa309621634456820105a21562016ca99000600b413d8aa2805b2a64011828904b200b45528a97027e1fcc0238aa315362a640b1822d039a042c5298a970c1612c40988a8f0e8a0274025820104fa2c3c22d882d1346033a023caa50eca31943b4811d109100b60118aa5000600b45418c9708662a72016caa3153204c4258802300060efc1848265097a27940298a9d005a)))) (q (q (q (ReplayFast.packedGroup 6 0x1d4c54e80b7078e242424d8261188e281451683f1053220642c78a370d3a0fa4384895912de25a4128807509ea120c5194097805e2a6454e8025154a2a8452a86b1016e0f0c060855880ef0f0c2c780b705ea25a409040678d8a114c18f88d080c3182c033402580ee009454d83ff00c22a8203bc02f1532009455283c3016e164c2ac40618fde087403040678cee2dc2030c3c3016e00bc54c808103ed011e24a8aa2804b009455280471685015e05a8aa2808f2a8c09c8a9b004a2a940bd8323093a1152012c0b71536009410e856a804b2a8c0128137027202dc520402594ba2a6c05b8025043a15aa012c02515362a8c0268aa0804b2a740238871004a2a6c55180b700ae25dc322804d0f6a02dc62c83c300de087420b8a2d07f20cec4094057843a15aa026c06f1039011e54d8aa3016e048c10e856a804b29741e18e351d8e351c0178cc515362a8c05b8cb3057e2a6434c880d0fa62fe462f8a9d1be21b840128e490612135c03787df13260f9c6208c6301d203cc0a88037008e2a8c54d80b7024608742b540479bba18ac4898bed056639441fb81330446167c185809d145a3adc2b5852b05d610dc21d821b094a1d0a012ca9b025a0ffc55183fd0b3e011c53f8a7b12d6258c4ad896f1a8e32cc15f802f198a2a6434c880d18be1f4c5fc86e11be22a741e18e351d8e31042c780f31816054403b8ddd0c5615a43d98913004a2fb433f804d005e2a6405b812b153a15a4655875d13ee24cc2c787b3020a03dc08f89b70d3e015c4928a63027a0492026ceb70766013403086db01761ff42bd809700ce036c1568b47116615dc299848f0a7502ee62083fd005e2a6454d80b70d3232cc6a38d1d198a30b432a8c5518a62b040708b8d043a058c26a8503003a037c06e82a7045e02ea06dca9d0ad2025c033817880ef2a8c1fe8223153a02dc24d826b15b628143678139026e1c2425284ad081a18941438403145a240403b8a6f10ca169c27b80db155d04b654d8aa3025a0c4c0b4412d808e29fc53d896b12c625bc1e18a9b016e00bc54c812b153a15a45508cab0eba163c3d989f71266041407b811f136e1a7c02b8c9f0892298c092412b855a08742b54125824a0d92023cd4715362a8c05b8cb3057e00bc6628a990d32203462f87d317f21b846f88a9d078638d40958ddd0e7e18ac0238a9b154604b41898168808f392401b830909ae01bc3ef899307ce011c62080f312262fb415983f701d204cc1858a2d043a15aa099ca9d0c5637746f8802f1a8e03cc4898bed1ca22a6434c8cb3198a2a8475a8933185a0afc4068c5f0fa62fe4370873f008e3b1c68e8a9b013a02442d5875707e503a6291806f154605ec208891d10ca12ec2748aaf10b21b3c5b680e90506118a097caa317721bcc2968139145a0a1c2068804825b2a744ce8d47005e331454d8aa3016e32cc15f8a990d3220343e98bf91be204ac6ee8b4b10e20aa43158e350e7e317c3708ec71a3a31042c785f70db203cc3d98c2d122600945f6867f025a2a8475b859f07fa0ecc02680610db6195462a8c53158221ac10e81630a06007406e8683089212042b582690e4e1aa4156893d0df9018671a8bed00c1041607b86d9153a163c4ce88ef10e2256414885e5025e124c22482fd020a089c0f9412d91de21c452a8cab0eba1acc6608a630bca187460b851906b104ae54d8aa3016e048c10e856a824b24bc16d412380de20a45164121853226842c7873105ea024c306862112b2198c3f588551656113208cc685174d044e532892e822317a45358422821f281451b410b99660eaa083ca990e56160a079cd1d153603cc63841058d522d1207bc5790e56232407b4073977a01ca024cddd153a37c431580488207268459b404992260122080c4af083103de2bc8c5c81cf2a6440c892680933924460804901ce2b5c01b40f582422c32079cc6b198a2a646598699177a219a073c591009902762de809c805f00bc05b83c30ab100be3af8aa5023202dc5518131005e2f9413d8b7307ce0c2425888ed18020d3c2c6849f09520f0c583821d0102063c10780f4805f2a8c08080f301ee2a8c52e8119153a21c44fb875f154a04c41e184b101ce21fc20b8c01069e00ba080c8e7153500be0178b0681ef2a8c25881310a5503d6087834881e72a8c2588131154214aa060c81914360302073cc4f01cd03c6040874309f60d12075c4171159039e55086b113ee25dc2e2893b1371033e1a786be81832a844fb8aa90db225e205ecc4119662ef417c8c4112a2335c22f40bb923609a204ec3f5013902e6012859117da129c02640b5880a2b6a050ca2d0ad502761d9804d973217f4026409595ae2fb404a404f9506213a026c04d009e1e7204ace5115860fdc048cbff0f8e012c1aa84fd00a7013402986ed121901fe4de8aeb00e733346388c8917d101863b5867f00c101b668e8a9b0496002a022ca9d0c560112033c66f06c9009626b80248007000c3db8aa280c7333403540238ec2008a02ec1130221014e7708c42809f3b7c290404d9dbe310a025cee90a99012661385d6808f150c2eb4045984e1e92012c7a10f550076012801c805b08a4551402987b21b82011c07f0521000e0018aa5005200b45418aa300462a642588046804700a4552802d0006008c54b860b008a229464b8a9c808b) (ReplayFast.packedGroup 6 0x1de4bf80ca80e30f0c4df406b816e0f0c2ac4069816e08741e180e880c723fc03840438136067a01fc163042900de0b58ba8804b2a8c00183c7153202dc04a821d07460ff456d849b04c20ab409c81370f6a28145ae8c47153e23fc4c980750f7208c421c868906c2043405181148043000c1e18309154602dc30a80810042087406f8025153204c4258803f1052271c0428be501e62a840ae836315c625bc01b403f80062a8c0128a99096204c41e18021016e087401784810ab229842958b87154100de3c989cf007a30d4475402580062a8c1e18021016e29a453288190b1e0094049878f0bba182401b802f007e04c41568139047e249c396830715e62ee45b587290b6d00fe001821d016e00dc24083c3005e0084184803f13ee2e1c4d2403f95460084012878f1032163c55083fd176608fc2cd403780062a8c0108025012618242f1878f10320f0c04080b710522dcc4e38a2d11ca0bac49e849b15422aa434e803707aa168c293860d143226e442a86ab16a500de5518a2d000602dc10e8a1d07a20d8c01686d709550096001858f10320f0c18480b70c2a020452e821d01be1984331858100fa20cc0f9890f0d061a14343867d004a271c05f8a1b11ca188407b8bdb01c10096017802513fa262c457864507da231c2f78aa0804b18cc0ef8a010581008600180b7012a0874683808107860c246208615006e00940108a99198a31ac40c858f00c632cc34c8bbd199a01ac5df87951a360352010c003012a087405b8aa30262085c4738d1b006200dc01283c30612185462080811a0e29a45328cb3028622c40108003012a341c55188e71a3614945358c411966050c458821d016e04c410b8037004a0f0c1848615010229a4532858f00c626f45df8d470dae01ac04985dd0bc60dbc5d98aa1155200fc3058adf0ff21fcc5b88a7d0c7a19d4228403f878602dc34e8cb3012a020410e8d07185a20cc0f9873d0aa631544708bf3136a215434182a111f22c0403c4021998e2ef403f8d47007e31046598bbd06120f0c0408d0712a202f466d8cdd04ce00840348c2d02b611f40c283431542140427d8aaf054630bc0218a8313061b1a01fcbbf1a66055c50b8aff0ca2018c3c38357091616142aa8631154e15fc01f8c2d093200bc320807904ba1bec550406b806e0094001821d016e02041e183090c2a163c03189bd1a8e198459a8b2280c734cc3c386630b0220cc487868317d500de00180951a0e2a8c6208bc5057a0f0c18480b70c2a00dc4738d1b1966050c19988b117f230e41cc8d471a66055c50b8aff0ca21e1c245835700d61cf45de8c2d0516331a01bc095188200a66838bc5057a31ac1998cc5153232cc34c8bbd00c50096535800314ba37c426b8e35012a341c06f8e491d8e054401b862b00ee37744898bed1ca20acc012807700060f0c55180b714d600bc18480950102297426b8e35043a341c06f8e491d8e31045e282bd0b2e029c6208bc50006025468382bd0b2e01dc5358037078602045518a5d09ae38d405b821d01be3924763813118d60ccc0148c6307ee02441f9874f0db60274156813101ce2a6440c8a1b0d321b642c78cb3198a31040178aa90fd61b0c00081930ab620ec2a58c2d121e29e421780e4813b2a8475b859f0139029e10b80a701523ad4175893d020a0dfc1bd80f118822f1404a8d07057a165c4d08aa30c1a1a344bf85d90f7627cc04e8c6300520ccc20e810b18d503c648780f11a361e54425856b166a2a62012ce73004a31045e282bd0b2e0f640ba83328217239c68d410585d624f400180b717e20c24054821d042e01dc1e1802f01022d345988afd069e1fd445f81050c1a25fc3038b530ac6091c3218a1f13661faa082c003016e0bac49e83c3005e08743fa82170102037c5a6883303e6158c4ad895d12aa25f4136863302322a62078cb5f03d20274631841d005102a600183c301022e8417540a7978a0af42cb8aa11d6e167c04e8c6300520ccc659814280ef000c1e18aa3016e00bc45c882916e6271c55083f1014e04c41568139145a2a6407388ff10322aa403b40a7954602dc5b983e707e20c241e289c70786020410e82eb042e0b4c24b82cf018e034457e80f10c1a19dc05380a906fa217c5d3814a81ef037c20b83fd15e103ce27c852b0eaa2a82005c00b0b2e1a0468382bc81d31eb40c240259bba1e7c01240e19542140c13588870d2d037e55187b681b70204112850103490356662810b1531031631485688183031406a845c817702dc15740b592b21de204bca9d1532163c5bb4095800e2972026ca9d0b1e0ee460282c0805f21c42ac402592262a743158c630e7e236404a400795461edc00380b706122342003caa3012e2a741fe8007154a0aa40178a99004a02dc1dc804d016a166c54e8a990b1e206417440b58b1e206455287530f52040c2ee81c3122e25bc4b48663049a0b8433c838e809b2a744388a0111862aea003c00715461ed449140079546025c0268a9d016a21c455282a9005e2a643da82ad07fa009405b88190b1e0ee4073872d017605546018b7d0b32248423d802f1532280c1e18871154a0aa40128753016e2fc44c983e7177216fc220895512ea256c003838e8177163c40c87530f52070c48b85dd115618145348112816b2a8c3da8137005e2a641568025154a)) (q (ReplayFast.packedGroup 6 0x2a6a012c089149a04c40128021006e2c1c0b88043004e008452980eb08a5009e1848171016e0f0c52e8027082e22b2013c0670a0e00d45528003150629ec53f896f148e2d9450a8835016e0d3c54e8871154608745e38a9b004226840988217096214ac47687f51186009c276871b088a08ec12086cc808700dc5268131160e009401083c30086105c456404381c223944b38955063e05c405b8067192620d401a834f13ee02ec4444037949a04c4012802101221d94541808700b6087405b831f12ce23e447d83c30102266442481f30aa6046c2518aa9013604346418a51008612c40fd814e804b2a845d94007800e05c40128a9b008e00dc3b28a12806f011c0128a9b000e05c44ae89650c4e025410e8089160e14e45528139026e2a643b3807b078602042818a5107fa29741858a9d00c618344ac858f0092025410e800702e22c1c0128a9b01122a943b38959000228b403a8a51008e0ff403d849b006d012622680e903e6243c02484ca806f00dc04c407b804a2a6c044800702e22c1c09b8139043a011c04a81ad12d225bc2068b69087e14143108bda808f001c0b88627008e2a7403d80251536001c3b28a4c80f72c1c1e18406808f011c526405f80f62a62023c0070786009454d821d0ece2a844ae8627008e001c0128a9b0ea602043b28171160e1ed4044821d004206b44b4896f0c4200dc3f580e517b616a435e850718d2022c5c14047890227dc2b1883b12b1009600381ad02e2189c31186210c1a2b3c10e8a99160e084405c8865027208c4117849d0f6a304c02b800105060a4411c81f103ea00945508a5d153a0c1c21c872b09662bcc2918aab1876118c1a786cd176211c404083ca804b001c0b886230c4e127402b8283160e1ed409c86931009001e0038a9b0049001e0038021149900964b4896f0c4e127430e805f01020c242d78025061202041e1805f0c4e140c03e834906961f7a012caa101421874012896d12de257449d8c8d09e6011a050c07110461fac3148aab00ad01f61fe849d0c4e095c311805680bf00944b6895d069e017c06180ad015602ec40284e71111017e24e86270c46015e10e80a0808f3234208831b022d00de313860d043a28c2012c6230c4e001c0448aa500422a6c10e856b026e04e426a822f02c6219404a860d004a0f1c1e2844d09821894071885909ba1b3a012c089000e2a940108a9b093a2bcc313860d139d001e012800712d225bc04a80890d82016c20b8aa115b604e405e4025800e00dc0238aa1004a25bc0448aa512d21acc5278a490d82011c01b8007082e2a8424d8a9912da25bc4b28c910d9e12cc3ed8a9d0b1e1c8440c80970e5a070c0f1892f0bba245c30240259536188c3ed8a9d0a460092023c96912de022402d4037800e25a44b78131006e2a8402d86230de900de02b849b154a03bc360400792de25a4044805b15422ecc0238007008e25bc4b4808900b62a6436086b3153a08745508081006e02ec1e184170a0e25b44ae89650c4e18342c78833121e0124444834f08861a5a024caa1127a04bc223816d00bd011e4b789690112016c55080f312de25a4044805b1542002454c8819011225a44b786c1082e1bbc09c84af13b6188c4b6895d0c4e03dc40c896912de02243608417095e1b3c377805b15420e8c02380950d66141c552862703f2028c03a8a2d000225640e9807d0126101c13f8a29077a012462b40a383f2087404a8ac50342028c21483e501e2147c08040f7953e00044ac822100fa06dc32e827f12520d3c0aa88e281e7002454d40f1895e0a143da847b0eb503b652e8a9c81a32a742c789a115761c2412a817e80372a74257801a8167034433b80c6806b058c54d816b010204c410e83d304be23fc0598035139e00f402889850c1a034433b8a568137026c64940e78f7e2a92070c16f01c22a92072c7eb0bfd03860b8816300b6008454d40bd843a02f456a40df934e236a069c8ef1549032e3b280210d6502f6040803680c702cc187806281730ab436b820c80cb0d0c487806501a502a6454884481131edc551407d84720ae2030c4b309f1012605180ed01fe2aba020c0491c6a02546838a9b049634742dc821d010211ac09b816b001e004c05b83c3160e239c4138c41153231ac11883b90e4a0ccc4588c3907b23b1c579880901f6035436b8bbf0f3227dc2cd810716b202240208a990dae1f343f980fd00fa051a020c6e7173a01040308986811304dc009800f15e627dc04a816b160e1b5c2c780b707720f0c040821d006e3ad46ee862b07f2330c5ee86ef0dce37c460887cd122639cc19789f3017101f6487807d0cbd012609b816b160e02243f38048811304dc0b58b07053a01243ee811d1631012604a821d02d62a9409b8081153602dc58388e7104e08c45d78d070e4a31046358333049634744588c390b720f6406a8bbf0f322a640848ec70772163c01b8eb5053a198419780490bca00ea024ce73153602245808523106237c438e8c0b0091029e5528a53144e2b92043caa50eca00844728a8300b5020e04380830351021604a821d010203e42818b69033e05c40b18084813b1fac47d805a8137141c28186b3197a2a82048c09500050226184892a810b079430840438112010a03fc8ff14ea0a3a039c1431532331434c80728043008454e800314b9) (ReplayFast.packedGroup 6 0x340088017027212bc01681190a562a82007c00300162a6c0068011002e04e4007829700521502019ca9d095e2a6c0068011002e04e401681190a562a82016c0091536008426481168053000c05b8a9b043a04040108007004a2a642c78a1b005a2a841fe8061004e006602480d08017000c0198a9b0022003c05b821d0202346c6208bc5001602546838e3501020f0c058854109ae2a746f88005000e26840128d47005203540398a9905aa1b846058317008a163c5d382531d8e236401e80b31bba0b1400c862b056639445f583f717262f2c3a783f3009500ce0018011001e02dc54d821d0202049c09480b10a822a7400389a10eee161452b8b2b106500b60048a9b00420464053807b022d005e0018171023603da009c0030026005c0b580f68047000c58040099546000c18f800900fa2692004c00300d6000c00f8a9d063e0244045811512d2259c4aa895f004a2a64459800900062a740128a99010202dc10e8023153500260018a99116602041e180b7043a2a6c01084810ad202641488009015a0cfc550834f0ac606d408740238ef2040404980fd07d2182401e84b3005a335200fc00314b9007620b84b10d1d006e0018011002e2902004c5031926047c5504005803a0024550801b0226001454d802100b6022c0668a99012202740114005800a007600180cd15321b8c314801d10fa2f342bf821d006e268431e81ef01020f0c0634005800600cc066801f003a006c0048aa115322cd401b881513420f0c0d880350dae07bc22680d70d060014023829500be12cc070810d023a148c0644035819a2a6400d81130a5d00ce00180071545007e04a801d003e002455080cd1532031454d401f8006033454c801d167a07440048aa1043a058c0418523018a071200ec003153a297200dc00300662a740048aa1019a2a640438065007202a441d808d13ee0204089821d0c46046c54d8171154612bc00e8035015625dc50583f10086006c1738234803b000c0b880091542033454c808700ca00e4054883b011a014c10e811b153600740198a9d154612bc00f804f0006021c032803900122a840668a990152023436c8435133e00cc54e86230122044c1e180a3050e20ec040821d02362a6c0b8803b153220540288003154227dc54c86d70cc20cbc4968763020e1c7c07d80e30482240a01dc2d9056a0fac1d0839d01e2140451e82f11415007e5518a9d003e023c1f2801b052500ce00180091542033454c808700ca00e405480a3050e20ec046809100a60204089821d02362a6c0b88ccb01d600ec1e68309003a2cf4291836d06de0e840194043953a12bc142840a8013013408980430186000c0898aa3008601f454e80cd00122a6c1f2801b06020ff425786cf050a032c2838095043a146c01682050272027c212805509d6017402c40098086013408980c3153a0024551404d8006001c55140438006044c0668a99043a02541e1850301021b6406983090086000c08980cd1532205431180d302e214bc1028a5d00d22a7415088710a5612cc0264043808603bc0768089196a2a92069c0b70005013e4cf80d3019a2a6436c8113170221dc027408f8a460c2404740cd8006033452e8a9c819b000c0128aa2818b046c010811300b602b4062811c8193000c08980cd08e6105c09081110a0e020419e80d90192116a065c08901950276044809c806b022401a40e581120392020c0890081029e04480a68043022401040af811202ba027c089009d00ee044803a80b7022402d40ef811203ba075c08901d5038e04480e281c30224070412181120592083c089020d030e04480c2817b022405e40bb811202ea056c0890159039e04480e68157022405540a38112028a050c0890141047e0448c9c8137022404d411d8112255a04cc089013102460448090811b022404640d38112034a045c0890115046e04484e0810f0224043407d811201f203dc08900f504660448ae6822f02243624075811201d2033c08900cd04560448b631549044e044847882230224356406581120192085c089059a2a92029c0891945012e5ff87c700a6012a07cc665065e28843398675129e0d6c4f1409f81f2027c0f6403d878e00f4059410982c6282455140f38a46117200ec08103a2294400e8a0b070503c60f98b490087010c19f40af958e269c078408581e602145524015815e005439c40f3843a0254647404b81e6022402541078c061af455240e981d22a5a058c3090161008e36b802281cb00840728aa480ff025403f4105816e000a036c3191555002e005806c8203206445e821681ff1aac4f586be80e732cc03940f381e60d5207bca2d160d025604a800281e7022427e40cb81962a9204ec09d154900d601a8aa48043008455240f182222a92027c04f154900ee01d8aa481df245455240eb8a8e2a92071c509154903863508aa48187242c55240bd96ce2a9205dcb31154902b65548aa481572b2455240a38e662a92050c8bb1549026e16f8aa481331594552409191f22a92046c9b51549022e47d8aa4810f1dbc552407d91ca2a9203dc9b7154901d653f8aa480cf29ec55240658eda2a92031ca9b0bba20bc38b404995322a6c35c808c808f2a6440a8146808729440324037902a2e9a01acaa113ee1452013ca990b1e206450d823f0d762e5a012c02511ce))) (q (q (ReplayFast.packedGroup 5 0xc00280810016058c10e80b706122c1c0038a5d001a08441568981153a01b4209823101820fc45d3823512e2037403b401380262a8c0028003001202540b1821d0102069428381a901f62c1c2a5824f00d9004e0018009000a058c04a821d0102069428381a901f61a2406d8417154602dc583854b06122fc41f38211055a2194609828300da08c40798471019d003e00180b70012000c002800f15422a8c04a80810016058c10e8211007e08c40d98a99034a141c009808b01ca18842c4801500060024002821d012a003c5508aa302c6020410881b3034a141c009808b01ca0a5c0de810b037e06ec2b94015953a0f0c5d380b30afe05041568b068027000c0048005012a058c10e800f15422a8c10881b3007e2a640df81bb004216a402d841700f602343c680b5135e2a72007c003001202540408163043a1a240d980090006001410e8163016e0842005c87100150036004800302c6127407b400b8006297454e40099546000c03580031536002408d80b702e214e454c800b1c9217a40038a0f0ef2014464a40098006002c7248309001e00345508a9b0bd202dc10e81010012008405080150006002c72480b71536087408083090bd2004c0b98953028a001c4958a9d0aee118434188328027000c0058e49016e2a6c10e8101013604340508309001a2a841d185e90012008400b8003000e004a00bc92b185e2a7421185670b1e0ff454c8ab3026212c401880a508d1005603580810786297404280070986169c0748a9d0056037c3bb400f8006267c4d387b0801b0c24001800f0016392405b8a9b002a05c408d800d0a72101c54c8a9d114a001c2ac40158006003c05b800b1c9231e454d85e9043a040400480210142016c58b808114ba2a7405f806312a6199c452829501662a6406f857f02620094011893f04e609bc44680bb127a007408b4013800602dc54d821d0202002c72480a10bd200840318661015e2462007c0030785002e001800b016e0f0c2ac400b8006005c0078a9d001602dc54d821d02020014003802500262a64181858f14361de40818093002a2bcc1478001155622cc1a7892900322ee436782cf088a305200cca9d1532163c4d08a9b004e060200bc003001e2a7405b8a9b043a040401084b3002e006c00380251532009c2c780188037006c2588a988037000c258800f153a163c00b84b3001602dc54d821d020200841e1801b077200bc47f85670172060200bc0030966003c54e800b016e2a6c10e810102e2046c006801311e20ab454c84390b1e1e245208003000e2ae2007c00314b900360018a9b02e2046c583400b801600cc005800f1536) (ReplayFast.packedGroup 4 0x38c1a78070800300240018007000a002c10e8109153226845518aa1001e01040b1801301ce04e4037828f0506000404082110462003400a80090006001c002800b15462a840078041043a058c00980e7027201bc1478211046200340848a991082005c30e810300be0434008401795421b6408f8838802b1b2420b807b01e6256407e8103078620a4059842f0afe03fc03c40078012000c005821d15462a84007804102c6004c073813900de0a3c0068007069e01b2003c0090006001410e8163042208c40848a990b1e1cb40018009000a02040058aa302c60874108823102122a642c789a100ce01d41e1800712b603e441481f313ee158a009c0b70005004600180091546001410e81090a462bcc14089050966025a007c0090006001410e8109001a2a8454c8aa3015a2064037800f0ef21e4425580b7000600242918aa3000a058c10e821100ae06ec2098904801f00240018aa3000a189c4ac800100ad00360048003000a08740b182ad016e0832005c003001200140b1800b15322b3c551400b800602dc00880090006004c551800d001e0054037800b00820a3c0018aa31052020410e83c312aa01b41fc834f11290056004800300de020410e8aa10a060c2c03f4011803e2a72006c0051546004400640138012148c0098aa30012)) (q (ReplayFast.packedGroup 1 0x2342000c00300022a7452e40018012000c0008aa3000a058c037830b145a03d2000c00b12d60024001821d02c62a8404080070002141c08c80bd13ee) (ReplayFast.packedGroup 0 0x40018309020a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4400000200000002000800000000400008008a004000820100040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4400000200000002000800000000400008008a004000820100040000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4400000200000002000800000000400008008a004000820100040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 44, 53, 59, 74, 85, 87, 91, 103, 122, 159, 173, 205, 230, 234] 0x4400000200000002000800000000400008008a004000820100040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j7.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j4.mp hpred)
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
