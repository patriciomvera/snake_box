import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x15587a)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xb614c2581b) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021f43d83d) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1e2344678c9)) (.fork (leaf 0x1d61b435863) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1151c5)) (.fork (leaf 0xe61ac31843) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1be36c6985b)) (.fork (leaf 0xf61dc39863) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x11620c05803)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xc217c2781f) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e23a472869)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ba3544a855)) (.fork (leaf 0xfa1b42682d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x2023f4768dd)) (.fork (leaf 0x1c629c51883) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1ce1bc33863) (leaf 0x122814))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x13e2744d88b) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfe1dc39867) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xde1ac1782b)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 60 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2b7)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xba16c2681d) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1d239c638a7)) (.fork (leaf 0x15224444809) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b635469853)) (.fork (leaf 0x1d61ac2582b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1822844f89d) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ba344668c5)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xba1540e815)) (.fork (leaf 0x1822c448831) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c631461883)) (.fork (leaf 0xd619c32863) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f63ac5586b)) (.fork (leaf 0x11518f) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1c23646b8d5)) (.fork (leaf 0x10716f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x85)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1de37c6788f)) (.fork (leaf 0xd219c32849) (leaf 0x124818))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x2023846e8d1)) (.fork (leaf 0x1021e434839) (leaf 0x10960b414))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xb215c2a853)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(start h 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 88 [96, 72, 24] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x188f0a2ac)) (leaf 0x3703e0600b916c2a04c038)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ca38c628a5)) (.fork (leaf 0x2022043c871) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1c234466891)) (.fork (leaf 0x1d61bc3584b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x112a23)) (.fork (leaf 0x13e25c4781f) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x19e31c61847)) (.fork (leaf 0xd219422825) (leaf 0xc4581300))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1161ed)) (.fork (leaf 0x10e195) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1e61ec39853) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1da2b4558a5) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xfe17c2b81f) (leaf 0x11a804))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f63b47586b)) (.fork (leaf 0x19e2444788b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xfe1bc3582f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xb615429813) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1de3446788f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x123816))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1762744d81b) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xee19c2b837) (leaf 0x106605262))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xbe15c27847)) (.fork (leaf 0x17e2dc53897) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 61 7 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ee39c63867)) (.fork (leaf 0x15623c45883) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e636c698c3)) (.fork (leaf 0xfa1b43582d) (leaf 0x1288a0))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1f63cc758bb)) (.fork (leaf 0x14227448821) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da374668c5)) (.fork (leaf 0xde1a433827) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ea3cc69873)) (.fork (leaf 0x13225c4a889) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1ba3546689d)) (.fork (leaf 0xea1cc32855) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ca334628c3)) (.fork (leaf 0xe619431843) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1a625c49883) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b235464859)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12c828))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x6604c)) (.fork (leaf 0x1722a453889) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d21a433829) (leaf 0x12589a))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1f23dc798b7)) (.fork (leaf 0x13a2544681d) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1d6394718a3)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xda1ac32863)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x185703604)) (leaf 0x1722d454839)) (.fork (leaf 0xf616c2581b) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d2394718c5)) (.fork (leaf 0x1021fc3d85f) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1e234467891)) (.fork (leaf 0x1d61b43582b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1be2fc5089f) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ae33c648c7)) (.fork (leaf 0xca18c22825) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1da394668ad)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1e61dc39833) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12222408809)) (.fork (leaf 0x1d62b45588b) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xbe16c2781f) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1d239454869)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xe21bc3384f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xae15429813) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1a233c6388f)) (.fork (leaf 0x1ce1bc33847) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b62744d893) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xee1cc33837) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x20230440841)) (.fork (leaf 0x1722dc53897) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 60 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x2bf)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xc21742a81d) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ce38c53867)) (.fork (leaf 0x11e23445883) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe21b43582d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x14227c48821) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba3446688d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x2023c4768d1)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1fa3746d89d)) (.fork (leaf 0xf21d439865) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x19a324628c3)) (.fork (leaf 0x1c619c32863) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1a224447889) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021c437851) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xba15429845) (leaf 0x5702e)) (.fork (leaf 0x10d1a7) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21a433829) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x1ba2744d895) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ce394718c3)) (.fork (leaf 0xfa1ec3985b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xf61cc2d853)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(start h 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(filled h 22 (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x18c7112ae)) (leaf 0x17a2ec5589b)) (.fork (leaf 0xba16c2a84d) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1da39462865)) (.fork (leaf 0x14624c41803) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ae35469893)) (.fork (leaf 0x1d61ac3182b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1b232463889)) (.fork (leaf 0x1ca1b432845) (leaf 0xc658523e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x16e27c4c897) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c23746d89d)) (.fork (leaf 0x1e61cc29833) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1da2b44682d) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x2023045f8a1)) (.fork (leaf 0x1021842c851) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f63bc7586b)) (.fork (leaf 0x10d18f) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ee35c63857)) (.fork (leaf 0x1de1bc3382f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x2023e470881)) (.fork (leaf 0x10e1a5) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1be33c6388f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x17627c4d88b) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1021e43a869) (leaf 0x132834))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xba16c2684b)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 62 7 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17a2ec5689d)) (.fork (leaf 0xc217c2d857) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23a4738e5)) (.fork (leaf 0x19a2b44688b) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ea35469855)) (.fork (leaf 0xfa1b43284d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x10e1a1) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1da3344684d)) (.fork (leaf 0xd219c23827) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1722644a889) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0xf21dc39867) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x15a29416825)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ca334648c5)) (.fork (leaf 0xd619c31823) (leaf 0x11d88a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1da3ac728cd)) (.fork (leaf 0x16a2644a893) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1e61ec3a873) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x2402803004003004)) (.fork (leaf 0x1d22a452889) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d21a432849) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d639c718c3)) (.fork (leaf 0x10817b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x2023c440871)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x184f022aa)) (leaf 0x1822e45a839)) (.fork (leaf 0x1b61ec2d853) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c234467891)) (.fork (leaf 0x1d61ec3686b) (leaf 0x12681c))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x14227c4d88f) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ae324638c3)) (.fork (leaf 0xea1b432863) (leaf 0x11e80c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1e23b4728cd)) (.fork (leaf 0x16a2744c895) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f636c6985b)) (.fork (leaf 0x1e61ec3b873) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x14620c11803)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xfe17c2d857) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1f23a472869)) (.fork (leaf 0x19a2744680d) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xe21bc3584f) (leaf 0x129822))) (.fork (.fork (leaf 0xae15429843) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1ce19c31827) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b627c4e89b) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1c237c6789f)) (.fork (leaf 0xfe1dc39837) (leaf 0x103e00260))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 60 6 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x2bb)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ee39c71867)) (.fork (leaf 0x19226444809) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e635469893)) (.fork (leaf 0xe21b435865) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x14227c4e821) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1a23346288d)) (.fork (leaf 0x390360680ca18822024) (leaf 0x120810))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x2023c4778ed)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x7e0dc0f817)) (.fork (leaf 0x10e1b1) (leaf 0x1646c1298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c634c61883)) (.fork (leaf 0xce19431843) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x14224447889) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021c43786d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x87)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1be33c4784f)) (.fork (leaf 0x1d21a433865) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1422744d895) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1d639c728e3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xbe16c2b853)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(start h 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1578fe)) (leaf 0x17e2f45d8ab)) (.fork (leaf 0xc21742d84d) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ea3b472865)) (.fork (leaf 0x14622c41803) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d61ec35863) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ce35c678c7)) (.fork (leaf 0xea1b432845) (leaf 0x11f80e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1e23bc758cf)) (.fork (leaf 0x16e2644b893) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c23746d8d5)) (.fork (leaf 0xe618c29833) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x13a2340e80d)) (.fork (leaf 0x15a2944682d) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x118a2f)) (.fork (leaf 0xfe17c2781f) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1de3ac718ab)) (.fork (leaf 0x19e27c4788b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1be35c4b857)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023fc60881)) (.fork (leaf 0x1ca2d452825) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1a233c4784f)) (.fork (leaf 0x398370680ce18823026) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17627c4d893) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ee1dc33837) (leaf 0x107607262))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xee19c2b847)) (.fork (leaf 0x17e2dc53837) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x15a2744688b) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e636c69853)) (.fork (leaf 0xe21b43284d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1c22844e821) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1da3746688d)) (.fork (leaf 0xee1a433827) (leaf 0x121892))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1722644b889) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1fa3746689d)) (.fork (leaf 0xfa1d432855) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x14227c1081f)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ca31461845)) (.fork (leaf 0xe61ac33863) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b23544c859)) (.fork (leaf 0x1e61dc3a873) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb215422815) (leaf 0x2102202402803004)) (.fork (leaf 0x1622a452889) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1a233c668c9)) (.fork (leaf 0xf21a432849) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ba2744681d) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e6394718a3)) (.fork (leaf 0x1f61ec3985b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xee1cc33863)) (.fork (leaf 0x1822e45b8a9) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1568fc)) (leaf 0x1722d44c839)) (.fork (leaf 0x1b616c2581b) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1ea394718c5)) (.fork (leaf 0x1021fc3783f) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1a233c48851)) (.fork (leaf 0xf61bc3584b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x17e27c4d81f) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ae33c638c3)) (.fork (leaf 0xda1a432845) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1aa2d44a815) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1e61ec39863) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x15222414809)) (.fork (leaf 0x1d62ec5588b) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xfe17c2b84f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1de3b47586b)) (.fork (leaf 0x10f18d) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee35c69857)) (.fork (leaf 0xde1ac3384f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xb615429843) (leaf 0x2023fc778bf)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1be3446788f)) (.fork (leaf 0x1ce19c23827) (leaf 0xd259d338))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1b62744d88b) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xee1cc2b837) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xda19426845)) (.fork (leaf 0x1ee2e45b897) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1822f45d8b5)) (.fork (leaf 0xfa1742a84d) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1ee3bc73867)) (.fork (leaf 0x15623445883) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e635c698c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1422744c821) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1da3446688d)) (.fork (leaf 0xee1bc34867) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x110197) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1c23746689d)) (.fork (leaf 0xfa1d439865) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ca324628c3)) (.fork (leaf 0xd619431843) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1a224446889) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f23646b859)) (.fork (leaf 0x1021c434851) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x5b036)) (.fork (leaf 0x1161a7) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf21a433829) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x13a26c4681d) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfe1ec3986b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x20238440861)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(filled h 26 (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2b3)) (leaf 0x17e2ec5589b)) (.fork (leaf 0xba16c2a81d) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1ea39462865)) (.fork (leaf 0x18628c41803) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d61ec3584b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1fa3ec798db)) (.fork (leaf 0x14227c4e899) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1b234464889)) (.fork (leaf 0x1ca1d432825) (leaf 0xc758723e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xde13c1780f)) (.fork (leaf 0x1622b454831) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x10218428821) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f63ac7186b)) (.fork (leaf 0x11218f) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1de1bc2782f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x20238460881)) (.fork (leaf 0x1131a5) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1de33c6388f)) (.fork (leaf 0xe21a433865) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x2023846f8dd)) (.fork (leaf 0x1021e43a839) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(start h 1 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17a2d45689d)) (.fork (leaf 0xc217c2b84f) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1d239c728a9)) (.fork (leaf 0x19a2744888d) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xda1942682d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xe214426811) (leaf 0x10ea1b)) (.fork (leaf 0x15629451883) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ce1a433827) (leaf 0xced96242))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1e638c69873)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf21dc39837) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xde19c17827)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ca354668c5)) (.fork (leaf 0xe619c31823) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16a2744a893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1e61d439863) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1a233c66851)) (.fork (leaf 0xde1b43584b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d639c71863)) (.fork (leaf 0x1021f43d86d) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x2023f44087d)) (.fork (leaf 0x1f22e45b899) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1558fa)) (leaf 0x1822e45a899)) (.fork (leaf 0x1b616c2984b) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1021f43a83d) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1a233c64851)) (.fork (leaf 0xf61b43584b) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x19e324638c3)) (.fork (leaf 0xe61ac31823) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1da3ac6686d)) (.fork (leaf 0x16a25449815) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1be36c4d85b)) (.fork (leaf 0xf61dc39833) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x12620c09803)) (.fork (leaf 0x1762b45588b) (leaf 0x15d6b3564)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17a2d44e83d)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1f23a4728a9)) (.fork (leaf 0x15a2744680d) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ea35462855)) (.fork (leaf 0x1da1b42682d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1ce19c31847) (leaf 0x122894))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x17627c4e89b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xfe1dc39857) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1622b41882d)) (.fork (leaf 0x17e2e45b897) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 60 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2b9)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xfa1742d81d) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1de39c71867)) (.fork (leaf 0x19224444809) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1c22844f89d) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1da344668c5)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc8589310))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x114a27)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x13a2540e815)) (.fork (leaf 0x360300588ae1582a048030) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1a631c61883)) (.fork (leaf 0xe619c32863) (leaf 0xb8569236))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x12223c46889) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x108a0f) (leaf 0x12b826))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1de37c6784f)) (.fork (leaf 0xd219c32829) (leaf 0x124898))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021e42c839) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xea1cc2a853)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(start h 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 88 [87, 86, 84, 96, 72, 24] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x15787e)) (leaf 0x1141b9)) (.fork (leaf 0xc21742d855) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ca38c52865)) (.fork (leaf 0x12622c41803) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1181f7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ca1a432825) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e23bc758e7)) (.fork (leaf 0x13e2644b893) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1e61ec39833) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xba1340e80d)) (.fork (leaf 0x15a2ac4682d) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1161bf)) (.fork (leaf 0x1be17c2b81f) (leaf 0xb4561234))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1da3ac5586b)) (.fork (leaf 0x19e27c4888f) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ee37c6b857)) (.fork (leaf 0xde1ac2782f) (leaf 0x12a824))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023fc70881)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1de3446784f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x123896))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b62744d81b) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ee1dc33857) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xde19c27847)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 62 0 (by decide))⟩,(bitC h 27 1 3 (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xfa1742a81d) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ce31c53867)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e636c69893)) (.fork (leaf 0xda1ac2682d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1822844e821) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1da3346284d)) (.fork (leaf 0x1ce1bc34867) (leaf 0x121812))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f63dc79873)) (.fork (leaf 0x1422644b889) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ba3546685d)) (.fork (leaf 0xf21d432855) (leaf 0x130830))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1422741081d)) (.fork (leaf 0x1ea2f45a895) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ca354628c3)) (.fork (leaf 0xe619431823) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1a626c49883) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f23646a859)) (.fork (leaf 0xf61dc3a873) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x79072)) (.fork (leaf 0x1d22a453889) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe21a432829) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ba2744a81d) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e6394718c3)) (.fork (leaf 0xf61cc3585b) (leaf 0x10c611266))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xea1cc32863)) (.fork (leaf 0x1722dc5a839) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x15687c)) (leaf 0x1f22e45a899)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1da39471865)) (.fork (leaf 0x1021fc3d83f) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1e234467851)) (.fork (leaf 0x1d61bc35863) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17e2844f81f) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ce33c648c7)) (.fork (leaf 0xea1b434865) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16a2744a815) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf61cc31833) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1322240c809)) (.fork (leaf 0x1d62ec558a3) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xfe17c2d81f) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1de3b4758ab)) (.fork (leaf 0x10e18d) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ae34c63857)) (.fork (leaf 0xe21bc3382f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x2023fc778df)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1a233c6384f)) (.fork (leaf 0x1ce1dc33827) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1762744d88b) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ee1dc39867) (leaf 0x105603262))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xba15426845)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 61 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x63e)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xc21742681d) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x13623445883) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1b435865) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1c22844f821) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba3446684d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xca58d240))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x10d197) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1c23746a8cd)) (.fork (leaf 0xf21d439855) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xee15c1b817)) (.fork (leaf 0x1722d452895) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1aa324628c3)) (.fork (leaf 0xe61ac32863) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x14224446889) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1c23646b859)) (.fork (leaf 0x1021c437831) (leaf 0xf15db256))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x5a034)) (.fork (leaf 0x1111a7) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf21a433849) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1111f5)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ce394718a3)) (.fork (leaf 0xfa1ec3585b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1b23542c855)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(finish h)⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(filled h 25 (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x18ff1862e)) (leaf 0x1f62f45d8ab)) (.fork (leaf 0xfa1742d855) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1da39452865)) (.fork (leaf 0x18624c41803) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1b6354698c3)) (.fork (leaf 0xf61ac2582b) (leaf 0x12789e))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1a232462889)) (.fork (leaf 0xea19422825) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2023045c8a1)) (.fork (leaf 0x1021842c821) (leaf 0xb6565234))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de3ac5586b)) (.fork (leaf 0x11018f) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ae31c4b857)) (.fork (leaf 0xfe1bc2782f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x2023c470881)) (.fork (leaf 0x10f1a5) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1be33c6384f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x116a2b)) (.fork (leaf 0x1021e43a859) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(prev h 63 7 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xc217c2d81f) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1d239c728c9)) (.fork (leaf 0x19a2344580d) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1aa34c4a855)) (.fork (leaf 0xfa1b43282d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1141a1) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1ce1a433847) (leaf 0xce595242))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f63cc69873)) (.fork (leaf 0x1722844c889) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1151dd)) (.fork (leaf 0xf21dc39857) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x7e0dc17827)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ca354648c5)) (.fork (leaf 0xe619c31843) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1aa2644a893) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ba36c6985b)) (.fork (leaf 0xea1cc31833) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x640a813024043084)) (.fork (leaf 0x1d22e454889) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1a233c66891)) (.fork (leaf 0x1d21a432829) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d639c718a3)) (.fork (leaf 0x1021f43d875) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x2023e440879)) (.fork (leaf 0x1722dc54839) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1857032aa)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1b616c2981b) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1e63ac71863)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1c234467851)) (.fork (leaf 0x1d61b43584b) (leaf 0x12689c))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x17e2844f88f) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ce324638c3)) (.fork (leaf 0xea19431825) (leaf 0x11e88c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1e61dc39853) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x18620c21803)) (.fork (leaf 0x1762b45582b) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1822fc5d89f)) (.fork (leaf 0xbe16c2b81f) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1d239464869)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b235c69897)) (.fork (leaf 0xe21bc3582f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1be344678c7)) (.fork (leaf 0x1ce1dc37867) (leaf 0xd159b244))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1762744d893) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xee1cc33857) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e2e45b837) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 60 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x2bd)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xc21742a84d) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ce38c63867)) (.fork (leaf 0x1922a444809) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b635c698c3)) (.fork (leaf 0xe21b43584d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1fe3ec798db)) (.fork (leaf 0x14227c4c821) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1da374688cd)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x120890))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023c4778d1)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xbe15c0f817)) (.fork (leaf 0x17a2e45a895) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xce19431823) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16224447889) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021c437869) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x4e01c)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1de33c4784f)) (.fork (leaf 0xe21a433849) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x1ea3545a875)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1e639c728e3)) (.fork (leaf 0xfa1ec3986b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xee1cc2b853)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(start h 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x18bf102ae)) (leaf 0x17e2f45d89b)) (.fork (leaf 0xc21742d81d) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1da394628a5)) (.fork (leaf 0x18622c41803) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x2023e47a8b9)) (.fork (leaf 0x17e27c4781f) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1a232463889)) (.fork (leaf 0x1ca1d436865) (leaf 0x11f88e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1ae2644b893) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1e61cc31833) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xda1341680d)) (.fork (leaf 0x1da2b45282d) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x2023045f8b9)) (.fork (leaf 0x1021842f851) (leaf 0xb5563234))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1de3ac7186b)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ee35c63897)) (.fork (leaf 0xde19c2782f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x2023e478881)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1de37c678c7)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b627c4d893) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x10760740c))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xa213c2684b)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 62 6 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xfa1742681d) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19a2744688b) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ea354698c5)) (.fork (leaf 0xe21b43282d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1da3746684d)) (.fork (leaf 0x1ce1dc34867) (leaf 0xcd593242))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1422644a889) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ea1d432855) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xda19416825)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1aa334648c5)) (.fork (leaf 0xd619c31843) (leaf 0x11d80a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x13a2644a893) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1be3746d85b)) (.fork (leaf 0xf61d439833) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x610a212422843084)) (.fork (leaf 0x1722a452889) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1c2344678cd)) (.fork (leaf 0xf21a432829) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e63ac738e3)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xf61cc35863)) (.fork (leaf 0x1822e45b899) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1887092ac)) (leaf 0x1f22e45a839)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ea39471865)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1e2344668c9)) (.fork (leaf 0x1d61ec3786b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1101f7)) (.fork (leaf 0x17e27c4b88f) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ce33c638c3)) (.fork (leaf 0xea1a432825) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xca13424845) (leaf 0x10e1ed)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf61cc29833) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x19222424809)) (.fork (leaf 0x1d62ec5582b) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xbe15c2781f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1da3ac718ab)) (.fork (leaf 0x11218d) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ae34c4b857)) (.fork (leaf 0xde1ac3382f) (leaf 0xeadce252))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1be3446784f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1be36c6789f)) (.fork (leaf 0xfe1dc33857) (leaf 0x105e04406))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xea1942a845)) (.fork (leaf 0x1ee2e45b837) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 61 6 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1822f45d89d)) (.fork (leaf 0xba1542681d) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ee39c638a7)) (.fork (leaf 0x13623c45883) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e635c69893)) (.fork (leaf 0xda1ac3282d) (leaf 0x128820))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1f63cc758db)) (.fork (leaf 0x1c22844e891) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1da3446684d)) (.fork (leaf 0xde1a433847) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3cc71873)) (.fork (leaf 0x117197) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfa1d439855) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ea2e45a895) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1aa334628c3)) (.fork (leaf 0xd619431823) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x13625c49883) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c23646a859)) (.fork (leaf 0x1021c434831) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x5d03a)) (.fork (leaf 0x1622a453889) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d21a433849) (leaf 0x12581a))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ba2744d81d) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1d6394718c3)) (.fork (leaf 0xfe1ec3985b) (leaf 0x133836))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xd219c32863)) (.fork (leaf 0x1722dc5a899) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2b5)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xfa1742d84d) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13224444809) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b635469893)) (.fork (leaf 0x1d61ec3582b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1fa3ec758db)) (.fork (leaf 0x14227c4e891) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc758730c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x16e27c4b893) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x420740c815)) (.fork (leaf 0x1622b448831) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x18e31461883)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x11b806))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1d638c5586b)) (.fork (leaf 0x11318f) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x19e31c4784f)) (.fork (leaf 0xf21a433865) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x2023846f8a1)) (.fork (leaf 0x1021e434859) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1a233c2884f)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(start h 2 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xc217c2b81f) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e23a4728a9)) (.fork (leaf 0x19a2b44888d) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ba35462895)) (.fork (leaf 0x1da1b43284d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x110a1f)) (.fork (leaf 0x15629c51883) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xde19c31847) (leaf 0xcf597242))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13e2744d893) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf21dc33857) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x620bc1682b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0x1c61cc33863) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1aa2744a893) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1be36c6989b)) (.fork (leaf 0x1e61d439833) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762b4558a3) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1c2344678c9)) (.fork (leaf 0x1d61bc3686b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021f43d85d) (leaf 0x10de14426))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722dc4c839) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12e625084a901b6138413444b796d205ec2a78310885b0b5421644b582f6133a24dcb7309332b5c560449782ce12561e083bd04d1124e0f68b6889132dcc5668aed08b51216400845888bf23ac61788ee88bb2b5c56c838688b72dcc5638c391585116647d88f504d5115e54d88e8889b118c2d344458dfa2d9a220c9bd13922dfa21ec99d132a2dfa1b3c36506ce099221dc70116cd0ffe5b883f107fe10b61678264884f2db42e4809504651096346868916ce03c420dc12b025a09a220bcb6d0b9a0264119441395ce2b5c2d144098b9a166a203c59b08030d841af826487ff2dc45b383f1085e099414382f6869b0d441a6826487e32d9c21783e9810a03a21f3c35506a60992196c91306590f8e191832904d10f8680d902a862b0c5473343df862a39921e8c3151cc50f3618a8e6087970c5472f429b853635f21e4c29b1af50f1614d8d7887570a6c6bb43a9853635d215ac2b51add0e9e15a8d6c874b0ad46b5439d856a35a21ccc2b51acd0ae615c8d50872b0ae46a74393857235321c1c2b91a950e0615c8d4886ff002c6a042ed85da33aa1bdc2ed19d10de61768ce686eb0bb467242b7856e332215ec2bd19710dce15e8cb6857f0afc65542b3857e32a2157cc9b055e0acc6464371855e32221b7cb610ead0db65b2865686d72d84324436992520cb64e38988863b0d6c132431984de1a0448f8674862b396c0008e5c862307a45b4430d823a00ac091430b810a01fa184ca03140a099a183cb2f14c50bce5b882f700ba0bfa160ccc119860aee3458b6a857335141388d46856b358c6b2817d82fa2da2158cd531772355214dcd7104ee35ca14acd311a5e34145d98d06801733c400582e505da34ac14a8cdb19d633f400582ed056e34ac14a8d2d1a2634546828d0719f233a41798cd8852b346c6688ba919a5002e183830905da33b41728cdf0582333c15e8cbf05760a6c15882b505720a540059029204e313a005c00b18b90a5614a8c6a85730ae463a42b5856a320a158c2b119250a6e14d8ca285770aec65843099a0233c2183c2ed05ca0adc68b8d191a0a341c6788cfd19d63374179ccc919822e8c66142af855e31dc1368c78855f0abc63d42ed99c209d467142e5856e0b0466642b785ca0bb415b82b3055e327464f8c97191632346438c7b037631e2176c2bf19590b9615e8cba85830b0415f82bb195d0b0615e8cbc857f32940018ca6857b32cc1378cb485770a6c15b8ca085370ac414d8c9085630ad41588c80856b0ae415a8c7285730ae415d9027204a313215dc00b18b50ae614a8c68856f0a6c1598c8e85370ac414d8c7e85630ad41588c70856b0ad415b90252046312a15bc00b18b10ad614a8c6685670a6c1578c7c85370ac414d8c6e85630ac4159902320423122159c00b18ad0ac614a8c64855f0a6c63682af0562407c80e8c448563002c62942af852a318214dc29b055e408480f8c46855f002c62a429b98c60a565b18c5e80172d7c628400980122ffc005428180122ff4005427d80122fec005427b80122fe4005427980122fb4005400780122f240054005800a2e3c0034277800a2e340034275800a2e2c0034003800a2e24003400180022e1c001427180022e14001426f80022e0c001426d80022e04001426b96ca2d845bd426996c62d7c5bc426796c22d945bb426596be2d8c5ba422f9692002a115cb450015089e5a0800a844b2c54005421d9552002a10ccaa70015084e552800a84232784005420f93ba002a106c89d000d079e44d800683cb1ddc00341d98d76001a0e9c66d000d07163358006838719a400341c18cce001a0dfc665000d06f63318006837718a400141b5800e189c00241b3800e188400241ab800e187c00241a580061864000419b8006185c000419180061854000418f8006184c000418d8c1a00220c5c607001106263018008830f180400441858bfe00220c1c5fd001106062fd800882ff178c004416b8bba00220b1c5d9001105762b7800882b715ac00441598ad200220abc567001105562b2800882a71174004415188b600220a7c459001104f622b800882770b040024135857e001208dc2bd0009046615d8004822f0ae40024107856e0012082c2b50009040e159800482030ac400240ff855e001207ec27d000103ee13d800081f309e400040f784ee000207ac275000103ce138800881cb09ac00440e384ce0022070c1910009037e0c7800481bb063400240db8316001206cc1890009034e0c3800481a3061400240cb83060012062c181000902ee0bf80048163057400040af82b20002056c157000102ae0a980008153054400040a7829e0002052c0b10009028e0578004814302b4002409f81560012041c0a9000901f6053800480f7029400240798146001203bc0a1000901d604f800480e701f4000407180f60002037c079000101b603b800080d301d4000406780e20002032c06d0001018e034800480c3019c002405f80ca001202ec0630009016e02f800480b30174002405780b60012015c059000900a602b8004804f00ac000402580520002011c027000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x9dc271817103ee059c0c9459f96e6168c5f4859e8b7716ec09240b384ea02ca2cdc59b16e516962d28b728de31f945b646ef8fc22db2376c7b916d51bae3db8b6a8dd31ef45b546e78fc62db2003c00710b9181613e8b1885030a0430240ed81da2d9a372c6f916cd1b8e4128b6e8dc320845b746bd84ea1af213fc00104fd1b7e13c89e28dbb230c5b846db84e2057a36cc2770ef91b5e137807e81cf039c5b340f181e22d9a36ac0e916cd1b4e0758b6681df03bc5b342f785ee2dc2368c26d005907be0f78b688d9f0bd45b842c3800a0b0a2b8c277032509ee13d857083d707ac5b4406b800601aa366c2710e8508de11b8b6c847308e45b64235846a2db2139c00704e508ee11d8b6c85ff0bfc5b842fd85fa2dc217cc2f916e11b2e45d8b708d930a045a146c7917e2dc2362cac316e51b0e5638b728d8300245a846bf957e2dca35dc82716dd1ae63da8b6a8d6f2b145b9467595822dca2cec59d16e5183e137867489d720a45b744e7903e2dba1c9c0090c1d0de627384eb16f90afe1c983791a7234c469786b706f234e414a8d2f1a6234ec3928d1b1a3e342c15f8cf08d6f04cc5b3437986f21adc35c837919e20afc6868cf306ea18ac1608373056619241b88c85172a321a35cc3791a0e342c67882be8d6f34146858cf1057d1ad61d98495077e0eec103820916f91ace4cf898a8d630b6416f82648d5f17440bd837e8d5b030c06082648d572d9c419868908891aa65b4816f03ee07ca353c25b009a0472289c9cf11dd018e03180590a251a6e5b380b9026203aa34cc06104d119263248c988ab7156c7f746978ab63fb21bcc3791a490b061608cc48c5718ac66a469596da026c12d82328d232dac343868c8c67298c53385dd115a18ca347c8bd16e11a365b587ef0f711a2e5388a770a890cae765832b1d991a0e70287f31c0d19f678c89691e3519ee13184530e32047a083cb7105ee041c17c46779c82098c71f46739c2638547028e071bf22f1c6f846719d9623f4766466f8fba2db217dc2fb16e119b65b380e9175a039a335c2ab09b119a60bd84d681532dc417f8b9305f5029e05480a70621199e53d8a648ccb12541a18419071d198e5b58b73158a1f143dc41f183e22da2330c26316d2155c02983108cbf05dc5b4465d95a22b345bf465995b20a4c2504657851e1384252465396ce03c45c980ec8c9f1744119464b8aa60664291426384c62da21bfc5570c210b96136863285732dac3de8c1f0f7102c605880fd04c90ade48f891b04cd0ad60908ba7024d0ac61df83bb16f90a6e4c68c311311002e158864b05360ad415e8d610572002c67882b719f20dfc14a8d0e80170dfc14a82e51a2634a40058d428c9736046c542b19b3a366c32582b11b19192e15e8d5d074e0f241cacd811b110af61ca864b06f234a415e82e51a29192e69f83791a46346c69e8d31176a34ba1bcc2bd1a2233c415fc2af19e90af615782b719f50abe1bc864b0c9e0af415f8649055d193e1608cc68c9718ac66b4649992a015464b46479c9a001c72746439d0e0014744463f9eaa114c7a9463d9f7e14fc7e0437ba0160a0480642eda026002480a42e5856e33fc176862b05ca336a15bc37b0c7a0b0415b463d8c563362160ccc119860b040448b668c7339ec1568e78846708cc5b6463596d62b543a987b48c632da42a7862d092a18be0b881f703e118b65b481fb008e124a315ccd1013a334a0f6cec51db23b6c7658ecd1d7e2f7c75b41e996d207a406281ec8c5309ac13a82688c4f2dcc56a8ac68c47000416686228c4b19f4340868316ce16c420e828b070d188e144827e8c431eec5b5461f94f229a219fc33f0c3b23f45b8461b8c32200c2944619900e202c22c461786820cdc134431d86ae0c7211ec23d16d916862d08b728c2b2dcc57e89f7157d184e1d681030765184615584ce8c1b27bc4f882668c172dc417f82f30952128409a80db04d11826419883716ce00f407546078dfe2d9a301c1790465015602a8b6888db14bc23684a08907138427182688903120c24082648c0316c423585a68bff2dbc41045fd92e225d4135446988c611a41838b728a7f14fc5418b708bf7059c29245f989c6059c25245f789c6059c25345f5854613842f2c4d9177a134a2b3c3470acd178e4df89cd16fd0936702824d1c0d130e49984c28bc32c0425b8b6c8bab15342ea45df977607ba2eec9fb13f2099a2edcdb91b9917664e789928bab0aac19045cf88c615b22a2caf10a89160e4d285828b972da40f98bbd092517167e9827b1fa9170e78c83c31e3516f612d81268b772e9409045ab9dde3c022cacf6104f23d8a2b9cff50ae515ae2b58b708b1f11d42cd458997c6168a2c3cb6f166a20922c1cb35131915262a48ffe8ae715247fe456f95ee2bb45bf456d8b6216922b5c8d1117915a65948af7109a2d422b3c5b10b3d159657a8b7e8ac70e2c5e7838c8ac32da42a984928abf29a46218a668abb3e842728fa28ab73fa42db8fea8a933fe413e8ffa8a8f2cbc4c6454595f62dfa0f9c1f316d114ae4e7898c83b307640f2826a8a5323dc47c8b7e8a4f2bbc57c8b7e8a4b12945e784a68a2705ec2a781f48a172d9c41c84ba89ff13545ea84d6898b24a44e38990898724c413344c184fa179225ec59f16e512ee5b389a50df10b2e16582c504c9) (ReplayFast.packedGroup 6 0x1a523e3c45f0f8d200e05e80bf04c920065b68093046a1ff6050808301dd1fe654a8a7114d91fde5b88533007a0bda3fac217042a1e1a3f4c25503e11f9e2e385d30d7d1f963b186f08fc72a7436047e184222dfc3efc219043a299a3eeca950fb729cc53647c18b621f023ebc1cb176e07423e9c291077a0e3a3e8c1070f26072a3e7c63705c91f3622380b908211f2e233846504c911fe503847f16e51f260bb86da8f8f05ec2e886af11de23ac1568559099d1f1617c8bcd05f91f0e3a886ea840f16dc2d886b68403080410384948afb15f43e042bb85762d9a332c2630dc5036e14984a10952036c332423d96da08ec5d5823c8bbf2da42ef84928f8316dc33a47bf94f629ba12ac25504ba2df23dec79d0f26021c2b147bb806e120a3dcc28704fd1ede01880bf032e1b423dac2a904fd173e2e78b728f67059c0e747b1906e20cc5b380bd07e11ebe4248b6c8f5b2dcc2e6859b0f4f085c10a82648f4b2dc401a87908f470a2c13f47a184c6139a3cfc847105a1b8a3cec1f703f612523ccc2530dc505d60ba86da8f2f11f423d82648f2b071c5df81c88f2707dc0fd82688f232dc4149853d05ed1e3e2d885a68f1b00ec0fd81cc8f172dcc56989ed0ce91e2601981a30da11e1e17082e304c91e1621889a716e11e0e2e18f268f032d9c0788ba10da51dfe04380ec87a33e941e8477d9f023e5a1d5cf751e920eaa3bdcf1f1e651de631c8f0e8eef3bd478747759dea3c223b9ced11dcd1ce617a8eba8e4f3a9c75d46479d4e3b02321c6470c851c8e7058e1e8e43382c712471f8c9237d238ecddf1be91c666ef8dfa8c7b18f46e64381870236aa388cd911b551c3e1c08da48e1b36446d2463f8c7e1c343938f768c7f18fc7c1470d8e160eac3918f4a8e171c243908f348e1319dc38f8f208cef18e438e8f0a8c7318e438c8ef68c730f2c3888ee887970dd43878ed286eb0bd433b8ebc85eb18e417a8375079639c231cc6391d510bd638282f50e1a38da382c7030e163882381c65b0e12383232dc6490e0a37da324c6490e063782324c63d0c92373a31ec3a90c7a36ea1d4c3810752369a185c26f00220f9c185438187320e046c9402d801e0034136804f059600b2314c3411206243419b86288c57276c4dd45c5967e2c3a1f0cb3f0cb50abe157873885670abc68f82b30c5634da1ccc2af07320f84690455b8b8a156a39ac5c50e691cc639887348ee33e7c7d7476f9f3e3eb23b6cf9d1f591dae7be8f8e8ed33df47c647679e7e0f323b2cf171e591d8678a8f2c8ebf3c5c795475d9e2a3caa3acceef1e051d5e7638edc8eab3b2476e474f9d8e3b7a3a5cec91dbd1d261d28eb2862b38ac18a47479c5a0c523a2ce031c2d1d0e7008e168e83380c70c473f9baa37aa39ecdd71bd9002e0058dc68e77002c6e247399a3e0e62157c739055e33da39cccf31a190bb680182ec8793400417643a7a006401a1cad001200d0af615e8dae85830af46d6400b857a002c6d842bf8582365215ec739072a0f241d382bf057a357a39cc2c11b311cde1608d9685db401417645499fee15222adcfe70ab51cd67f2855a8d2f3f8c34b47339fc21a5a2e2cfbd0b891cc67dd85c487bf3ee41ef472f9f6e0f7a1e8cfb507a11ca67d983d08c7f1c9c7b943cd9ea20f321e2cf4f078916567a685950c7e3d6a2cac5951ed11c9e39187271e8e18fc7ab47278b2a3d92391cf310e433c7438fcf070e3b3bcc38ccee50e233b3c387ceb90cef18e475243a59cee0e921cece7507390e0e73983828c8739bc1ba4639879619dc3218e6d0c7239f2321c6431d1519de74a8e96862b38f418a43739c760dca1b8ce3906e1191e71a82f487971c341e586471c6619dc72146478c8e3942386ce1d0e173824384cdf30e0b3774381cdcb0c9336dc31ecda307530e046c743999a6a0aca1c0c62b0c7a0ea41cc8d571a660e0231ecd811b0518ae68e83e199e63422075cc8701d50dee64280ea85db0f84176837b20210bb6176901887c30f84315837b201d18ae17690168b8b17147e8863d1f8d17162e28fda87bf0f7c7e7863d1f890f7e2e28fd887a30f447e6863d1f850f462e28fd6879b0f3431f8f5e879b16547b643c5878a18fc7ae43c58b2a3daa1d5c3ab0c7e3d621d5c5951ecd0e961d283ab0c723a121d5c6431d250e9674a8e9e873b0e741d286391d050e963218e90873b3a5474e438387060e7431c8e80873b190c74743839d2a3a6a1bac375070618e473f43838c863a321bace951d310c5618a83750cee392a1bac6471cb10dce1ef83730cee39221b9c6471cad0dc61e883710cee391a1b8c6471ca90bd61e682f50cee391217ac6471ca50b0616083c5057e356c1d242c19b02361a159c2b307560e741c18d58856736046c240eb86ea18ac160837305660dc432440e996e22d9c01e80eb01d20bd45cf8616892f03ec07b80fd071e125c250440796e6171c203415f84e206840ba815e8e032a0453346ff95aa2b6414984a88cd7171c33546fd84e2119c0b2815e8c4b0d94312407f84de02d404a807e8df72dbc59a881e8c772dc431d88c08cb32b5432c45678ace2dca37cc26f013201fa2fdc4e30bf515a61378085069201fa204cafd16022c0c25a8b6c801300242b4436396e60d8c20446f787662f541da46f5876e2e9c1d845a396d61ef460687ba8327))) (q (q (ReplayFast.packedGroup 6 0x2eb408f47c983421f224e4c78513360e2a4e2c03712d1270e5808ac8937b0ecc5e883b093770e3c5d08388936f0a4413449b58b1a164c0ce8165136926be4d78b6e936b1b6c0bb8b6893671e144c542bb81360eca024c0490b75022604482ba935314cc4d449af90621b824d6cad7159126ae57f8ac8935300f40e449a782ee133a4ccc04704d107ce5b4804704b207ca4c3cad5159107be5b481ef173207c24c1cb71085e1fda4bfcb67007210bc07740e381c60ac24bec24f0561190612d83108a172d9c320850a92f3279c57e8ac892eb1b8c13181f292e72d9c41b80370da525be0b481cc92d320c441b81ca8b0f161c131849282db05b40ce86da92cb059c27184aa92c70a1c132496192b20c34309826892bf3adc76a8ed712bb19c4751872692b72bfc35f49598256024409149578daa01f43694953889e254604d83ac88bb0a4c22e494996e20a4c29682f681a7072406981ca928726944c64941825e04c45be47b9868a0aa43dc493f827609a22b4c0990ad1231e7c8876d0e62152442b8f991f521cbc39985731666231a49ec41d086a263a49bc8b3073124d65b886cf17b60bf21c2c38517c20e1a429c9cf13110f963c2845307ca2642413cb6902e207dc0f7481d84ee09aa40dc4cf09b2031440d437b86f62072218c37b0862214c76d8eed1daa209a15fc8211b422da46c68873057e36a46de485786f6215a31fc43110a6208407588550c7e3e4a3b3c4310ecd0eae429843107550f461bd83d08e530dec39445958862165239bc8210e6d190e42a864285eb208442a80eb05ea3b021c1c85507051c0e41080eb0e0638921cec85507391d2642a874885832084160493190420afa1c0c0eb10420e0215ec821057918e60758855104218e478443759042215407583748e7303ac41088550e711c7e41080eb0e3d196e41080eb0cb519de0758855104219da1e5c0eb104221541e58ee68e1f03ac410870e8e0b20840758704925b03ac41087031c3d18f641080eb0c790ea641080eb07510e6641080eb07310a5641080eb0529192641080eb0c9237ea39fc00b0e7d1cf6005873c8ef3208442a80eb0ef11cc61bd87308ab70dec2ad473586f61cd21efc37b07bd1cbe1bd872e8ed7214c3b5476990a61da21e2c43107890f362188f41079924964298f789247214c7bd45098a1214fc2af491b84ca0c7448cc2a9075924560bd823a922319cc6ec8de290132034404826a921f03bc5c880ec9217153c0bb8310921302e40914905868612542b148ff9d9618a476643cf94ba1b821e3c3c7079e2df2475c2cd05a60992471cb7316021afa46fc41d0ac51c9669887251a5d0ace77885c3056523765b685d102f608d246dc0eb1042368431e48d9938e264a46bc99b1315233e0bd81f091970dec7cd888d0ee21cd439788c98a921ccc2b988c690f729e4536473b90622daa005c8210e76002c4398d9e80170b0400548539ede11fc7b848219aa605a46aa437b90422da2075c85301d621ec5b3864506f5214e5b8837b008203aa218cf451e86214c2188b66918f4024176469f8d3e183a462c4cf09a6063440c48c38a9a148a460cb730b8e173a45fca49148e09aa2acc5590a9e299a214c42908662df23d9c1f70f6522f643a87d304d122ee57f89f7159122d615183bd0de922ce69881331a5d22c620e8410915f0aac22183b6901f203c5b6404f809e2292455cb2f13da2b22452c0310da1228e5b98b010d89228658085d3076d011644e8c090f8500be01780450da1227e2a785228f872dac3f687c2913b2dac3f687510c41226e44a8a3491332dc4541868e8453135411484d883cf1a3c0f386ca83cb1ae40f286ec912f0a9c13f4431936e10c45b84893806a1b42448c48309fd20a65b88459105209aa06fc4cf09ae0a8c06f8268904f3bac77f8f11104d20ee2e485a6811b023441d488f82fa135a40ecf9b0ee22074446c55d1f5118ae3158a9091173e547d3420b9b66082c6da488982e2138c27f47fb9c0a1fec70348879b421c32260c8190b661302442c5b50501220e40c85e485673be47868f22855f2dac3758c1d0dd90a56157829505652206043879290ff12541348087071921ee1bd803f01d521e6076805b0da921d604383c10ac521ce6d981ff1b690f4e78c83d31e3521c61348793006e1f5a437c819095121b62698bd309ad21ae1ca83c890d3174c2e386c490cf376c6f147ff9c0a1ffc70345fd9e3217f478d4865829209a2431ca8114c9218615484ce90bf15645b445bf8b7e137c269485d85ba0b5c132485b811e02ca42cc8eb185a23b242bcf910aba1db47cc8fa91039215673482971cd5214e7a184351e89206626f881890a338144048e068d8b1adc62186c4904f1d943c187671e761da41e28826907b1fac41e47e596da1fb43f2484f81121a2436a414d883604a20a3cd311a5e051c0a68268908f0aa42f2483f8a962df241ec7f116fd20ee04086d690733c9c79d405180a21eda417c15716f920a643c86c6904f1db47bd881d1f1220967cc8fa89047225454d88f087b70f6c13448219f9215647e5481d8e621cbc2a48733072a15cc1e4481b86f209a240cc4dd16f9205e3f7826a902b1a0430748138d0e2512408c4dd0a96135a407c7ef0d3a1b9a0e9c87d0d96074c36e480b8a5e192a403c6a10c1d20165b685d102f6) (ReplayFast.packedGroup 6 0xbe25adcb7308d62dcc2e685668083010417b49f9885e27e25acc7230c852d5e14985b109510ed61da8bab076d2d5624a834707212d4e5b38087085e052a5a8c16703990ea66788d1b11660ea25a7c5cd0d290e666788399126d2b3e6f28df9159d2d364218ec29697099404c83ac8e4b2fcc2d0439987320a543928d1a934f1e5c15589a6883f016401482fa882b105420f4b498ba2026c1d782ad05460aac20d88ed00aa04925a3cb67025a2baa4a8c5d112a12d160308aea858726dc24a82c304d1254e15585d112a52d0e1e080910ded0b0e24182c281f72dc414482a905ee03ec1d64b419d96185c7664b3f81362c9259eced903da3b2c766890d1d56240c4f98b3b86e2383c7114b399d9620747664b33868a099206ec0dd04d12cae1a38b1e965305944754b2794423e12592c3ad17c20eba590c0a104d12c7e24a88b5076602441344b1d8c8e0caa52ac16709c6127a346c68d14a92c6e0b284a096330e1c04f838e82f305e437e4371951e0dc21d2ca8f0749190e547864286e72a3c1b94747951e1d1a18aca8f06290dd654783748e732a3c39c43cb951e0f2a186c4470686026c37b830d09292c5e2d8846309512c5632e8674962726944c94b1184ca0594587c7cb09061492583c0890c1d2c0e3c28b2f0a552bde4fb8a9b14d91b461d983b108a60ab447840c3818601343684881871e0e2c146888095e70aac33580d1099d16be2d7828095db100425e4aeb96ce00dc3c044db82f6136a034c06900e20eb2574c05506212b9e1db807b07592b7e2e385d30d85104620c8343082112665b9891d09312b6e419882a8d9b27c436648679c2619cc341886695b3014c15a44f187a617f4001848289df13bc2788268901320245b5490d9d9624347664acf9c22376438e4acb9336263a563c4b31f212b160b484a0958702243754ac1966a0da255fc0d109b12ade12986b89567027437749dd82f62772557c85f1536067a555c2530d752aa63948f851115235e59788d6954f14fc5324aa58aae067a551c34b0d7d2a862db85b10d852a5e04d8447075908265b989ed165e0822548c7f10ddd2a3e71882531c5d0af615e8da11b512a2e771834b1dc12a265b58ad70d1205a441986b88aeb16dc2ba86c2936710744d9410381fe040c1c64a87827604641c64a8593361e144e48117070d0fa65b3826510060fa214ec29d04fd2a0e5b8852d05120bda0cfc5c90969013e0cf804e94ff2d9c217803d0cd900364f4800c94eb07f40fc8b7c94e3111c1864a6b86fe155c1558bef09a129865b8841905260bca52fc02b00be07aa52dcd8d0e2236f46df88731b3e1c3252ac1e504d519f67918f250cfa3c143ba441f883e2df2528cfa707bd082648e8a508407080c104849494a724a44e5898886573b54195895e94a32b4c33a4a4f9092139a3a2cadb0c091d063a287411c0a381c6fe8df1178e37ba491c34b068626223f4c99b123a264a3b5c65510b11da65b483bf07761e743f447678ece1daa1e6c3cd0ed50e0e1e6876886e30dc41c142c18582370215ec2bd1b851dae491876a8e17248c7c545958b2a3c7c79c43a58756215407588210e150e761ce8855074a3ad2492c39d1d61210e1ce8eae8b2b165449243c59e7a0f12129cb6b1086094c5b3485b803e216a077cb67025a27a40774a3f936228fa4e1c917138525ce419897282db05840b6404f816e013a485c1a1121501160228b6a93fb20cc5b7479f8f3e2dba3c4c2d50f1115b64fb8b7313fa15b2526c46505521e8a185c5c90cd10036006830a914b013445242c588f60b12525c2cf08ee1ee2524c92b100d20764818617121a20723e4c4790f911a4e23283570552188a33cc6930cf2183a3e2c7c516e11c4639b87108eff1dfc5b348a3868622ba29cc53f114514d629c853516f9291e56b86b6948b2c0435b4a4388ee11e41324a4184fe099251fc68910fa2b944a24a3b90fa2dc251ccf3b0789126e5b98a05093528de29b88a389ba12a23a6cb73122e2b5c45146cd8e9a1b32362c6c516e51b2657186c890df0a0443749c395ae270a51ac47108e6099232fc6810cbd28ce22484109463048c5cc8124945f1d9c3b448a5816e065c4524a2b875218f42ed88731b3d288e4f28a9b0f7d28864928f370b29287e5b384451802181a09bcd31026e34ba50ecadf0d9120e6788883907890cee7668ecb067628663388b70942f3b2c5ef8ecc8ef71dec1d54a1196762dba4fdc9fb14c528364e7899f1325282e44a8456940f07445cb81ce8e5b04cc3968b66921f19844c4414b921e2d9a0a2c819028a052c2414a01823609a24ffcb6d1bde1a0c6fc8e0e926f2d9c6838936924f1e145b3895713fe00f449349ff96ce255c0438031121e028c4ff85628c5f18bc5b449ff81f601cc132492793362dc242dc41b10b51a8e267810509ad1986493892b04cd197e49586a30c1d0d4e32f8660858b0d4c14382c5112d27e601982f693eb2dbc59a84e686f304bc0988379083519ce70a86731bde37e2300c3470b9a180246bc91d11ad1ffe23b87b48ff71fec3ff826a8c072db42e8860293e738144048e0685f32dc417d8bcb05f127ae04b86d693d302d405b826493c7248c7c4483785561bd20cec831106e06744d449e1906a2a1c36449df97960e2a4eec54f099d276e2a784d693b30a444dd49d3823a)) (q (ReplayFast.packedGroup 6 0x314e6168e0e98a310841804c4f96d23684439837498272ddc609841a989b195c1344c4b84ca224e475889298270a8c37a441f8eba3c4460942fb854609a201acb7104ca23ac01a889305f6107c5004c49904212a251fcbeb147d311e04e86d090f72cbc4f6887a8d2f156c39485490d2e0e9c2b982ec86c3113c1b049959efe15745f644a989522edc2514991932a26fc4c84c45832a2e2a621c53b0b5a108c128828096c706545b14c39807a14f421088eb0601058e097813102c6106a5aac12d03f601aa0a0cb55010e09a209fcd2f027e0502619c5dd14c530be5b98b31177526ae59889aa985b1a0c6f849eb810a27aa615ce051c0e29461238a508c33065430c4c2984b60472613c7ad042e02c2612c09b04b6274a611c9690d71308675b8ebe983f019c36a4c1d966e2d2a40fc849103d2f360fc8bcc86db01541b649079d96241c7664135826a09a25f9c4a517e6127a135cecb1d9a24341354b1d9d462c745b8416382ce058a60dcb691b4221cc32d4c039b1a2da46d088731805257e5d58a1712bd228e75f8c068cff26c433f894517d6228a218ce1b08613066598885f13da21ea21cc79314ea10e45734c179336262a5ffc44717fd30561c18c11878a3042218cdef086105260a4814498273c9c5178a391823278c46344ad895e12b4271893e981f389c1b944ef9f4213bc7d14c0d90661b8a605cb71007a2f0248cc5c704ca100448c4c099b7a2e9a181c30305ed2d2e5338c3b14c51a7e18e8b4a86c30d845ff46818d021a7a603ced517550c0e18186ce980b21c420d8bca862f2504518430f9336262a054c30f062e02a2601c70d0bb5300601f803d0d952ffe04b83ac89f313e47d14bfd8d5a27aa5fdc5db1bc92fe62ed871c846f034411b4bf58e522fc634b857282b71c745ac415582aa056c0e7456f8ade2b22218cf051bfa219c7138373108637e470787551d86388c76c8371174a3aac3ac8ebf08612fb67828eff17c52f9e7118370927f0edc573893e97c73c443b28783145e28e43b689e31f323ea45cbc72f119105060a08b7c8d4f026c35342fd85fa2dc2152c2a504fd1c164f2887a85ff0fbc17b42fd85fe2e5c17e44fb8e0a190a060c0c1012e047227cc4f909f609a230fc9e51536187a5f0c54f16d12f7e3c2898e8fff0d7c3ff4bd39df63c342e18f2297a32cdc4e78ae2979f16a44108a75179b093c0e5427d905a20d44b48b7f04fa29d25e5c09114611e2602680b70f11099e133865505c924de37686eb04a624da5e4c82d0dd9193612c81208c3308545b144858c3212121f0c3e10c9900ce56b88ba805b00cc01643af8136274a080c453138e048c20d8b7702020eba4c7c9c7131d2b8e4cd899295bb2b8c56e8b7e978f1c9c3b94bc196e2108417b4bbb96e62b5c33a4bb99c0a07647034bb596de2cc43704bb386b210843e64bb1923a2cbc4c54b9f895212942db8b9e951f2dbc59b86e0882b1db44f1841495170f7c4644a5183b209a24ebca7914dd1b064eb86c0905f244c4174a1f8bc6264a20acf991f0a3ea47ca8a51119101065b884150081181e50f86070c8a0722515c7390ee524de0b481ce920323b460388f084d7240c135486b8fde1fb441e890104d5215e39a8fa70a920f7c43588558e6615ca410c5a90b5a2df239eccf1126d1c2639e870b10ad0eae6e48cf114550e965458cf11b920e92075ca8b19e2372454783ab10aa03ac41087091e65231e39e88c686f71cf41bd48cb8e7a232a218ca8b0e7a10c246dcdc919e2236a5d7c73d10ad18fe5458cf11b922a3c31f477395161dca17acdc919e22a3c17a470399e23724381475995161d622d5ca8b0b550e0667883808c732a2c6788dc9151e18e239cccf11b921ce238fccf11b921c7a32dccf11b92196a33bca8b1b9233c454786768e1f33c4387470599e23724382492d99e23724496463d99e2372431e429599e20a522edcdc90bb519266e48cf10c911cfe6e4873e801737240058dd51bd91de65458dc919e22a3c3bc45498e7a15222b9c73d0ae52eae5458eea975337246e94ba79b9237425d2ca8b1dd92e8e4ea8ac58caa23a230dc2b91589169625484ad0b49121630d84850a512e865b985a5178a167240bc7ed102d2b1637685a30b6e2b12061c03501852e7e0b486b8973b2cdc359482f933e2cdc46c4163894a20bc250816309490f2e5b884210fed0dd66e48a8b19e20dd43b987ab0795232639e873511912e6e23f889e917f13bc13a88be95470d1c551402980520c825ccca7b14c91e2e5b9891d0f1527762e889dc972b217c2a783069727273c4c64b8f9b9233c438788730bb52e3601f82e48e431c841b84b8b807a2e125c4c53f14c92e1e5b98ad50ce92e160b2853d03912e0e1a5891d07192e0653c89ed14c92dee09d80e104d12de6015805f0b952dde051806114012d965b8853d0d9d23d65b9891d148d1eae50b8eb68e7b3fc42e98ff28d0b37246e9873c8ce737fc339424b96d623d447d84590d0a2d9412546ab84c61b8a101cb73166227dc36142018402080c158443b8b622dcc2db87c118821ada125c445180610ea0ecc7f304962db20e2c7ab0d561b940e281d896eb28443704b658d7207643764b6382ca05d2488cb6d1be237f44884b6196e616c41a7859c8e4b2dcc1ac85cd16e61c942cd4b5f80be09a25aec03b0652) (ReplayFast.packedGroup 6 0xafc5de83590b8e17a42c985790d2a12a401984af04950afe62185550a96111c05c85c716da00cc2fa824b095e12a42d48941146202442ac853f0bf209a402382b504c627d212bc22f0152000c03483590b8e2da42e785e90aaa2ef42a5844701720d6423185c704ae118c25985b10951095e12584af055212a42d48577128228c404b840b114a09940ca86fc849717d42aa8bbd0a96111c05c86f50b7e134c21c8941095a00dc023806b056a053c12c88c4845f2dbc5e88034844b122c247820d839e2e440e641f9857e2e9a0f2ca5b174d071676b8baa831b3e1438588ca80d32dbc01a80a906b2171c60c85cf10be28445a54003806a02a45b78b6b10be2d9c3448833136207140548b6b16de00d40348c5d00060d642e38a97095e16c4254400381520d642e38b6b16de00d40348c5d16ce26c4419868916da111c0c68ad7000616c4254418d96de3f7c59b818d1d422dac5b780a9006a01a462e8f051f62386c6c68931057a1a145d48dd91bce1d04682839914b62e9c6f186730e8e1d245b589ff1c520dcc4218e2306e23aac762874b03da2e943ac8b6d0d0637bc2ae8f7f16d2300c2ab871d1d6e1c8c3388ebf0c863b543938bab0ee63bfc5e98f110eca1e0c1c183c513c61dbc3988549074e0bb42b985b10e6612a43978ac7104907165b98c2f15ae21a435c86ed0dca071431b834310ee0c244a288150cfe2fac106809d0da1000e25784ad0dea000c346887712e225120c6cb6f015200d40348b6b18ba14f41ac85c716ce20cc3448b9f0c3612bc0c684af06b2171c5b389b10d1207944198b7483cb111c37a84ad0006205c43b8971128a2b5c2e7418d952e2db2074c849181901a65b389b116d620cc344885f18322b9451f8a7916e60d1c2e388af14d21b9431b860d03ca092c6238814806b2dbc59b8b7101522dbc5b5885f044a2dc40548b6f16d6217c2e383590676317429e85f9006a108401e86cf02b2298c0348b6d031a2dac0348b6d16e214f46058421007a0c0c2fc86930b8e217c0fc8b69177a186440188eb01d2085c0f98416831b026c05c8447152e258437b84af031a095c0a78c48844b2dcc6178ad710d211fc4f6853d0bf208945b38421007a302c36783ef16e227b429e8b67084200f4181847f0bf21a4c42f8b69045e03a437043ef8172111c1fe809b07de0fd41b743fd96ce02e45b8842116d62db41fe840318250ff6304814b06de022433143f584c624221f7c12b16ee185c5a4436f8c121aea117c6e11006094c622422596e62dac61789ed08fe14f456b86c513ee21a424d868910662a2430d86b903ca0dbc112875b0b8a20ac331822f161907ce13186ba80d32dc429e8c0b084200f436783030bf20d642e3885f017207cc6098b6900d2078c0f082b483e7171c4248adb16d21aec074cb710a7a1b3c129860912ae03a4030890104d2289c2fa4069807a14f405c844700d2076c0e6816511d62ffc04b82a3008101a622380b90a7a25844ac809711d605943c68c4c8083106c518403596d62dbc5b388330d120cec5b8853d18ba17e4054869306b2171c5cf8157095e12c45b4855503e601a401a804083f32dac41986890a7a0d642e38b9f095e2a5a0f9c197032a2ffc132403596e214f41fb893f076e2b9c5ff878d02ca00d2020c4df16e214f42fc83590b8e2da45b3899f0dca111c020893f03f207ca034cb710a7a2dac5b3868910662e7c2fc83590b8e0fbc1fa893f00d216b21f7cb710a7a171c1ac83fd07de16c4573860a8b5b2ca43c6433b96de217c60e432b8f260732054cb6f166e02a460b410193c62eba054ce1b1b1a24c415e8ba91bb2379c5b58b6f173a1cf452d8ba71bc619cc71383731a0e2d9c3428741062a2cdc7978fb116e23a8c3a4884318b614f462e85f9067637c42d68d1b11660eac38e8acf1c460dc475581ed1d8a2e943a5875901522dac5b78b9d06762fd45b88b67007a316c29e85ad013631742fc85d1166e10bc14d84e716ca114c13180fb020227a410a860281532dcc7ee8c2f13ee3e444ca8bab065602a4610432b9daa0cac47f864310a21c8a2d6cb3710a50cee5fa8b6f166e2dac2d68b6b16de1a0c62d8b710a7a31742fc855d1d46386c6c68931057a2ea46ec8de7173a1cf452d8ba71bc619cc713837310862d9c01e86850e820c543a48d0717ea174459b8c611d6e214c7618d1b0e96026c45983ab0e322cf47078ba51c461d641b88eab16d236842a588730aaa186432d87230c862c743938bab06763f7c01985f508360a6c370842f08a603ec4f486088677096c59b8f2f1f620cec0f183af18b116b647a87d909cd0cee7bf8f051dfe3c443c18a3913c61d945178bed11962b1c7c284a9144216b45e98bcf06761dca630c55716d1317e40c8c4898bb11fc2318c2e98b72dbc42f8c1c98b3114c14d4c57826231525facb6f166e305c6c68931057a2ea46ec8de71bde37f45b58b6d0d06384c5b78b9d0e7a296c5d38de313fe38a41b98e1b1c460dc449286850e821d1c1ce8d0716ce2cdc7978f051f623a8c75581ed1d8a2e943a5875917ea2dbc42f8c1c97eb3dfc2ae88531a3622cc1d5871d0e46190c58e8bab1dfe3c443b28783145e28e44f1876f16d23684439837517a628847c28f9b119622347ef872f0066156c7c885491f2a0e9c7d38bf505d9315623188210971)))) (q (q (ReplayFast.packedGroup 6 0x62c5b48873122611a460e8f051efe13242f483ed081e386c3318b75181e346c4198da10b860e744598d071b522e3c39c87570e3e0e8c6048acf0ee61c84756892503da3afc3688c070eba1b245e98f110f060f141c189e311963e142ca86391d422d5c304815702c5132675b867116da2dac3418def1b1a24c415e8dd91bce37f4709800b0e862da4439822f156628440a98c3114821c446048de313fe0dcc1ce875710be2dbc797850f138a29cc53e8c1d1efe247c4898f05144a2aec7ef8fb11242386c5f389250b8e157451d885f0bba13244c6826d10ed28ee7c88a3b103d2ace0a9891d16e5054e1178b6d02a62daa514cb3114cd225e4218896845f08bc42f8b6f17c214fc4e24a25966e298a2d2cac708c62e7a117c85f16de2f8460e8acb08c6217c5f0822f157624842d885a4939b00f421086d290ef233431944c996da217c2648a27145228944788453137e27341d6883d156508be5b48b6f15962f8400188770a961554584882f16ce2dc401e8b37065a1084117841702b21b4a584cbe116de000c59b89c715c5186e30d8b6a95972db45b58acb0a9e2da2101cb7315fe080a573cb73166a23d21d4cb671a0e0ea2565cb730e9a24740014abb957a2aec5314ab78032005c00d887095133b64368495d96b21a0c5b5481f9d5a07b475f86d112ba207a52dcb7308c6171c25e4a3f96d61c7c51f495d980e25740e24a4d8ce23a8a520c2951a3614aa0a9c50f02a61d340014a3f8d062d6251dcc0302b528ce3eb896f156d280e51d86ca930b261427342d785ae0a924fcceb70ce22f1a4facbd3164d0e9e6f189fe86cb0b5c1b2415b9bde056c5b642ed874e0bb24e2cb3714cd076e59b81da824b0244092461b8d1220cc30d42bb86b20aea4d3c7b310e104fe09f8d30933f1c8461682be932b00f4628497190660ae24a2c2ad112a2a5a15dc447057524de05c8a32925b2494761407f842e01fa2d7c2510b5d204e4b388128577173415d487797c221da44ec71905fd1f0e44e87c304a602243364821816a20821e5c0d304d10f265b882d107950e561ca83c8921727fc5f348c5834e172a457c1330c1122b614a870c912f3b0c440ced90d8921de43b8b3716dd21de42f8b4a90cb205c375485b980e0714486872713e62d620adcb6b1bb21a0c0ad41538a1e054a428cf871f2a3eac397855b074e0bb45f887290aba3e9a420cea10eb10bee17d86f4904b271c5654821812e049240fc6c917c51dae42f8a63140628141848b69030e1daa0c6c595078a063240ac04709051f8e4528a4082a7054c0018a1109351d6e04d8a308eb3191c3388c068e9321940a2474796da030c1328427842e109a2ffcb090fc50566095812f025a315a0a9cb6f0e8e2d9c5b5874916e2108401e818b1422054c5b7885f1839054e29e8b6502b2054c5b38421017218242ff4749800628441964153825601840a9812f18a91d1e5b7882f0005109e5b6825b084d1cf658088aa8e670b141f882648e471c2c7cc855d1f521dc45cb436586ca225a381c42f1101003e008800f134d0036008801300190e763a3839c862b0c541ce46e58e8e1d222a4c3150e910e9e2a483a6872b15241ca46d1974a1d62364cba51dfd1b165d28efc85830b045d442bd857a2ea21b9ce2906e51a5e6df8ba68c0f181c5b3428185022dca346ca4f16dd1a165278b6e8d030abc49b467f981a2dba331c81f16dd19365ae8b708c872d3c5b6461993f22dc2301c01d10b5176e23081990a5e227a2bec47f0af903a60748b6e8b8b247c34045bf88e618622d6c5e9188500b605b802c82db11e40b6457392162da227cc345149913d60528b7a896300dc256c12d03f6011c03540a98152190a24dc99b11b1122e4a0864d16f9058e09781311282058c41084f5095110e64a08908809304b40244299853209fa211c41b0241105e12986e081870b4c06143fd842a085c47543f5966e0cb21f7c197032a09921d1c92d0c85030e0cb80c286e313e47d0433b966e298a18bce1b17cd08ee119807904750c0e707872085ff314c56742bf8e060dc2140c5b107ce2e8212bc9c71045092e44a8ba2845f103417f41db93962b8a034c9b114fa01a20c1c5db0e3102a66ec892c80d321043644043965e272c4c9403593c63e147cc8f951f523e9c397869680072dac5b780a9006a000c0348b73185e306456b886908fe27dc0218be516d2152c2aa85f5030600d45e88b6e830702e40c185f909c6064c29d84a90bca05ac1d1831683072cc420d8a31012209a402382b504c607844388798808700d45b7806916e630645b58c2f13ee11fc56b8869000602a45b485f5030612bc1548bd1088e02e45988559008614fc21182510bf2129420d8c05151206a436940438aaa156429f85f9094a058c0b28a310086024413181db03c209a44e286ba830f099c456855883072da40348b7316d62dbc61789f708fe00d456b88690bea000c05485e5045e00d45b7806916e630645b48b6b185e27dc56b886908fe179427185f5000602a45e8824b0172111c20d8183030e06140c084ad094200dc54486d2845f2f4412584470a76108c1288ae7095a0a043c98037091e071a021c95912c20ad4134809700860992034c0a906b2118c2e38069045e2a5c25785b1095108be054800300d22dac5b7835908c608bc12b8b3116d2) (q (ReplayFast.packedGroup 6 0xd24dac2ff17cd25fe22989c707651ffe04486b88d1309a424186888e77022439d86b88e072d9c143828d13d209a420d897e8943099414584a08d6327a4132804d0569073e0e78b6a81972da41348793019607ba337cb690332153c45a862d0c6b2da43c9826902e207ba305c17b04b608fa2c2c91d0d65146e0418bae8a1b2d9c0fb87930836140e043814a89b31e7438144c58d62276a24bc1f702de07c2236c52f163504960958124877702140a543ad83ee07ec3c982a313b9003604b800c839f147450881cf16ce2dbc0ab41cf96d2073c2c88593136a0dde4f488a513d6099213fcb190c15073e14587ff039e28445fb85f30bda179c2c285790b220ddc14582cf01f2143428d8b7104fe13645b483bb10320964318427f937613145b3420184c618c20e7ca110be617b42f385850af216441bb8b6b05162dbc13f80f90a06143428d8b69039e114c4e383ad076e027404d820116da07bc57f817d0cde098c31841cf96d20b3c5b8858316ce26ec1de83c104022624558898d0f0a0e1c044846d0c6a2e4401b8269039e1ae441887b288db11b424b8169006e308a13fcbf70b220a2c13f41cf82d21d4c0e7463592d21ae431a896e92f3098c3cc427f855209fa37acad5125225e22c3cb6f1066161a371cb6f105a211437144c5934a131437a4acf96d206642a98ace86ef0ddc1438be286ef16445f180f517ca16141bb86f497cb17cc4128b7097c717cc48e8a1117c6266c4c54be38b2200540098bf716e210b43da4a45948a2dca5f0c253106629fa5e7c43315652f2e61f8a64813f027c03a83b293bf028c03b83b29393250c4c68b67010e27221c4c9df07112ebe05289df17452eae39b8b691b4236a43b94ba99bc624446ff8866974f007400b8091092a0eca5d2c9c7112a23a25d1c0a501060e225cec2530dc10d161a282a90de92e5e1e08091025602ca1c8c29307212dee2e883b892a30c744a84a818a7e2a040e74b7596ce2dc401e89570fa1277649f85e485ff0e6439b8da91812379432482ff16d511de154847713b92d7e154895096bb3ea439ac72f0e692d4659886e0969f2dcc59a891d0ce924de20e893696932da40f886a30f252cf60fd820c933f196c4cf4b2982562f2a58ecdf107452c5e04a8c28961b0a443c949f99a3622cc38748c99d4227e239ac73511922154508839484172dcc2618b2f0ce908166d98db516d2082c1024713813a1c4c08e40d181c2034411a469596da05bc34a495b92b62dca584cb7108322522069c7d701a62d7a30acb73165e24a430a4043934a24a40214b0586960ef44dd4af3892a26ea576c3b308a623a2567c1fb0096177a565c4950f3a2d42563c7cb0bc92ace29d8884943b14fc2978af68273120c40c804704b204e409048779f223e1c7ca8fab10ed1c8e7c88722933b267450e4a479f223e1c7ca8fab0e6a0e5442a881f07bd29162e484bc9483120c15084d88c9f2db40bd864e904b244c41241f380a607cc09047fb84c61fea51dc17b16d92896424882a86af025c11942d786ae0b5a1b3c42106ce24da511c26107251b0658286c086470a84191832093ff06640fac79303e9276e027826483a7074c5b848d591aa0b924d8cb73166a1262490cb7315ae062a48fca4516e524560bd89da840b0814134490d948e2dca44ec2631555222e0f9811c910f096c25b48779192207c1ef486d9396262240fcf910aba222a0d0c1a303411fee0be83108fe32db412d861a8ee721cc604474f8b8e2bca264c05304b6132235dc8450d751a260b889da8c972cdc511461b96da17240bd82328bc72db42e489148b4b20c4370450f8a66192a278c711110e1a5a211c5cd15d907a60f48422801f171c00744df82e2138c43644c9889e0eba01acf0517a61e0c51083c5006906860d08264896720c437043ab94f22794537422f9bb2378c44e8b6a83171adc620867482b702e412d809b088e25820abc8330dc1054e75b87570e9e3b2c766890d1d86240c42187fb027f383c1b9406996d2155c117885f16de143c60e806916ce2dbc1178a1116d620cc370406980d22dc429e822f027e102c605413f80d23a8c6f78d8d12620af40058b6d16d22acc5b8853d16d61a0c3a18dd91bce37f470986e510be2dbc7bf8153045e143c55d8fdf1f623adc50888731e5e244c61884691e0a29043888c091bc627fc1b988431d861d2c2e385f90aba04fc0348b710a7a2acc2598b16827f3e442fa8147027e20cc370413f9a0e386c3318be71a36207c1d5815a80d3217c5b7822f0a1e01a429f89c480d33adc3388b6910e636340ab8d0507321c446048b6d1bde24c415e8de91bfa219c005874116d637646f189ff06e60e743ab885f16de2acc0a9822f0a1e386c5f38c03124a056c60e86711d863b647568ebf180e1b243688b6b14222d9c42f850f00d203a468d8da11c3617a434488330d0637646828abb1fbe3ec40c58f7f0b4a152c231855d0c362e7c3f684df09e204fc3af87390ee63bec7898f2707061db439882ed10aa1cbc7d48f9913c60f145e989131e0901a65b58069136211a44e2861b131a29cc3f887eb0bc5055e42f8b6f045e143c0ab853f1389058e14a83991a3603a4683415796da2dac3418def1b1a24c415e8dd91bce37f4709800b0e86217c5b786711566054c117850f15763f7c7d88eb71422) (ReplayFast.packedGroup 6 0x2b64fb85d116f62b1c051848280bf00ac6d08b6907ee0fac2058403081a2dac6ec8b6f1c361cfc59b805f01d2072407484030816017c0158b6f166e2dac5b483f707d61e7c0b7806704ca02c413880af015a02ac10a81d116d602bc5b78b37173a055c2598b8b16cd07465b88b9d0f42055c33184b317022d9c0e8818f033608ac4fb86af0ba201d45a489cf030d074659b8b6909862f4458b822304161eca0b7cb6f166e2dac1f5840d173a055c36a8b670e362da40158b6f166e100c205805f071609bc20683eb16d603a410b8457061226c448281f70ac60264008879f173a139c3d081570cc6298c53280ed1566213442f853f042605bc4e08981162905be5b4816f03d601541e183f708160744494897b03da197439588f70dbd07b622d85d701a208d434f839304820ab418982b1067e144a0e8c993097619d20e4cd1b0136096c14a811d14621cdc5d5805500a60af46f48ba91d6e1d04607831503da2da45b5806704ca02c405780ab00fa2dbc59b815716ce035c06a89af03a207243c9853f179619120f6c15716ce341c59488b3171e08bc5f389251d861d2c1d18b6f166e055c5b3826f042e07b418482e5173a0dc21d1c265016202bc10a81ed13ee174411485f5173a310c2ac841b0a7e1eca1b8c03f0da907b67ee8b6f166e055c5b388b31a0e346c70d8fb11362298c5328ef110be2a6c2d581ed16de2cdc41886e083db36340f68bf50cda105a0f6c17b0ba2170c7788f7f11be0dc44828483077a1344102839b1e0a1d740c9821f048e37c470383a30e723ab40f68ebf0d8a071478882b31e4e30520c3c655030e1f1a115ca6314ca217c29f8ae9171a0722105c20b15a2130c59b8bd10f821afc29f85370a7629a442f822b0ed20e3c24684ff152615bc4e084fc844702244fb83090c8a292430785d1013e02744088269161e1bdc444822303250cfe19f827a89fb130c10589930977265c32e445796de2cdc0c8819b173a055c36a8b67007e099a1c5cb6f01d2100c205805f166e2dac1f5840d04ca02bc1c58b9d09ce1e840ab86d516ce00fc01e82e516e2015438a86a90fd224121c5c0ab015e09c45b7802b166e2da41f58403081a130c5ce87a102ae1b545b3803d16e22f4448285630f3a125c540885f0abd0c3648285631112064c2fd82238aaa090429d82b081d30fac20680e916de2cdc5b5806704ca02bc1118b7912e61b82074cb6f166e2dac02d86e080bf309c5b9402b96de0b8c170840b0806017c5b4817b0055017e5b984750f59016e129883310f100ae5b58b3516d20fac20680e903320c34332897300be016c015896909fa177a186cb6901d2066428880568447098c273418b84b629c2074c4bb16d61fd45b483f707d6100c2068c4d061a174420183eb07ee0b445b884bb16d6313459a8223139e1fa45b48199120a062c2db88bd0fa62d9c13480e900e9062e25d8b3505a22dc416d89cf0fd20fac48280670f0e09c417180b1092a2dac3cf87f516d20fdc20185e1012609a4322818b1252130c1da8655055a115a186c09b04b628c41868b6903322cd448e8c51121a2eec490847f0a9e2d2405089df160208d2186c30d092a16dc1c5838f00fa26da186cb69013628c412d8199166a23e412d8929061923e60c586750d6e11fc2eb854f061a2d2458080a111b917864e78b3507720ecc15689290bb21adc4cb89a30bc2149c02a88f911dd314e54d89d684472cd44e787e9092a2da411082230cca0ecc4198929162e2d9a626cb69033207dc5b4854f03dd2c5e43a88bd04d210ec2be86458ba217d225dcb69097611bc5b1450b95360eaa25dc2d116e20fdc201840d0f0e15a45b48c4d16d2026436b80890a162d9c5188b1700562cd45b588330976191462989c7033214bc56586f698a72d9c4d28199132624a42978acb0ded31462e985cd11e9313604c8b350ad22d9c5b588330cca3134424864e989b2dac59a8ada8adf19742b74c4996ce04ac040814a8453120c11484ff054605cc20d4c4786762dba590c5f50c1622245904a71813629c2622c9ed170d21064208b7098872dbc41886e08b4b2dbc2d240dd83e2015c06e4c3f83162dca61ec04713fd202e0e7846b88d6202a618c28b07d101d6041807504691dfe052807b04690f6e14884a887a73c6c1e983da89272b5436141458096124a0a1c1450292050c241463795d61dfc241456b8f9e18dc2b541b982ee09920dbc1b9036e1b52543c19908c214bc292820d09c2143226ac12b0efd040e543810309a930be20e8085070d092e54d824a85f314cc17c44a38516128a0edc91303b530b6052807b047d2f964fb8be480af07c402b83109853106c12289409847273c14d4bcb9796299a610c7fb18332efc0f54c0d87820e2a5faca790e3700f45b8413382661c6a5f6c9ed17312d3e5b98b351252247c61e88e295a72b4c5a7407f810a01fa2c2cb350b092afe227811e90ab11fc4fb8abe85431e5c1508aa48e633c4c3b28a2f0eda1cc417688550e5e3ea47cc89e314722fae2e18f2697cb2cbc54d8a6297c7114c223898c957f2afc267496d84c20ac24b5c96b12da2dfa5d7cf910e163e6443b4b91855a22541d84ab1826210fc0914a41896e07c402b80de93d7290413449dd84d20a3c25c403996ce00e409686d293b71e0c51c8f911efe278c7cc87710aba))) (q (q (ReplayFast.packedGroup 6 0x2dac6ec83a6894b059423384a4831327b4287416b96ce04ac5a940e581ca05ac0c48b7c87630a8c1de83b08aff03740b882688adb1074482456b901e11622afc5330592230a29ac5c7068e22d2288c3470ce9143e56a80f88a0710741b844fd8bf60332267c5b70b62247a25dc4610a9e22242fa8689083612d602382b48967081c15188a0893f0b8c452449b8a6610b418944978ad2099223dcb711336280a22dcb69032e096c02686a888af1184448444596e616c42318a44804f009c47f443393ee2a6c5314423980e216c4818eca8823217c47443eb8b863c8a1edc26309cd0f4e5b989ed0c4d0f0e23180cd84d2120c1ed40c7818e03341c343b5869e24da1d1c9cf0fd10e2e29785fa86e32d9c20d850304d10dae5b4854f119d0d9e0bd805686cb2dc41688b0886ab2dc416a87a4867f059c0fb820c8627066444f430d803a005c1a5849513790bfe4f4815716cd0b7e223841085830b046d982bd126236345e18db485bb2d9c5b8842f13710afe29f8a8c85032d9c01f836a845304ac11442718ad62dc2123c84909cd09064cf8b6a84570b1c1b34045808a1f0a112c2bf044718f417f4221923a2c12105c63d136907b65a88b6e83a3108c5b941c992521cf20e3c92906962e9a0d2c88716d1066e24b8b68832312cc5b7418b9226126a0c3c9cd16cd055e0ab8b6e82eb0b24287416f886616ba0a8c84915b505265b985890b3503e65b986c3186e19d203fc35500fd03de0438b9681e709445e740d984c61c4a028c2dd00a1013e16f804e81af11ec1b240b19422139a056c3d31e3100ae5b884190f49009e010801d040900965b788330dc1008e131884904650056012840b080600545b985cd0b4216dc0118b7105a60b343d6840d0f2e026436b856901122d9c5b78b6916d62cdc4198b6b02f6009a012cb2f004a098c27340278cca1bb432787f3047d00960118b7116d200541698025013223ac3e58b62804b2da400a802516de2cbc327884909cd00965b7840d07ee2da412d809b023a01543ad818b00462dc416382cd05a600540158403004e174407b80a101e600940158a9b13ee0c1a012c17b0906009423f864509fe1794134885f03ba078c2aa82ad048a03641238b6b11d205d44bf826502a21b5c29a80890cb21a02012cb6901361d6c07b80a10316120c0bd853d172a009427f82690f9603641238b6b0dae02241498569093e2d9c2db88330dd9009e2e889ed16d2062c6238b2f17da27b45b4809b0eb6217c54d817b0c16028401282690f2618d406c8b6b032a09940ab8a650dae2d9c29f8bf501ae071a012c2a309a204ec1dc40238ba22da40158015004610341fb80ad16de2cbc353840301ee009c3e58b6b02ae0092013c18b0eb6096c04d811d01621a9c0138a9b13ee0c1a013c0f301422d8c0298055013619140bd848304d21e4c40888470bca13fc13b824502ce0994156885f0aaa078c36b88ed11d2022422c897712fe1cb40a88b7d0a76083401340f78136182a058cb2f01362f94431870108fe217c2e88b20815b005420587248047005420587250056008c59789f71536298a004c9d115320022021ca930fb5009e22282530c0d00962b48b6680472da42e8817b0046102c00a80270e4a2cbc0128b690ba205ec011840d0806102c00a80270e4a2cbc4e787e907ee0fac23f8195008609bc2b4830916ce19543e7404384ca03e442380fd09c615540588b130dc22d9c1298b171566052431b4025972a03f40ca826501321e84331823280470054205872516de2cdc011899b123a1762011c40d16d200545b7802300aa0094056840307d60fdc0c384c3166e273c0c88b6f166e010c2d28b6a808700542068569004600945b48b6f166e05ec2e883f707d6100c0bc804310ea1f2c1328645102203e407b8847099e138c112855510e205bc1c7419196262d9a0c3cb3716d205ec5028b950f42010c0f840fd81f203f4267416f84a225f2056cb3702f617440c8819b0f9e2d9c5358179139e15a413287cb01f2133c0c781868047102c00a8b6916de100c1fb8b370e4a0fac01189cf166e1fa4105405f94f22992011c5cb04c6139a00ac02b16d20fdc1f5840b0806103400a826d004e008c16e802505a62dc4353805f16de2a6c59b80ad08fe298a056cb6b15362cdc4fd89cf02de2dcc4fb80090fba1e7c27e405f96de2cdc02f826d16d21a9c5b781d1015a2dbc59b8b6902f617444e78b6b03f607f43ce81ed0622217c460887b08c615fc322830d03921e4c0d2876b013d02b61058b7280bf172c13184e6802b102c02f801501fa0a0402f82cd16e200ac5b480f901fa02bc43d8b2f01ee005400983f7080610341838a6713ee14fc32285f90ba205ec42384cf015a155459783f707d6102c20680b1173a273c2ec8b13124e2d9c31b88850e91082e59b80438ba207ec0fb879d120a010c3c986450fa60a8c1da89290af9010e43a809f00862d9a0f6c2210cca2dec12988330546255c3c941d196d21a9c59b817b0ba2076c37086630f422dac4fe88010b960c4442f8469075907263ce81f703f61f4c45e879316ce024c589866109860ecc2e68b7282df2a6c59b89fb139e17343cf85b10ada2e843ee8a6d0986002453e85d9132e15ba080c2b717a103a67bf8100815b062c3ad809b015902c64948950815f217c54d85d10969) (ReplayFast.packedGroup 6 0x180e3bf8602911b1d044464a81981e0c52446c88d0629219e4338c0e94e337a44884a6d94da36841604a6d801637646f387411c361522534c42d1505294e14a873682a30a541cc8d1b02a2341a522cde91bca19ca333cb3113da199a520c4750625280e0bd8a6a93fb2db46f786830fed27ce0058de90e81256e59889f712b5219e6f48dfd10cd0e0668d88b30701277e6f78b6d00161d0c3a086831bb6379a4e8ca1b1efd11f60bb819508fa240c5a449bd945e26f24e6c2530dc11bf60bb86fc92bb196c4ae49bd93b623264648b7093733adc75f85ba907700f41f448399efe1d7c517883901d116264d2874884bb20c45da414382862da45b6825d02f6162403b8482886b2da41b8850d04b62d1c02388c481db2d9c21a80ec834f06a40d380f08feb1fd441d49b796d2098c0be8c2084ff2dc4149834f04fd25764ae8b1c936b05940ca8b1b161a0832250c5b1067e065c51a84a0934f0594106499f867e106a4c1c33d0cf926061de89d88cfb096413082b08aa315441c946198eee19f22dec41d0c3113d602385bc846f00640b38bf309ea08da34ac35902b5143e287812982ce1e5203ccb6d0136096c34a8079083604a413446d596ce00f421786d486c724741b1497d955e2da24bbcb3506d125c6598819092872da42ab817b1286096c0298c18845f3684160800b03f237a43a08d070732300c6f28673181e0e743ab86d11db23b0c492822f17cd0f2614b887d0791259e59a83a292bf0d1c57949599e0a0aca4a8c70b1f223e645d78a11148d0f2e1468533079518462e3861087d73bc43bb83ea8fb72d9c40183ba8d7b20b43ed46018d0e1fbc4b386bc8b77257c6034061839e180202cc05900c216ea393c09113be28c22d3cb6914ea06640f744bd897a073c23a85a6838b301c0e287ab0e4d250e5b480530aae0eda49bc2a715490f561ec83d514e9148e16885f30a4524be009801117f915860298560924f0664010801d0032153c31a491b96e626c46208ae68e5b0b8427c417382e6138c26941379a6234bc09b872d167124365498a7314dd048e22381229013111c05c8b28836b06d4404490390be153c5a548f996e6245c48648f781860992476cc1906211b0654f884d165a1b02327c9e30c9d04a6023812884bf097c1c948cf833214bc5cd43578ba62c041ab48c393da2992460cb71007a14cc21082d1020d22365d48c0e8b4300545d944bd8b422fdc25e431f80aa0c7c474481589c2138c20d8447056a256440a45ff907a04642ff48579efe1574446877d10ad228622989cf13a508e66ec865a80f32db40498079047104165b4830b033e04142bf475588a626223a5c74b0eaa1eac76143b590ba0ed2448c5c71655221e6ec8ba88e1b0e6438641e583ca2daa407cb37172507960f283991a0e2dbc43d41e583ca300c40748858bd217bc5be487b966e055a43cc0530892274a431c9c71285216e5b485cb075a04ac04881288c830d3c2e743b796d205ec32043a78042006c5794317874e0c5a0a6cb69009a116c12d809b029903fe07f8117076d0e9e3d383a69057386c607480f845e386c5f345979fbe165c7ee42b1856226ea30cc0150f9907c65b882d50c310466425883c81bf09a424a82a3071e04642f2405780ae037c0f846d3803e008400d85b10785143e36981070a1d201e1bc8a30844b089475540359e0a3bc477c8f1317d60e0c15983c513c61dbc01a40d38da6255c06947ff92e61ffc0a5400f8aae003a400c2c504c90426084811312311fde6fe8e128fd33adc33888a2814b2dcc1a388c080f301e405283b28fb7211441547cf890205d23e2c2870fed1f0e59b898c8f8325c45b5430d81260c323d9ca7914dd163e2c78b7284672db4049823316d6174c2e684928f5b05a43ca45e3966a294a2bfcb6d02f6015c2f1861b00f215fa01dc03b03f6072a3b4c76916d11e965b480530f372da40bb87698aae0c4214ccb3117010a0e14182988a0311fc2808b888eb714fc5fa82f68e633f7c398475380aa217c1884749931a30d44c5473d8ea61e6a0c4c18916e515d654d833a847b174c2ba40dd81ba08f2226c5b1089903e632e80f88e7324bc403472b8b6e16c407c472596e210bc01e87908e433dfc4f1414596d207ec0a2471b85160b5a278c3430fa5089646d8dd90e3a0e64278822f16d61c841128bb913e6001410247198b6e21a238acb3718451c4e51c8a2109d30f34391437986f213a42768940866f23f419b8b708e032b7c58f464d96e214cc164864c8def059c13446df8b6222f236bc08718191b0e2d887d310ea269a26cc4d903951aa63b888508d4f16dc14983848d3f05cc26b43ff96d22dac5b78b3516e206640c885330d3e0b545ce815716ce00f44d480ab085a01bc1ff469f96de2cd45b88b6b02ae2d9c14989828d333afc211cc0708463b32340cdd916d637e438c8df10cb3058c601464f9f321dbc5ae421991d20864477463d96d205ec2a784770126068452046278ba2246a0d1cb69034601340d2460f8bf613f4303c01f06e1178605c89888bbf17d4134454d8a9a11d433543b9868e12541dc42a5946a09942008289054911362e3844c8baf2da415480ae8b1f171c2c744a788c6206425345af96e6279c5c3407780ee028411a459b96de2cdc331458996d215540bd8a5e8a1f255c34c87c4874f)) (q (ReplayFast.packedGroup 6 0x3a8c5b88ebf0d32301c0138bf887ab0a4c2d8838f16320f52377cbfb0ddd2cfe38b8d1a96672cd41b44b2f980e376417a43c38b62172c5bc81f70785280e2e88a02914705ec2ab86908e373adc451447188e21c6a595c19908652c860b2838f0f1a1252019cb31123a00ca56ec84707dd057652e815c956323fc5154a599bb22fe2195cb3702ad0bde54d89fa820f2dc429e810705ee0a2413281650655295e2b9842c9433025c24d498f9d9a3adc44b4493919a2632239c473163502ce5b989e7092501de03b80b28ca73c4c32948d99df63c44329485b96da173403a438f852616c41c746e9882e1e52310c2930b620e1a22ec6e90c42022422e481b9536298a112cd1b1d462dc4440815d026e08923d6c08f0256049a15ccb6b053602e45b38156855f2dac57282b9055e1eb4375480f97b22f7a27ac01b0032106c05c84f485f30be45b847ab9252109228cc47f0a32298a393c53f14cd1c8638e8b591d462dc45e3802706e91bbe6fc82c08c9f3e444928f110b861d7c7938a2f1472193a36dc89d05691b162e085b916f91ace4ac87128d533be432946a785661c4a329c77707423ca41e283830c9d13a67948f230b2a0f1427446199c362da443981f917f61a04160460b8a5e0cfa25dc6b7187e174c25d45a395362e922c7c4630be9148e20e8785101d012e0fd804b00d514861f78b6889b716c45d040ed81121bcc07644bd8a5e0cfc36f4041888e010221bc875139a21c2215c70d17f22d6475b8bc7026e0dd213fcb710b62106413f4425934a2362209cf990d510f9621786a6874318641f543499df23bec5e38ef113363a8a062c349166502ee06280bb03990d8e78285c3168622d42ca82050c710d7e2a784da8647155c029844906450a76132834d05390b5637389b70ddd09f6299852283af2d0450c40f1951203c436841d5855617442278b3e82bb220436280f18f563afa057c721118d0126224804880bb25745e3402980ba00a2038c071015e2dba038cb6d00e22dba057cb6b015e2964168851d02ba1acc5b381d5106203c20eaca5905a214740578a57136205744c885170b8e104c5b48a95153a14845ed885f007a055c0788253106a1e540b4883d0dd60224336843707ca288c215827c82bb24741a5858e81e3296437040af94b20b446118a5716d626c40ab85c7015e244c1a586e116ce2a6c5b485210a2e2f6c167851d10be094c41889a9007600f449380ab179a25a424d89e900ce223439380f1086e10ac228841b02560a8c40d40af85a2296452b82cf05aa2a7454a8b6916d6055c5b38a9b1362171c290851717b6217c4c880af04a620c4416883513522b7441e803d124e05a405589690dd610044f48425109e1a8c4d083e503ae07544c7885a815f29643704071859e0b5452b80710f4e26c45b540719536174452b8a5905a22da428b891510be308c290817b03de057412d80570a3a097c04d80af06c6182c61686b30142020c5b38b6b13620e8452b89b10136174452c8b690bc225fc1ac8c1716e201c41af81a108ea17440bd86b316ce026c12d89e90f121fc410a86db047e05a43f985a304a620c45c543a19652194c55883a101ca12f258ec85f16d2096c0bd80470d21277641986e08ff71b9c3fd86ee91db2a6427e44b5825a12d2457c8d30db91a5e13184e687330e6434b8da10e1917de2fb89dc8d2323b45b442c19bb20b045b5460196d61a444578600962f0ab447742c196760b043418df117f120fe2aa883e87ab0f543c947ad84a61eb230dc0650c352c5614985b1185d2c4e4398c08961f2704586c99713252c264398bf8960b0d0c45e4af39bb22572574c8b3147d1fc65b687a70fe12b862e382ab06c12b6e3fa891084bf114412f489188a6271c4484ad390fa266c36e472796d201b403786130e4e18d2559c9c712562622557c45312311f4e2298447131101f61a189050fa601f41344aa788c612e254fcdf9027d22360378c1e8cb32cdc32c4295852a1a5c6d088ac8e7f1cfc4464a818fb61fd43a089fd15011ffe3ff8b6a950f2a1c5b346c59db61b12364cedb0d911b4676d86d0924b3b64364474b924a1d2a52ec9251d89210e421874a91b7210c76243739c220dca160ce1117cd002e160800a857b0af46f347f5857a37a23edc2bd00151c7646d871c8e23236c6f2439987321c4239bc3990e6d0a5614a8710845304b4114469f97ba1fd2082c10516d9053605b814c8aff15fc5b443ab966e0eaa31ec0990c79004e00987da854b29744c540d196da034434f424185960a92111c22304812a662978aa68ac315845b4406180c22d6a43dc87b16dd16f61a185bc8eb729e43ad4a7195a62dca186c9290619124e2498b728d4f2b5c353444d868e11324d5c9f71355135626a8b6693c32b844f04a4593ca314a4f9ca9916e5256e4ad8b728dfb065437e425d84ba2dba4b8c97116dd180634e8600863f217c18f4927924e2da20dac1b30369219e4e586611325196632c88310dc10c5670d83990e6e0af45d589f3062a303c4338a4493bf346c459864890cf36845b48d1b11662e3a0b1ce1b1b420b045b68def13be058c18a8bab10cd151e4cb854682a307e46d082c114e229140a88c0295272a4c5b78b310cb12a665988c448cb3368416081f913e6386c18a8c0f14e219645224a9392e22dba546c4471849) (ReplayFast.packedGroup 6 0x1c2c7cc87711711001e0038b6d02f62cdc34b81d2800f2cdc003866281bf1b5c06f4007800e2db40bd825b03a72cdc02a89030d2104065b381e905020dc2003cb67000e107459b8b9d01722d1c34b890300aa1a440b883710a6a07240524007966e1a5c0808b7112060154348817b02fa1b346838b670e6e0e0458988731b4227e45fd817702e21af40038ef10fb61fd43a08ea1110e1b9441588430b5629e4797834703a6271c3a489891346265c48781bb0ca208e40cc894f129a0b5434e87ed105108e65b88a7900aa2d2c50c8a65152a2a743638b7f0bfe282457a8745128e0b520e9cda10d062d9c4598d1b1d422dc47788d071e0a14d42e385c308361d7415a82ff1c361b841a2890b10620f047558b411b1a19bc7888fb117023c9c0e942259b422d9c4598d1b1d42341c6ec84fb1c362104627865283a73f7c11c871316b221044ac410180aa040459b89030d2e1a440bd859b16d9040608089ed0149040622681d3089a2cdc0808b7b14ca14fc11281c9014908965b380b9085e00f402a853505be111c28682cd037a0fbc03681c083a72db410b821503a611d424d41d396da05ec12d8b5b183907063d8888a82031a0c2268d0716ce1cdc1c08d1b16261fd40038dd9175220ac6f188b3085e00f432c8ef1166e3e4443980551e5e0404136865112061a5c5ce8da10d2229fc44689f902f605c40bb80870f2e060c6f781d704ca126c5fc82c51f622e645328c1d06063adc6c68a790e9624b427d82251d4616ac7568bc7046e3bec1d08f1317d60f145108765079a1c2c3848f991fbe1dc40e48e1b171104065b3842f007a2cdc2268055038214cc23a83130201070659b85c7068e298c34b88e116b626240be86cd0986173a0dec05512d213ac13185ca82031a5c5ce888d14ad001e080844d16ce001c5b681bd042e015438a80150f6e1e5c3dc87a6837b2db40bd825b16b62f1402a8b6d037904065b88a79133621f423d86dd037606fc08089f1166e23444eb41bf96e229e423d81bb10fa266c36e8b3711a223340df89f114c106fe5b88a7908f606ec43e899b166e1efc0e941bd966e05ec12d8c2508a60ae43d689fe805b065c0164007800e06f432a85c50c1906f6003847f0ae62cdc2268b6700aa0abc05c81c1037a194439e860d06b22ecc2e3844704de0c6432f82cd11d62ca41f780d901560eb43cc8a06800f166c2b98b7b055e06fc0e08007014a2cdc3fc831715ca24744558afb15e210f450f45738e2a2d9c2b94317966e20d453b899c855f2d9c3438b7b17660abc751889b13da0292157cb37135e11345b3803d0d0e108457280450bfa0b1c75b80c31a36341c39b838116260b3418b8eab1d7e1a0c3fa8887105624b44398b3716f636844fc8dd907fa37bc5fc8e1b0d321b241578b59178e3bec7898659108603c43af8fb1116636343f7877913da3f7c2748639108a3c123f7c44d16ce00f4343842115ca01142fe86590d06341c39b8d1b07022c4c3fa88871056210c1638eb701860b3418b892d1d5603c475f88731b4227e46ec83fd1bde2fe470d86990d921d7c1578b59178e3bec78988b31b1a1de44228b67166e2dec3fc8d8d1c360b1c75b803d055e36845728421008a17f46ec8fb11166346c34188731a0e3c1431c84e91fbe24744558afb15e22d2c47087ee913729e459b8a64908b072405247ef93261b8c21e468796ce15ca173cb370536238460e42af95ca3b2c15782e700890ba659b89ad105a211427542af91fe00747658b3905d21a1c3f782ae8ec71d8c44d4a1991a22d2a4d6c68b135908c604e805510be2d6c11882d493ff2cdc60e890313fd15ce59b80550536139c22988e104c630742b989d308ea286253dc8e718390b2e0068347001e0b14165475b850e1d6a165c2cb06ed1cf653d873c892f200c24b4b8f96e200f421782930e4a2f5c5b24b8d88ea05d25c4c5c31e0a3bc47518d0716ce1a644ac8a2110a21dec3ba88b3189d2df63d08b5b14c52dee2a7827d88ea09f25bccead1bb225723fdcb3713ca2a6c3d947eb813a0b5234ecb6d0d3a1fbc3fd470f9bde2fe46d0870e8ca73be43294007905a21143f5800696c71dec3ba8b5d9bb228aa39ec8310e79270e5fd8da10e1d1b2e3ff826887c32cc44f689c286db2cdc0c5427d833209f2140c979168d074e0e986cb06da0f8414049ff93fe11d43514b5b80aa217c34841f5847607d2571cb3709cd298615b8ae294b3060c16047e596da2c2c3f2418996620622500cb370b111bbe6f886ee931f21cc5fd485b94b22d6211bc8d111ce08da03bc5cd068e024c1e0885b0a3601da37acb350de911ae1b98683027d0dce5fd837285b70b6c2f9846a8f5715747bf88e71d6e1d5c2d5875d145e231c4f18a391e4e3c44440892d060637645fc43d588320f5209dc13b0951131e26584c70d211c6e54d8c328c372cd43d5458b94f2183453240a38146158a28fc51f096d137e26f89ea8b032344473898e85fb37645d442f396e210641498b53071e298450082fc80572fa45b685bf16e200ac20c83fd11d6186c31042379d9a1c6a015cb7108322fa41c7862116a60a4c29e827f00560bf4179858b0b0228d408d8065046e09a21b9cdf11bf229641b941c995aa0722225c5c10896288a5a9c2930b622c625a8c42f010a18825a0ceab02b900be0178268804f))))) (q (q (q (ReplayFast.packedGroup 6 0x139a0bacb3110a60e4c598817510621b821c9cb31086505d60038b3102ea341c5b383150726017433885c31de2341c39b8b6707021dcc3fa88b31a36363438886731c36303c1d488730aba3e447978f051f623dfc02a898b13121f4c47088e5184a36844e28eb716da37bc48588b7125a08bc3418a3f04121d741c48b2f119200d202ec195032e03142e18ef11a0e1cdc5b383810ee61fd44598d1b1b1a1c443398e1b181e0ea4439855d1f223cbc7828fb11efe2dc47518b8f0a7a0a4c21788431d6e376443a85ab030610c43ae82c11fba3aac5a084631d7e17ec0eb8c071b42017401a43938a82001c62e81751662015429e8b67007a2b5c43485f5177e139c4c48417085e098c22988a10f2a19b41d78091012e05a40b3808916da0fbc375826908360a2442387f316aa0ce41398003091e0e4c437454196e2235a1b7c26306dd05d6598885302ea0972218cf2f1f62210c5a685ab107222042c081d708d217e20bacb31086610c42e18ef11a0e1cdc5b383810ee61fd44598d1b1b1a1c4433983a910e605d47ee87db0e823cbc7828fb1000e3684324846b073a386c2864431800e15747c88b671166346c683873707021dcc6c6871102ea3f743fa8f2f16623ec47bf805515ae317443485f511ae2dc475184171312196401e87d708a623944668793184a3adc7668bb908622db2286c8731b1a341c105874b0b5620e40ae8af31d5905d60ba8831151d05d65988fb116ce0d1c28688d7000e01545b88ea30a7a37640ba450d898627dc20b89b315321b0a261cd8d03ca3684003855d1f223dfc79785c31e0a3bc4683873716ce0e043b987f51166346c388867310561f6c3a0839d0e9616ac3ae8a2f0eda16c44c088731c36130c01e853d085e1ef40de44c39d423aac5a08f111e4e28e44f18f991f521cbc2ad839517e21ca440f8f85144225644208dd912b9126e1c280c7038b03243eb40bb96da37bc34180ba81bf118c2e385b10a7a01bc2178293067e188406f8a37019219f425a417596622d9c56b81c5135605d45b641c59a0e1cdc5b383810ee61fd44598d1b1b1a1c4433987db0e820ea44398da10c9211ac1ce884304463aac52e80f11e5e3c145988f7f0b8e163c4cf8e1b12ba191c0e286c91e221d945178101184a096c22985e1056905d66128453131104066c68b311f622db46f786830066313c4ed4007820206640038b7316622e04080800702ea06540cb8b731662126c5b88b67007a10841a587cd059a105c1f44175800e06245b98b311fba341c39b8f2f0f162e04751865902ea091c6d08df11b521dcc56d8da10b863bc47828fb110e6139c70d8971167e1c1c6078d8d1a62210c10580a90b563aac5a086470eba3c440e28f2712b210cc389417596ce001c5b98b311702196475181890f16170c7788f2f1e0a27b4683873707021dcc43987f51c3605d46ec898f1752060c60782c110862d0475585ab1e221d7c7938b7316623ec47ee8307086608dc359449b800e27ca226c6b708c2174c351443d90ea115a104c881149a2d02080c055020205ec104825b096d0e86080817b041201540d24209983a096c3a9410182022db40038b7310921bea080c101000e2db42ab88e7169e113c5b98b3515aa27cc4f6834b15be0c1c5d388b50f66193431a41b9904206e20c4c18916e504061048b6d000e2d3c1a18b67083a111c5b98b35017201541e985d3116a240c41381008413001c104438990b63ab216fcb7313da29c2104ceb71a0e1cdc5b383810ee61fd44fe8e1b181e22cc68d8b73166a2db443989c3121624b418a874b02ea2d3c7828f2f15aa3f7402a820304123bc448188270b8616ac6d0875d004e19c44408f111e4e28e41e685c31e0a3adc683873716ce0e043b987f513fa303c4968ef111023c447938a391f2221cc5b98b351fba15743b682571b1a20c454742578b863bc47828eb716ce22cc68d8b6d0d0637bc6838a3f1d5a26e44ac8a2116c62eba013c5c31de23e4470d8f051d6e2d9c4598d1b16da1a0c6f78d0716e23a8c01e842f1d562d046ec80451e221c3c01388ff1e4e2d644ac8a39178e28841e687750e161dec7cc877112a106fe5698b7082eb341c5b38da113f1045e75088410c8e1b22008c9a313c1001e0088b71000e1fea05dcdd909f501be1a3842f007a14f41c78ab71595004612b8b6700220b1c5d94011889a2d9c12b802d007a001c32581bf0a7a10bc16f81990f9e05d42a9801100e601bc0338c490af60e241c381170e06143405d81ee85bf2d9c30f8b8e84af095c00382df16e22cdc54d8705033201540d242df889a095c29e8215042e0b7c2168a4085bf001c4f28574855f098c2e54257800e2cdc261844d16ce001c02a8257016e2cdc0378b670a7a1e5c157806f1482126c52b80ab033a1aaa12bc16b16ce00f4003842f16da015416f8b0b0ff6095c1d081990a9e1a7440e893516aa249c21e42df82d611345b3803d000e192c29e842f0a6a143415781990f12153c52581cd01560b7c31a44c396e2291223dc347085e2d444a4860b164210b221ec28d06e10e864f2857485bf099403380ee855f27942ba41bf800e2a6c2268b6700aa1c5459b864b037e0a6c2298c1d0d2e2e740cc8789135202ac157806d13a50abe521849a85031fd4443882a84732cc446141e98a8205ba0e9c3cd1442) (q (ReplayFast.packedGroup 6 0x2d9c00380f3069601545988fb1157a16c40d98a990256021c26182b5034e096425341bd816224742e18ef11e5e3c140038d1b14a6363414a87f510e60ea45fd867316ce22cc68387db0e823ec46d089df08d60e7470d850c836b2db41b9825b02f60e745ad8abb1fba368470d850c823302c448e8b67000e03cc68d8a531b1a0a543fa887307522fec33988b30fb61d042e18ef11e5e0d2c02a8b311f623c145a18c251bde37e4235839d036a02d45d680b71c3607b43e5841709ce20d46d082630a1a274c7ee85c715722af42d88abb09860eb41188a65172a084c1f787f30232288c145827304f214e462f41b59a36363414a83a910e6294c3fa8bfb0ce601545b38c251bde37e423580b1069624745a180071de23cbc7d881b31fba346c5298d8d052a1fd443983a917f619cc3ed8741073a2d9c45985c31e0a368470d850c83672d9c02a8b31157a16c423188ed006e12d45aa889d168902c60588b31086502c60588831151d02c619580b081f71e3424140df93da2cc45c08a6516e2150c5fa81bc8163346c5298d8d052a1fd45b388b31a0e1c4433983a901be1f6c3a0887300aa3c1405885c301f62a341a18b6d1bde06cc3418df9027e0e740da8e1b12160e243a58a5d01e21d7402a8b67151a346c45982951a0e1c4470d890b14a61fd43398def1bf22db4341813f1de221cc1d4838902ba06541a180b9088e15747c88b311f62102c39284f917020fbc1bb8f7f012e0214247888b17c2165c11241b596ce02c407d83430366111c5a18392823b0cfc29f85010ab2222207dcb3101f6114c4c440fb96ce02c407d8197032a03140d98d1b14a6363414a87f51166341c38886731c36303c59883151e5e170c778855d075221cc7c880551f623c146128b4316da37bc48586830e960e242d5815d0eba3c447938a390ece1db408e80b50bc20bfc3e5898b0dc6083c6d081b51efe278c7cc88c71f523f7439785c70ab6211c17684e317e2075c3948b2f0381047607d8b31032e06540628b430239070640f82b3164d06d659889ed130e1a2c53241b3852222d438c83a6823b065c02a84e7082e098c5a3811d04d2025c0b883ef0f962d6c1458b4b0a1217e207dcb3101f6114c4c440fb9e5e02c42e18ef10aba346c5298d8d052a1fd45b388b31a0e1c4433983a901be1f6c3a0887300aa2cc47d88f05184a2db46f786831bf204fc1ce81b51c36242c1c489b30e962974078815d0eba3c447938a390ece03ec0d941b59a36294c6c682950fea2d9c4598d070e2219cc3ed874100aa30946f78df916da1a0c09f839d1e5e02c42e18ef10aba0ea47d88f05024a0e4c29a8fdd13e63dfc0da85351fba13840ba8f2f0b8621cc7d88f050a7a1eac23485f50dfe21a20dacea1108616ac3ae8a2f118e278c51c8f271e222d0470d8b3a83673f744f980ae81f7164c2c885790dfa27a414585350f7a126a058cb670162111c02a80b9024a078456b886918ba17d41c940b1966202c4229898881633cbc56b886918ba346c5298d8d052a1fd45b388b31a0e1c4433980df0fb61d04439805516623c146128b6d1bde1a0c6fc813f073a03ec0ca8e1b12161d2c0d98bad11ae178405882ff13163a8c33d88471b423aac04884e3147e23844728dd914ba03c40eb8b4b1d6e26e41a48f7f124a3c4c0da40fb95ae21a45b3805516620704048812b024a274c41080b711ae098c4c5879916e226845c5853d007a03ec13241c195ae21a462e85f5072506d63b08a2f020106ce5b38ad710d231740928ae304c612d408e8483012e2b7206fc32b01bd06ae70381b51c0905d6010801f03ad03a60d581b304d5006600b801903ad037e59880df13ee206a06fc0df10622a3a06fc05516ce05d45468b6d088e02e459880071b1a037c0cb8195063a0784079841d11620ef402a8b6701722cc407485d30fce081c23f848f07de139c1458263102a12a2074c05516ce2cc40ca81e10382341c39b83810ee60ea44398a8d1bde2db434187f50fee22cc68d87111bf211ac3ed8741073a386c485874b1de216ac78285c30eba0e240ae855d1f223ec47bf84b308c63f7411240df9a0e2d9c39b83810ee636341d4887300aa05d45468def16da1a0c3fa87f71166346c3888df908d63ec400380df16ce05d405c8055088e04945988ad718ba21a42fa843110e2106c36d40df888e2d9c05c8343116203cc2e18ef100aa2a346f78d070e6e0e043b987f50fee1f6c3a0839d1166346c6c687111bf221cc2ae8f91024a2db47828f7f1b421c7c181874b0b561d7406f82c31d423aac5a08f111e4e0e0c3b68e1b147e21044ac83c513c603a47cc8fdd1f521cbc2ad839517e21ca440f8f850b2a1dd4464800f15c20ed2259c0b9091e0fbc4238345102a137412c896c8383111c05c803d11d6025c0e041e181722b5c62e88690bea123c1f78847102a07840ef8860891f111c05c8097018201040f08888877b0ef425984f0858714f401e82eb067e2d541618bd5163d037e2e18f051de2341c39b8b6707021dcc3fa87f70fb61d041ce88b31a3636343888df910e61c7c181874b0b561d742ae8f911efe2dc47518b8f0a7a037c7558b411d6e0cfc6ec8fdd1d7e3c440eb84fb180e2f1c3544431867e222442f8726875f1e4c5b380b9084200f429e896f067e267c36543938f262cc402a85cb04c6) (ReplayFast.packedGroup 6 0x24b410480f105663be4788875d1e1a2fac1e283cd04720a645a581e714ee3a8c3908a9d09de1dd43b6859509d21c2c7ee8f991f52214439783a50ab63b34074890705da21ac5f88aa913a2188450a8ac2801b3dfc006825d0b863c147788d070e6e2d9c1c08d1b16261fd44fe8c0f152637646f1890b0e9616ac3ae8eb7125a08247888f2707061a4c2ae834311662db43418def1f62363443983ef07521c7458a838916b226e47ee82b3182100365b380b9088e2ca412e869316ce003400d8047075e16dc0d34035837a00d40de8b6702022cc456b89ed15be24743c58b950172111c59481e118ba163c0e9403584ba2b5c5b381010172111c5948421166200d41ad809703ce247456b80b9088e2ca44348c5d03c2184c0e1c1e3038507de7c3870b1f3621420f3cb67096a04b41b741d3808e070a0decad702022cc40e98b670cce2cc456b89ed15be040405c8447165206f43c541d384ba2d9c05c8447165200d41ad81c10ba6171c47a41c3911209a20e0c0c3075e0a8c2708bff158d06f62c783ae82033cbc5b38a931a0e1cdc1c08d1b16261fd44fe88b31f223adc5b6868316623ec47828e1b181e170c21781bd04ba24745b68b311322040448e8ad7166227b43fc8317115615140d941019efe2d9c2e18d070e6e0e0468d8b130fea27f470d8c0f1e5e2a4c4598eb70d0637bc7d88f051b1a21cc1d487111bb21c3c4858b590e9624b41c489b901e23afc3ae86c9145e3c4408089da837b3bc40de8ef10b86341c39b8b670702346c58987f513fa303c7978a9311663adc5b686831bde2cc47d88f050cce36346d0887307521c7c1058a3f1bb20a643a5892d071208244dc85ab1e220acc3ae8f27078a074a0decf7f0aba37646f1890b0e9624b410485ab1e221d747938a2f14721db44f188c71f323f747d483470a6a1cbc43a855b040a0bb43878bf116b21ca475689b9038104066c68eb716da1a0c6f78da1020206ee5268a2a836720b435d4005800a0caa075c343088e2c7a002c00517c9037e01e84d88127072c0fe8b67179a1f445ba8093078e0fe41d940318f7a1f5a002cb310322037c5b38005166203ac1a181b30caa273401881bb08fe0c2413783ef051600543da41bb966205ec5be4031883a0d0c43a803108fe19142188870836b2d9c20e8693107506ce0028b3116da198a0aacb670d2600f41f883ee806310741a18875156e120c532853f067e21c445e856d054608f40428ac70bca00c4243879481c72adc20e8343120a158c0fb8167067e209c0c985cb02aa14ec2aa80e2834f2d9c29e833f05261a4c20e8343070a260445e8c2f01a61e3406481651895061615184e109a104665b38b71084200f400a850e81d72b5c06f80051662247462e88690bea273407580051662091a075cb6d0f4205ec5ad8bd101d62dc413786930a42034e3498b67084200f429e8b8b1006034a087c4650bad03ce4e0854681bf001459880df126603cc0028b310cc503ce5b687a102f62d6c075c65506120cea06fc0051662214a002c005166210ca058cb31086501f659883da80bb1a4c47b40358d26030c29e83ef04ca1f2c1d781650cad0036061853d16220cfc042856c800b003422380b112660cac5b38055006a274c04e80b9056a24745988417168e2a345b6841d06962d0c4bd800516ce2cc40038b8108161c92002c07d08fe2ab455a83090376001429e853f113215640f381c300b900162418b670bf614942b6841b02d20224002865110c901f62238b31060e2d6c0b8807d0b6e1c0202ec81705a900d61318984801b0cac0068b31135d003668d8a531b1a0a543fa8873016224742e18ef11e5e2cc47d88f0516ce341c1d488b317f619cc0068fdd006a3dfc2ae8e1b062a303c6d0820b0e9616ac3ae8a2f118e278c51c8f271e222de40ae40359a36294c6c682950fea21cc1d48bfb0ce62d9c4598d070b863bc47d88f0516962e047518da11526277c6ec846b044616044218eab1e2216ac11b87611e4e1a9a006c05d1a36294c6c682950fea21cc1d48bfb0ce62d9c4598d070fb61d04058891d0b863bc47978f9116623ec478285c7157a16342c98535157629945ca88050a7e1a0c6d089df08d60e7401a8d1b14a6363414a87f510e60ea45fd86730fb61d046838b6701622aec6d089df08d60e7402e8593100a1a0c598891d001a14d42bc858d1166170c7788f2f1f220d2c7d88f0517022dc475182cb085e16040a988d11d6e376436b8f110b563b3411187930ec23c9c75580df147208dc1f78e1b079a0acc2eb8a211bde1c2c0758412806b3dfc2fd855d0dfa106c70d8b3b0e9616ac3ae810f13d20aa41a2819f078237bc0eb8dd907122cbc0ae803501e628aa087cabd172a163455c85c716ce24741a5805503660ad409280f710ea0764131825b04c2096421f81850de2206444740f391ce3ada02ecd1b14a6363414a87f510e60ea45fd867316ce22cc3ed8741016224742e18ef11e5e3ec47828007036a001c7bf8d1b14a6363414a87f510e60ea45fd867316ce22cc68387db0e8202c448e85c31de23cbc1a5805516623ec478286830232113c75b81bd1fba2af455d80f314ca2e5446881e51056043c3488da109863b34496839d1c362f8c0bd805d0eae2a244408def017622dc3ae8f11071221044de40f3823210fc22880b1123a))) (q (q (ReplayFast.packedGroup 6 0x82475689b90eba3c4477c8f0d09d21dd446484170da9069e598822482e702bc79780031de2346c5298d8d052a1fd443983a917f619cc6838b670b8600345988f05034e02d405b8da11c360c543e589df181e0b040f185c31e0a000c7788d1b14a6363414a87f510e60ea45fd867316ce069c70d8c0f001a341c6d089df05823adc49682091e223c9c59883150e9616ac3ae80b5016e1f2c05784171e5e17441a588b511663ec4217803d0f7a37643eb895d07de3ab44dc820f05662af40b941e396e22e040e18fdd157a16fc10789e8838f05ac08581c6834f02bc797800d0696000c7788d1b14a6363414a87f510e60ea45fd86731a0e2d9c3ed87410b8600145988f050446003412d8b67096a02bc79785d1069622d40018ef11a36294c6c682950fea21cc1d48bfb0ce6170c0028b311e0a10bc01e8a930a7a05ac0918dd90906059c0c981831c36069c3ca8a5108d60b0423f846304a629947ee81e308b9088e5b88ea117021b9405884631fba36844ef861908d6070a058c5d1116a2d9c0bd881101620894109c25b16ce12d404d826912c2048c07b82430492114421441e39436070a057c0031de2346c5298d8d052a1fd443983a917f619cc5b388b31a0e1f6c3a085c3001a17447c88eb716623ec4782821316e23a8433886e50eae16ac3ae8b811efe15740578343088e2a3405c815b16be04741f781e31bb218643408e1b0ad222246d08c1b12ba3aac23585970d3223240ae88d8815f084c5b88b3117023dfc2e18f0500063bc475b8d1b14a61f6c6c682950fea1d0443983a917f619cc75086e50ce21d5c2d5875d1a0e2d9c006809b0ba200147978a2f0446346c52982950fea2fec3398eb7015e28e46d08f2713be3c4423588968447088c3e98da11c362c944ef8c0f05820aa40e189e90b7e3f72111cb67013619140588223044b04740f18888815f11fc23180ae84472d9c20d8a310ea9084e006800516ce00f404d825b166214f410980b5016e178437084170f9622845f087950c8a011c04386f6842714f41498b67085e096c2e8817b166212d40b58483034e11fc231857d170e2e5452a81850245069e5b3825b02f6191405884ff0246078c08e41739fba1c4a091cb67096a0dc2001c91d00062dc45b3800d034e235a001cb67001a17440bd8b3118ba0a4c001886102e6048c05a89e9082e0fbc5c5420f8bae298a0dec5d102f62044322841b1852155444441a78172096c40a809b088e24242e8817b18ba06f4322881109fe267c02085550a76064c12284388247096c04d88dd100a17440bd891d18ba2044322820f037a048c020899f0452091429d8555128105ce00681730b7e247404d8b3116ce069c05a8212834f2d9c006891d18ba191410781bd034d084e05b8aaf0bc1083e59886e104a6235c5d88b710f0a182401e853d025105ce59888f50fb2139a094c129083502c612d84b50c8a026c2e887ad114209a40b98889055a1042006c25d001a2cc40ab400d801a02c2102c4630cd50496016880080530d2c288400d96da00345988662801b2db40068b67040a049477881cd1fba22cc2e1855d1b1a24c468383990fea27f470d8c0f1502285c43986831bde2cc47d88f051a360ea401489c30ba6242c1e9874b07123dfc2d5815d0eba3c447938383118e278c1e282b3180e386c5b686831bde36846ec82f4824b04941a1844316860734107420596ce00345c785c30aba36344988d0707321fd44fe8e1b181e2a044398b6d0d0637bc7d88f051e5e070410283a91de22fec485874b071216ac0ae875d1e223c9c51c83cd039a3f7446389e31efe0a620e6c44f00a60aac2ab800f068e118c2e3874f06c22d0c4f5803716aa0c1445284f904c904965988a4e8053014c22180b9024a0d0c02882ab0aae29ac5ff817102ee217456387cb13d600a43f18491102a0eb424681df0399083e56b82ab0aae2cc448e849918ba21a40de8855020227aa102c91d1662305a0fbc02d04810036598800d13ee2a6c53141e18f32098c25a41d39a0e0e643868bfb12162d9c5b686831bde346c4598389147e26e20e1c55d1efe3adc7d8874b125a08242d5841e801b003443d40af8aba2cc47d88fdd170e02ba0e0cb310cc500360068b6d01d32cc4331409f96ce02e42238421038204ac04f814a801b097407485c31e0a3adc5b686831bde341c39b87db0e862d9c1c08d1b16261fd44fe800d1d421b945b886710eae3bc42d5875d116636343888df9027e2d344408f111e4e386c4858eab1d7e301c15983c5079a3e442ae876d01d2170c782800d16e219c47788eb71d42341c39b8b670702346c58987f513fa2db43418def116636343888df9027e2d344408f111e4e242c7558ebf180e0acc1e288731f222cc47d88da1147e23243ba8dd90b2a0e940fb40e9801a2dc45b380e911ae24740dec0b9088e2ca456b886918ba07842fa8047038503a612e8b6701d2069e05c844716522b5c598891d10d231742fa810104d20cfc444853f10be299a080c0b9156e12d4129826309d503a60068b7111ad00d67568ebf0b7500360808e1b006a00345b38101017200d41a185c31de2341c39b83811a362c4c3fa89fd1c36303c2238b2908422a4c4598f911d6e2db43418def16623ec4782866715aa3634439803d0752368451f8dd9008a186475689b90e96) (ReplayFast.packedGroup 6 0x16fc2e6825b013601ac1ac869300ba030c3a386ad042e1be40e8823f011216dc3f986eb0dda05a41298833030e1e5406a8b6680d7000c5b9818d142202ec12d846302f617342c7853d0b7e0d1c0c88643042e15dc0358715172601dc3c282930f260e3c4b28495008e172c0cb8157021202ba035c00316e6063405d817b0322190c2bb821703ca37c46c689311bb20af470d8eb71a360a545d4873f10561d2c496887b0a7a000c5b984630526259405d85bf0b9a163c1a38dd91e5e026c0bd88110aba363475b8fdf1f623c145b383a9042600f420d8b09016e27a448c85d7068a1ee408583c1092a1e7403581d705d62a247518c1d1d563dfc34c864e83230634508824710f63adc70d8d8d1262000c05d8b7308c616fc29e85cd0b1e0d1c6ec82bd1a360a545d48c0f0ace0794496821f0b620a4c4b28f2f02f620442ae88731fbe3ec47828b671a0e084c45980f713d2075c2eb822f1b42257401a8c1d1efe193a0c6c003014902ee05d8831151d02ee05d887a8253232c508837a8177000c05d8d8d10e604a42e18f0516e219c475b8e1b1bde2db434189310fb61d0c75085490eae341c1cc87f513fa303c5a68a890eba187c7bf8fdf1bb2378c4858eab1d7e301c3648f111e4e0e0c6838b6716e23a84459861f1efe19c470d86831d6e3ec47828b371b42198c68d83750c722f4c0c64129825221ea0c2c595189e1dd206dc35916a216b406d80c31469036e05c853d01b62c6c25a8983187104a65b681a700062dcc0948b670a7a0a4c05c816b030a02ec50881910b62106455381e6834f2124571419195362d2a0c2c003014905ce166800c825304a44188a8e825336344988873166e02ec7978eb700063f7c7d88f051c3636840fc81630b861fd44fe8c0f0252386c6c6893116da07e43fa89fd181e170c59b81630d0637bc0018fdf1f6205cc05d815482e73dfc43d8da11c3621cc6c68b371e5e3adc7828b671a0e1c346ec861917f21d2c4968b591d5a00d475f80f10d921d747888a2f1e4e28e44f188cb1f0a28841598bd30e2a346c45981bb085504a65b88ea10c3e19c44218b4d1efe2a243ae8a2f10f624c43fa89fd181e3adc7508b4d16e219c459b8f2f1bde2db47828b671a0e1c345fd890b1d563afc60389251e223c9c51c89e311963e1451082b317a61c540944155953630720a8c53d02d613f205dc0bb027f20c454740bb81762cdc0ab40bb966e2d9c45980bb088e05445b886711d6e37bc5b686831b1a24c43ed87431a0e0e643fa89fd1d421b943ab88731b421c345fd8df9027e2d345448f050b861d740018b7306b2171c7ef8fb11c361a3468d81d3147e24944648f1117a63c9c1e283cd0e4637641b1415196da198c5b380bb00062dcc21080b90b8e079c0758463052614f42d8896481a72d9c01e842116e60d642e3858f0a7a1a4c069879507de12744468a5a8253232468d8ae8823b3adc496820881772cdc7978d8d126221cc0018b7316da1a0c6f78eb71fbe3ec478284630b8616c40f28e1b02ae198c5b38d070752346c459831507320e241408a5d1d7e1d2c368875d01763adc6f78b6d0d060e2475f8b671166341c2e1855d166e3cbc7c88fb11e0a0a4c29e803d085e25946ec8bf916b200d43648f111e4e1c4c51c82b317a60f343b687351f523e644f18f7f15ca01146d08ab081772dc43388c07124a3c447938da10e2602ec4648bd2821f014423885bf0f4e125a025c3e3009609a2006c03d0a7a0a245e0400380060754006400380062f9205fc35906ba248204cc3fd04fd00c65c88aec800b02e4020400396620644598800310661b82001c03116e2000c5b380050686107404c896710e90266598800d00622dc45c080bf16ce2734002841d0132065c0ca810f10be146428485fb04d200dc1f4801509f1043e5988b67139a003405f8099032a065c002841d0ba205ec087847f10c2135c3dd83e8821f2cc40188b7116ce2e044e6800d017e026470d8195032e1e4c2ae8f7f000a107468388731b1a19c475085c302f63e4475b8fb11e0a298c6d08151045e1c34607875d169a043c1f783e91bb2186401b81a91d5609a461584830ae2200c2b48ebf1112087c3d38c070b2e37c43648bf91e222d644d888c91de21aa205fc5d102f60614322885f08fe298a002cd8d12621f6c68383990fea1d04439803116e23a8400185c3001a00145988f051e5e1c545c98853139e3bc45c082471222386c3728c0f1b421c3437781c31fba118c55e87c7114e299204cc11d10e100c65988191166200c404c8025017d02660068b31004a026205fc41916ce00f44e680b912ad02665988b67139a02fc5df86931716200c04c40bf96622d9c4e6803d02aa02fc0948195036905565b3803d02aa1f5a04cc793177e17440bd8099030904a629e81ca81330d0c2e8879303ba19141d884670132224c3e5411392d21aaa018cb310006214c1a58715001a2c0c2e88b31116a04a45b380af007a273405a811300622d7c29041299662055a057c53d16ce00f44e681290f01000e12e80031662055a001cd1b14a6363414a87f510e6003412d85c30ba23adc5988fb11e0a2d9c68383a911662fec33980031de202bc1a581730b7a111c54680b9152e056c5af81a70b1a12fc7ee862f1b420fbc70d831513be021460782c11bb21d2c496895d0b56)) (q (ReplayFast.packedGroup 6 0x284406f8b7116da2bfc4fb8aa30369037e06d803316d9032606d834b016210bc001853303322cd45b68aff13ee01f40ab860b05262a84110838501be032409141b5800602c40cc860b16da036c10189f7121a16dc4c081b30b6e139c20b884b156e21c432e8495137e27220d4c5b11302066430584470172107460281e10979069e5b6884901b61bea060c41d01822c12030cb710a5a0a4c0f8806081b7029450880db135d0646242851282bf2cdc4d740db814a02c400180db0a3a1c9206dc0b1000606645b985e701b614cc2f6860b00de153c13e899b1422057a0a0c5b10a6a05020b4cd1b1b4222b206dc1690149025e2fa81990c1614bc05c83f7000a2ca404b83ad01b5063602a84b6830b23f447d84b1117d033e12d80ce82ff288420a416f83322adc25e416996e62dc400185b1033202c43058535068e17cc5088b9d09ce2adc438820102c322444e4415f93160a6c49c893b112200dc0fd8a3282ab11445114011964600420a6c53102dd04a64248798822f0cac1d040cf868e0664297860b0b6226044cf86b10516257c55b81fb096a033c24d410980fe10bc21687c504c903fe19a827a80df16c41a3806f085e0a4c12786df05620cf425840618f4e018206dc20d02ca1e1a06ac177099613345ff8264818316dc10140bb966a055a058cb3716ce055a057c34b018a10ec237846c80d30994240816102bd000e0018b370b4900364e089971319000e0018b73068e01a44a9800c80d32db40348849166e139a053cf050b861d7203cc01f003a005c5b380b90a0501a659b80688033006431a4077865212c2034c06902ad01ae191863480d301ac54d8d8d1262346c14a8e1b15021fd44fe8c0f16da1a0c6f7887300063f7c7d88f0516ce341c1d488b317f6242c3a580691de2170c1c485ab02ba1d747888f2700ee01e45b3800316e602c4006407996e23a843828f7f070637645fc8b5910820acc1e289e3025206147c2407780d2170c7828d8d1262346c14a87f513fa386c6078def10e60ea45fd890b16da1a0c1c48ef102ba3c447938a810e9616ac3ae8b671166341c0358a9b001a000c7ef8b731f623cbc51c8da1079a28fc03c834716ce155c2e38ae1024a05dc41b819500ed01e65b888410e0a0acc03c40778f3a07ba034cd8d1a360a5470d887307522fec485800316e601ac5b38d07116601dc2e3800316e600340358053089e02e405780b116e2266c54d846906761c9c273841707b603640608ad9096a0c642ee806907de0b5c14282970836059c3ca803f11aa18ea034c05106b2113c029833f133e0a7c07f893f05ae01a45f980a704c902c629e803d089e014c20b83db0f2a03040b281f6815f2a6c60e40779b1a24c414a87f513fa386c6078a810e96003450b8b6d0d0637bc43980031fbe3ec47828f2f1b4228fc7568a5d151205547bf807705ee3cbc54d8a1710e636347d88f051bb20bd460386c91e221d843c18a2f1472278c0948f8514422f4c1ba8ea30536239418782b7138a22e417240779d42045c4208f110ec21e0c5178a3913c637640948c4f13e901ae03588330dc101ae0018b73001a07345b3405d82fe091412482fa801b00344188a8e801b2cdc00688330dc1003659b800d00ee02ec001805d16e2187c5b38b73068e16fc22286d3042e01aa02ec00d1d423adc70d8d8d1262341c1cc87f510e601dc5b8805d1b421c345fd8673181e2d342e18f050ce208bc3ae861f1efe000c7ef8fb11e5e1c545178ef111023c447938a3913c604a47c28a210566301c75f86191d5501ae04d8447029a189a02ec00d16e201dc30f8b6700062dcc05d85bf0b9a096c04d807f00ba16b434a8447057616f40b38909077e17bc05784a080bb170c782800d16e219c475b8e1b1d42363449887db1a0e0e643fa87410a921d5c5b388b31a361c443398c0f169a2a243ae800316e602ec03f809b04b601dc30f8f7f0b7e21cc7ef8fb11e5e01745178eab1d7e301c3648f110f0628e44f181291f0a2884159806b053502be29b894080ef3adc0068b710ce2386c7508d8d12621f6c68383990fea1d042a4875716ce000c5b983470b8602ec7ef8fb11e0a111417e8b3703ca085c6078eab169a3afc5448c070eba1b24788878300ee02bc00a84f9114a1e9a057cf051e5e1c5435340778b863c145b886711d6e386c7508d8d12621f6c68383990fea1d042a4875715121d742318b370aba2d9c1a385bf1f6201dc12d809b1e5e01ac32787131efe0acc17382b9016101de23185ad0b9a1a5412d809b088e064c0de890880bb386c6d0820a801b2cdc0ab800316e601dc1ac805d153614f405d85bf16ce005459b85b105261c944ca82f70c3e23f4006807700062dcc05d8b3706b2173406a400d801a240415680af139e117a006c00d01b502be54d80550caa1edc619826f146a188c132407994423dfc3858f850251003601e801506b22a6c29e85cd0136251405c84470186184c03c87a7015e273c0068ac514c103565b3803d0a7a026c05c84470c26166c057c04102ce1ba203bcb3702ae000c05d805d00ee02ec04d825b00062dcc2df834716ce10bc2d8887516a20a4c01e8a9b0a7a118c035896512be12b430b8575144e23c203bc09b16e60d1c59b85cd053625fc1be8a7f082d01ae22988a1009a246202ec00316e6118c05d817b0a7a) (ReplayFast.packedGroup 6 0x19c40b4873f181e1d5c0ab8a59006a16ac6838eab014e3c443f48a2f1e4e0acc51c8a2113c63e143b78f9b10ae1dec3ba88c91b422572057c293085e0664305825b0f1202bc43a8c3d04d1024e0cc860b083a0d0c21b407d800614bc01385d101b602c40388b71007a01f4060842105a202fc04985da80fb01c406d80030162066430580270192174412d809b123a001449085bf00f9024e04986e0819311842e882a309c20d7a040c34302b501c600180b10332182c06d808100e1024e00185eb0be2066404940c1966a308a049c2531066024a004cb350f3e002407989f70dc21224486883516fd027e59a8347012e05bc4e640978f0a10742954081966a0e8a03ec98b0f0a2dc43c48401007a0664305898908a6258405a8a6913d101c601380b101b62cd448d891d1336314434a898a809716fc03f80ce804f036c0138970806b3a845b88eb70ce2225a019c5d30b8e2b9a013c0db16622db406d807d01b600d456a80810096000c4f68adf006601c404f8029116a02c42178a4b1fba36340b4878902ae249c20d802708f2290c4f483ba804f036c56a8e1b1b1a24c468d82950fea27f460780b10cb221cc5fd890b0e963bc42d58f050b861d74001804b0a6600cc0cc855f06260b440608f2f004d00d670d8d8d1262346c14a87f513fa303c040865910e6000c025816917f6242c3a5803300e2027c77885ab1e0a170c3ae8fdd1f2206645b686831bde3dfc04b84610aba3cbc2af8dd9145e3adc08e8bf91e222d64793803514720acc0bf409f800602c401e85330332036c48e88f5093211842e988cf05a20b3c15285f5133e1e14370841707b618245c280b50d6101c605880810006012c0cc8533007a290406480db0006012c040854f04fa14cc5208071013e27b448e899116da0ba453740c9868e14d423d80c1885e0bbc17584b1124e21fa04fc0030162036c04081990096171c2a7827d0a66235c0aa803d179a182c23a803d0a6610bc149814d16ae05045b283391031020604080db16da212437d408181823f7404f85c31e0a386c4398d8d1a360a5406d808102d22fec48589310fea19cc6078ea11de22d047888f2716da1a0c6f787db0e8615243a58eab11b603c40538f2f14720f3405888b3009600cc7c880c91a0e368451f8841056628843858f990ee2291c3bd87751bb2313a060c09f0b863c1470d88731b1a346c14a808102d22fec48589310fea19cc6078ea11de22d047888f2716da1a0c6f787db0e8615243a58eab11b603c40538f2f14720f345b880c10fd20acc510870b00663e447cc87711d6e3684338804b016222cc2ae81571f52341c51f88c90eea1dec7c3881f07be156c1ca8bf107a2376431f40c9906607b2060c033039a02c204fc08116e2036c46b408181020d0c058841d009600cc3e6809701b62b541a18447168602c405c8003083a06642a785070a2e27b44938adf01d60eb40968047006e25bc2c387fe812f000c0588343083a1f3417080b9093e06643058157150e0594064408196da036c07480030162036c019804b15ae111c05c8b290102176c23085c706b2025a040c91d01bd012e5b680db0096212437d407d90921bea025c55d00663e4403e85c31e0a386c6c689311a360a543fa89fd181e21cc50880db02d22fec4858ef116da1a0c6f780c1016237645fc8b591d5a05747888f2715021d2c2d5875d01aa3cbc51c83cd0eda0a4c00181990c1610bc01e85331166073c7ee851d0e4a0c040ab867101022b544f989ed06962b7c6d08875116a304c02582568103341c5b686831bde386c7828f7f082a28841598da1165d01f606d80330182027c2c280b1000606642998a11039e23d42e9891d08c217d44cf8499007a147403e82a50f0a105c1ed80e715062e143e880810d61027e06d8a110006073c47a85d315ae0664202809f02ad037e0cc860b08c221a425d85df04c62aac55b40c18182170c7828e1b10e6363468d82951422036c0b48bfb121624c43fa89fd181e3a847788b411e223c9c54088431d56297407880a700662dc406a8f2f14720f34001851d0ce202c445285150a0a073c7ee8f910332157427c876d02ae037c56a89ed15be00a46d088b504ae267c029844f03720dfa06fca1101b6000c060855d0b863c1470d88731b1a346c14a816917f6242c49887f513fa303c7508ef116823c447938a8110863aac52e80f1014e00cc5b880d51e5e28e41e681cf1fba3e445b686831bde3dfc20a8a2105661d645ac8dd917f1035620283fb16860fb405880030a3a22942828a110332153c30584f902ae03240bb8165167a115a064c265010a004c096856c81832dc403ec00301b6284448e8461039e23d42e9899b093200cc0cc80b1054a2024080860b0bbd00ce0198b6d1092036c37d403380fa036c5b680330192036c5b68003033201f406080b10066153c0f485c702aa249c03740c98192256a060c1a7000601f406d8b6d0066073c064895a80fb036c001807d16622db457f80df13ee2a8c0588aa11302176c5b880c1036a000c05880db01be0664305807d0bb62cc45b68aff13ee2a8c550898101822dc4273841704022adc0b08870818306642a7872d083a0b8c3de80d503dd01f606d8b6d00fa212437d407d81be000c06d81cf01620664305812316da103c060807d0969048e00180db039e)))) (q (q (ReplayFast.packedGroup 6 0x1c340c181530b5600647788da10e6e36a460487f51bb22ea46c6870d1bc6060c2358b4d11023cbc70d86630c32346c7558c1b12ba1a645e380699df20fac7898beb0eca1c4a00cc1750031019e0438be10dc1009e5c7802680c3155c0298195032e2dc401e842f058a04944f4808507e22f8407781ad09d6019c13181710d21009e7518b7100762cdc331800303923f7c34181891f623cbc60e813f12062a6c6c6832d1d6e36844598d1b1c36341c439820b1d563afc53687371b5230243fa89f917f619cc6078843169a03c40cb8ef1023a37640138ef91e262fac3b2871307d6313c6f7817b0b9201fc1f7879710c100ee0018189007501765b6825b0b9205ec0cc854f0fe21e9c047809503ea01a44cc403b80762dc40cc8533166e00f428e80610dc100ee02e819916e214cc23a87890a9e0c4c167807d16e2066400181c90a662cdc01e854f00e22f3401d817703de07f40fd86e1033a02ac1298b710a6600f423a842f03d22f840a480870d8a18d41e583330d9d00ee5b884750a660c4c16789e90f1209940388199166e055c00181c9007a153c493808104a600ec0338913101e2234203408182ae13ac131862d00ce0cb203ecb6d04b61e9c0824071966e20c4370406796e200f4217816b07ce02141b887030d9e046c1c64063909a2cb4273405d80ba2dc40cc8533166e00f416486e100c320c41298b71085e2f8404387d080bb000c37a8b7316e2271c01e89e500c2017458589271536147441182f90c5228f43b1405d96e21e24217803d033222544e38b6d00fe042410a816d16da17240bd825b04762dc40d2805d00aa24d430b88ee80c3000c0cc89c7022e282a02ec54f050e0a340d0857e80af1f7407c402396e6008c166853d052610645b9834f0b62118c5b0862116a6019c47583ef02ca03ec255404b96da37bc3418a9e80832dc453c89a5084a24ac60e82710b1500ae5b685c916e200ac29e846301321e3a018cb6d042a08ec23e40299b42313c0548e051c0e06ac5e3880d04d5009e75b8d1b180e108c09b865a80470d3c29e85b10526118c4b282f28013216447782ad12f900165b9834f09b5000e06d8003166a26ba001c0db1662036c0018029004e00141ff8b7104b61184058803d00060664004802702f617442a7863d00ae008c11f80a1010619fc3cc842f01cd001600180b100620664020800500522dc402582df01b627b456a86750696009c2e888b50a9e097c04d825b02f60edc493862d03de18d4318841b163e07f407b81d9038e146c4bf843f02161f0407280ed1319012e0148b71008202c40018789004e026c12d8199001211dc0bd85d10a9e036c23a80bb0f4e245411f80e10ba20edc31680571122071c4c440318006036c0e7802704b600a45b8819902f617442a780b1124e18b40f781fd00960d2c48e842f0cde03dc58f86d700ba10fc22881810061012e4f980048083009c04d825b016200a400181990a9e230405c819b008100a606d80030012009c05880290096000c01380db00c20d1c0314061804e174406d800500c20d2c45a825b15aa000c0cc817b0a9e27b41db89270c5a07bc0ab870103fa042c10940638ba222d404d825b033205ec2a783b7124e18b40f78631163e07f44bf810b0b06084a030c9f30009012e05880270b7a000c0cc8009004e17442a785f10bd60fec202851504b618f431786b506d5001606d8b31000900c60cc825514ea0daa002c009004e000c06d80b1000a00a401380030332036c1ff8179001202c45b8842f007a14bc230817b0ba2153c1b28355018a308c43a86a300ae1e4c08940058162000c0028b71007a036c00480270ba211842fa854f1112096c0cc847700c20a4c2178b6500c61a2424a808707ca2f845c18675079d00a64e7854f08c217440cc817b12ce025c491887504b6015a002c0031c3636344988d1b052a1fd443980db02d22fec3398c0f0fb61d041ce8009004e280c75b86710eae174423085f50162153c444809b000a3cbc0bd807d028e15747bf8f911e0a170c6ec8a59125a2a243ae8a2f11ae3bc4025811d1fba055c7888d071e4e28e420a8a2105661fa47568c1b16b1002606d8971005200c45b880b101b62cd400180270ba200240408093139e10bc038803d0a660ffc0cc89e702f6153c0e089cd0f42117c119803b0796037419b86ce81272dc401e8533166a06645c682c90b5e0c3421789cd0fa100c606d8b350012142a014c02701621324001854f04b6036c59a81990012279c56a80290136174454d83b70c62015401840818162000c040800901b62cd400181cf016628b41d540818a3a1c9203ec25b177230f4615407180060664013825b0319002606d8b31135e036c5988003004e03240bd854f016201f4057807d0006009c06480db01622dc40388093013e0022038cea116e201f42e18ef1000602c40cc860b004e03240a38d8d126221cc2ae8f7f0ba2386c7828d1b0992012c053800301b6073c7ee8b7100e2170c7788ea1016206643058d8d126221cc2ae8f7f004e174470d8f051a36132445982951d6e37643fa86710e7e2ea46f18757181e16ac01a875d1e223c9c1c180811e5e05a451c8a5913c63aac3b787e9056628847c28f9b1f522a2c0ab8fa71a0e1df43bd8775119236844ae40a781020a5475b8fdd1e5e37643fa8ba91bc6) (q (ReplayFast.packedGroup 6 0xc0c48b3700162dc40088053089202e42ab8051083a065427381b3183a105c42580d9136e2a54469802781022dfc4cb88af0d1e0a5c01f80d707d1002e03c80b900a200f40058195082e1cca011c05d001a001c03c802300ba2cdc001818900be0182011c00b16e2024a005c557058e01dc03540078016096c013800300ba0624006800b166e0104014847f004605ec2e489c7083a00d4003800d001600a423f805d13da2cdc001802700822dc40118189006a27c40bd85c9069e00c4137818f1256292443386790112116413b85bf0b62189446f8005150a099440183ef0efe102c017403188fe27c44f7817b0b9210743068b4b04ce09b44e68031007e175c1f440078012001c32a8b5b0bd2103c306890114920ab404485e50286052a01acb370d0900a602e802716e229e459b8a64804f21ec011800b02f6000c02e81890b92003420e80b904b601fc0618797004e00a442f8c1c80531a443518047022a03441b84027966e1a12011c87b1a36294c439805d166e36846d48c090fea000c0c4800b04b600344598e1b02f6172475b834f1de23ec468389f9062a2fec3398c0f00462dc4750803514f219c442185ab004e01740018189001a002c0118b7100f2096c05c817b0b920d3c0e4802908fe16b40028445102217bc1fd821f045a064c27a8a31087209a4097813100f900a653c8b3714c9009e6f886ef1d561fa477c8f130eca299423f89ed1fbe376409f8d8d005216b4002844510221ddc2f783fb01323814126821b0871008e001805d031200340058b3700f202e4061808f120601fc3cb825b02f617240138b488017002c5b6859a801721ec68d8a5310e601746d08da918121fd44fe800b1bde2db434187431a0e27e45fd804b073a000c0e48ef103123ec40068e1b027e242c6c6811d0e96074c2d58ef91e261d9404b8da1166e284c50780231de204747898d8d1a0e22cc68d8fdf1d6e21cc33880950eee020c1a7841d0c42022435c825301a5020e7508dd90131008e5b880830045025e0498b710b5a025a04cc6770b8613a204bc06f0bde008a049cb3714f22992047c00d08fe000c0c4834f083a16fc5098a0f0b62188429e8b51071e0a4c044896518722ddc30486b8810717bc2f48b71069e10745098a0f0c421cec037407d87b21302013c17b0b9206540138a6480df2dc41a787250a7a2d441ea82cd11d60fbc4d3405d801a017400185f3031101a64ea88ee800f0cac003405d80ba16f4006405d80062db459b805d00d22dcc58088f880d30174001800d16da0f245bd8b7114f22dc420e8ae51226266c0df88131802011422c405d966e139c0068b6d00062d3c424834f166e1b8441881a880332db458587e50ad500360068b370032000c034805d00322cdc28540698312250c12d89c715662d2c03f885f02f61a445ad804d0f2e00242c582e511521d2202ec199001a096c59b80190022000c0bd89430346153c1b581a503fe01544e388250312172423a819f122a1a8c5a48009055a262413a808f08b20614474834b0ea22a7424286d900ba1f54273405d80ba08d407a85b1174500b61318560801b2cdc00c850b0032000c59b88631a0e1cdc4398da11b5230243fa89fd16da25dc7ef88251de222cc341800b1bde1d0c0088f2f00de3ec45a5813f152a2a746c6800d0e1a346c5fd871f009637e4181839d0e9616ac03e8003166e2db4034855700a62d3c016882700ee003c22782cb0b8e0aac1dc806d024901f67508b411c3621cc68387371b5230246c6870d17f637e4459871f06063a847558ef1147e210477c8f1317d61d9438983eb1bb20dd2016c03d00060064162802d10c6065417f8733082d01be493800316da2d3c0cc80690aae01bc28e850500fa05140fd803704c625a4275407d80a6153422785c705560ee42ea8091026901be0018977014901a600c8b370a1622cc00c8003166e218c4398da112ee3f7c412867100223cbc0348f91010622cc00c8003166e218c683873710e636846d48c090fea27f45b689771fbe209477886711d6e1a0c6f78f2f0332153c4938e1b02c6303c3ab85ab0a0a024c6c6870d17f6242c08e83890fd23be47898beb0eca28e43b386631a3601f404b800316da2d3c0418019104a06642f38093124e17b403740979d4223241f58a210e163e643b88877012e18b40fd803704c625a427540979b1a3bc433880ad0ef6376433b40699f622d2c54a8a9d027e36340068e1b1a0e1cdc6d48c090fea27f43868bfb00963bc46f78df916da1a0c68d871f0606047475b800b0e860e743ab85ab03a60254034400d938e2db400686a5109217fc37386bd0ac902566838eb716b9024e59b89ae8107000c4bb80a481032db457a8a9080fb22cc68d8dd909f500ee0298b6d04b600ec038cb6d02f6109a01dc2a116da00ec0bd85c90aae065410a81f480771e5c49b8264803300645b68003007606242e4817b166e2d2c42f825b0d222a6c0268031000600645b6817b153606242e4885f00fe1e5c430826480cf01fc4b14027885e01fc13280fd0eb5006659b81570006006459b832c80332dc4013803d166e000c0c48019058a00b41ed84170f4a27a4399401980062dc401d8b3700ce21cc6d08d070e6e36a46048dd91bc61fd45d488b31de2009c0e48fdf1f623a8c5368eb7183a2a6c481813f1b1a) (ReplayFast.packedGroup 6 0x271c00385e1127a01441c5852f0a9e000c30783710b6e133c51d808e80a3000c4e38929166a001c419861b1666264c5b887250de60fdc201805f006a120a009c0031252271c59a85e1127a001c0288bbd0026001c59a8003138e24a449e85e10122120c028885f0a96155403c800300a2217c307853f1451004e5b88013158101e62db85b50b66081c4a085d315f22bbc0a585e50112264c15689a311e214a42428bc880a32cd449489c70122024c4948b35158206540cb80790906014403c84830c1e12a40d681b11861024e24180510041024603c898880430334010863480a3133c1038b6d0ba619a201dc027166a055c00180271582027a013c15f004e2e3c001803b14022cdc5b9800f004e155c0288b72801f12c4198832f025a07ec02985570b6218441a3800f089e0aac04889e90e920a2c3c289bb09360e7c0ef8abe812304b45758121049e094413086c51105014610285c70e9e113c15583b90122120a01dcb37004e155c0038b73083a0d3c2d68051017211240408943007600d4049812d12e607ca049c0530aae1b4c2d8804109fa09a42e985b90a6e064c4a087f30fd628c2013c00702be009c5b98003138e21ec00a807f0f0a1f0a03fc1990a5e000c43d89c700fe00dc0fd804712d20abc275407f800e057c00a81990a5e2cdc03b854f0b62026427e860f0696021c58c80b5016e158c145826507b60f741eb81770622169c08585c10bda154200ac38b0a5e066436985b10be6005444f4027800e2dcc05580a11e5e3bc40af8d8d1262346c14a87f510e62cdc0b48bfb0ce6024c70d8c0f073a02542d58fb1000e15747c88f7f03ca0474013842f1d423aac0524027966e000c05080071de2057c70d8d8d02d221cc68d829517f624c43fa8673181e024c1ce80950b563dfc7c8855d1f623cbc43180a701520d2c4e38027163a12c447e894b11e1009e5b9807f000e16fc59b85b1004e02dc17f80230516025a055cb71052614f42fc80070da6106c21785b100060d1c45e838f008e0e7c1cb811f04c62b8a054cb7300fe16fc12d8b3710c6271c49e85e1096a009e36985b1004e0dc2053cb6d1bde242c3418389023a02963f48ef90e61028643d8b73013f01e400386d30172107459b85b1013e094c5a382690c1e120c0c981670a7e128c2ac807901722d1c1a7841d01960fbc0d88085111a24ba04fcb370dc1026e24180870efe158a011cb730b6211140118b1881332cdc4c4409788c6120c25c830b0a7e156204aceb70eae293442140938fb61d02018c03116cd023e61f844c811711d434f400d801a2dba041c64116e502062f7844a80fb14bc393406380c62dba03bc5e7029901d620e8343087901c620e8195139a0fa2035c00315f22bbc4ea879f0dc21dac41a84090a522c5a033c3410c39017e29e80c305262e7c02cc47f0f961cac1a88c2e802701e424182930a7a030c252834d00b2030c03c84830a7a0a4c252834d083a02e40a885fb0b6a16cc1b8805f010a004c0818061825e04c441f405d96e6000c48b805c80bf23ac14e405d96e62cc400188f918ba174c020405988fe1f2c3958c2e8097275454d88950e36195431988f2802317bc5f4846316e214f401e85ad084202e42d882930f2200445ab86cf07e6021440383910116053c09c404588c62dc429e84210b620a4c0088473146e05640094029800e00a2020c55709bd00465b882930b621c9429e8010807f04ec4ec4035817204ac0438a3100f6237a019c9cd000627540bd85c9000e118c2d884a90616134c145885f0ed60ab455d826f0d420c7c1f78b0701c500c60a18636805f107443a402980fe16fc36984630b62009c1b88435163a12c45a3872700b204f412784a6804f059c22d84e309460992011c28b0f4d0056297841d00f2106c4da80130f0d004623988ea801b20c4370400b817a01441a7841d0b7e16c451a880310ba0a0c14580c716320e1c3c981c4800f017400389e50ae9001e0058007105e000a005c00700162dc40018b370315002e0058943001a02e45b68011166e04a442480030d4a002c4e5800d00ba061c53d81328023001c0018b37001a002c16381890172112403b8323002217a42f780530aae0aac0198b29064209a4192832702e2122c27684d08023000c0c4800d00a208ac0ca835309cd002e001800700162dc41b6400b966e000c0c4800d0022002c01180290bde17a42e4817b0172096c210803d002a030c03887971206067c1858b4908160de41f7818701ea009a014c003000e0db2011c011000606242d0800c802b01d43fe86028017002c008800d0006062459b80230bde17a448180c300fe1e5c03c825b017205ec2e48b49061606541bc801500ce061c013c1ad1815002e02e8b37007a001c572800d0842030c00181890022011405c860104b601fc3cb8a7902f6299c5ad89c70015008e006800303121684008c00d0022008c0018007166e062a011c40b0e490046001800716da0f84052400b88b20022003cb3702ae002c23f8b37000e000c0c4802300222cdc346402396da2a9418d88a30f41002e02e8b3700060034003818900162dc404940118046003400380030312250c61d8051007600a4006805d0006062459b800b16e200440298051083a1af460e841707b62a544698a9d10f21e6c3b4809d02fa009a014c00d00ba))) (q (q (ReplayFast.packedGroup 6 0x2722009c00702be000c00086150b622cdc1a38009179614fc00a8011000600145c78b3700260004436892b032e012a00ac33f173a21c2009c00300021854002810f001d004600784c90009003e5b6800f166e198a007c01502be00140038b8f0a5e013c000800f166a2db400189290876256c16d880b00ee006400889b30b120b6400b801d016a27a400981650b321f2200ac001000a2e3c5b6800f166a000c49488bb159a2b444fb804309ce1af4425856f08822c32007c15f000a001c5b9800f0a5e013c00a80198b62007c00489b507cd00560af8b73000a003c16d8b8f00062cdc2c480770b621d243c28011002e007405a83470027021c297819900a62c642b1828b00f60f741eb84c502ca083453a845504c2274a008c1990c1621c43c9802d0f31003e0088005001e2dcc2d8801302be2cdc0088001067e14fc5e540138026006c148895e80272dcc1a3815f00062cdc3a4805300261e1443a401390e21e4c3cc82630b9500460038005171e000c0078b6d00022cdc5b985b1032e06541f38009179629cc53e853f00a62c2c273874907b6212c4cb883d0aae17ec16a841b013a2afa007cb730022001c0af8b730b620d3c0048005166e00040ca8bcb0a7e003c1ed4011800e0d3c0028449006a057c2d8800901722cdc029801102be2cdc000833f0a7e2f2a008c41b10e225e4090400f96e60d3c05c84490b62014c43c8121025e04c420d81670942149403684f709e622142ce4009852200fa002c001000622544e38a9b11e22cdc00786c1000a24a457e8a1d13ee2cac2f185d90c2a2b24108801115a22b340048af70f3e08745bf40058002000c007824b0b46015454d8b3716e616c4008801316e6003c00885bf0b9216c400080030b460154002859f0816085c3db84f904c9004e42983470cc22e844fd87a10a3d004659b8b6d048d003e0008003112a271c54d88f10b46015459b8007002224a450e85e10c2a26242fd86d308360ad412d800e802300445b98003002a2cdc03f87850e9100460008003112a271c54d88f10b462cdc0af800700262dcc0088b37083a001405c85ad0bde21ec01440138026277200ac15f000e0cac00a40118002000c44a89c7153623c42d18b3702be001c00c8b7300aa003c05c8b73069e107400385b10002131c041801107f621ec47e8035024212c402883c280330cac009cbcb0fbe124c1138211114e0b7431582be801f057c2d680010006098c130801900dd0006001800f0002118c5b98461166e11fc1b480210f3e004a010cb710e4a0a4c169805880272dcc49486bf15f22c3c02b400180021abc59b800f16da091a000c00f00422cd4000854f033214bc009803703f6091c4b48b6d0cca0d9a009c0030002153c007802112522cd4429801302f601d2009c00f00422cd4001892910a6009c01540098b620d3c0e7808b113d00060108b35004a004c01b8003001e008459a8929001200ac0bd85d910a6272c49e879f0066065c0ca86e100e20004031825b069a20d4145820715de1f84017840d0e4a1e8c4cb82ad0a4e2a54480402f939a00dc02d8031005d00060108b35001e1e7c00981fb006e000c4948009005605ec2ec8853139624f40cb819500e2018c4e6825b069a0004145838701121ce4017840d0e4a1e8c4cb876b055a015c0f58a0500aa099c45480688067057c0108b3500262adc4e640318d422c1a017caeb168a297c3b58b6480270084009402b96da2c0442486a5123e1b9c3d48a248013000c0108929166a003c2ec8853139624f40af80070b620d3c01581fb048e2db40bd85bf0f3e00bc20688030e4a1e8c14589a3132e0ab425483871376139425780890e72018c12d81eb00aa002410c819100d614a432e896b0c0900be5b685c9006e16b42d8802f032e01c44e6828b006212a2017cab7139900ae010800f166a000c4948853004e00bc0078b35000624a442980070b9205ec1a789cb127a057c12d802b013600ca017c00f00422cd43314027869e001c2d880210006003c5b68b0110921a94373802f0fe6064c0664021804220cc59b86e080432dcc010800f166e000c4e584b100ce091c2738b6d0e2e0022011c0870146052a010c00f0a462cdc0038b730b62008442f8027016e0d1c273807d109213f40118b6c804f001c2d8802110be003c2918b370c1e01f2010c00f0a462cdc0038021021a0444348817b0f5e139a010c051003a0082007c00f08fe118c5b98b95001e118c5b98b31000624a44e3847f127a238c5b6817b04b61afc2e98bef09a21a4402687cb010a0d5c039839b0ac5003e0138b3502ae057c01d80410aae009c0018929166a01e42f0805f0082057c01d8079004e2cd405c800f0005017e04780b50076155c0138003166a0fbc37082a70812017a047cab704a61aac0a24079807601042588027168a094c227812d166a07ca020c87b004e000c59a804101720da2020c027000624a459a80411365017e001803b00a6155c0138929166a1adc3d484c912aa0b52020c03b004e000c4948b35000e007402085d3040e014402f401d803a181a02fc0530aae209c06640518c1e2edc0d681b109aa19b4241808509460fba01dc027007601440cc852f00be00dc0fd896903d9014600189c7004e24a449e8b350bc20144096897303d9014601380510025017e59a80031252) (ReplayFast.packedGroup 4 0x2659b80010006001c4d889130e9a271c1fa847f11f2174c4908b6d02f6120c26b85e510be0ab447480551519001e0018001000e2dc459b818a800f000c00083f5000e000c00089130a7a3174004804709062d5a004c00b000e000c000882f0022001c0018001105e271c4898b370bc214f462e80150aaa003c2d88008802b0204007848316ad004600882610089004600381730842030c2d68003138e00044898b370bc220bc01e8c5d002604b400485a900c2020400385ad0006271c0008913166e17844178c5d001216a400840138242049c0a583f700ca0fbc0834011800e120c210803d0a7a0004348817104d2004c12986090d3600444a04013807a14f424182690cae0a3c5cf8089109e06dc462401194ea03fa007c4210b5a12c401c833d06720bc41278c5e801720c454740098a7a17da002c0b90091000600080030c2a118c000815f000600140058199166e185416d834700121d2400b878509790026005815f03320014003860b001e16c41a38009159e09a2005c0030022272c0028b8f00022cdc30a85b1068e004c00c80150026000c0af8005000218541a3800f083a002c011887a80330f044e44015801e000c0008615002600444e58b37000a2e3c1a385b1002a065c2df85b1083a2c6414587a7100602341f740158782)) (q (ReplayFast.packedGroup 2 0x1e540b288030231002659b800c800f001459b8b6d048d00160028b370006000448989c7105e0242002cb370006000448980070e9a24845b6800900ba001419640098002000c003874d16da2cdc489817b04b6271c417818b07ea17844c98b71134205cc061803d001207ec023812d007225cc00981af12e9) (ReplayFast.packedGroup 1 0x5b5800300022da2001cb6716d621ea000cb6f0002001438a80010006001459b8913141a00240038001000600140ed8b7102e600f429e8b37139a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800080084000004440004000000000000a000a000000410200080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800080084000004440004000000000000a000a000000410200080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800080084000004440004000000000000a000a000000410200080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 45, 52, 58, 85, 87, 101, 103, 154, 170, 174, 178, 202, 207, 219, 235] 0x800080084000004440004000000000000a000a000000410200080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j3.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j15.mp hpred)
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
