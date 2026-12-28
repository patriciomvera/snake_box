import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe619c32863) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x110a1f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ea394718c5)) (.fork (leaf 0x1021fc3b83f) (leaf 0x12363f272))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xb8d6a236)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1be3746d89b)) (.fork (leaf 0xfa1b42682d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x20230440841)) (.fork (leaf 0x1822c4578ad) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1da3345686d)) (.fork (leaf 0x16e2644b893) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xd7da8248)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1be3646b897)) (.fork (leaf 0x1ce1bc33827) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x15222414809)) (.fork (leaf 0x15a2ac5288d) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ee39c71867)) (.fork (leaf 0x15a2744680d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x120810)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfa1d439835) (leaf 0x11562326a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ea3cc5a8b3)) (leaf 0x17a2e45a8b3))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17a2844e81d) (leaf 0x148689510))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xe35bf24e)) (leaf 0x1a23346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 11 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 14 5 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1ca1d432863) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x6604c)) (.fork (leaf 0x1d22a452889) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ea394628a5)) (.fork (leaf 0x19623445883) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11e80c)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1f636c6585b)) (.fork (leaf 0x1e61d439853) (leaf 0x110619268))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1da3345688d)) (.fork (leaf 0x16e2d4598a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1e638c59873)) (.fork (leaf 0x1b22844c889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x12681c)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b235c6a899)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x1318b2))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xea1941a825)) (.fork (leaf 0x1de2c45788f) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1d239c728c9)) (.fork (leaf 0x16626c49883) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xe214426849) (leaf 0xd0d9a244)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x2023846f8d9)) (.fork (leaf 0xfe1dc39837) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xb0d5a2b2)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1c22844e821) (leaf 0x1468dc))) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0xe95cb252)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 0 2 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(inc h 16 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe61ac33863) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x13224444809) (leaf 0x126e46274))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xbdd742e6)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1be36c6585b)) (.fork (leaf 0x1de1bc3584f) (leaf 0x10d613424))) (.fork (.fork (leaf 0x10ca17) (leaf 0xde1ac33863)) (.fork (leaf 0x1e22c457891) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f63d479873)) (.fork (leaf 0x13225c4a889) (leaf 0x142854))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xdbdb024a)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1d21e434867) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16224446889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xc214427849) (leaf 0x121892)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1fa3746a89d)) (.fork (leaf 0xfa1d432855) (leaf 0x11862926c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ba36c668cb)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f23dc798d7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xe65c5388)) (leaf 0x1ba3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 12 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 15 4 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15e2b45582b) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19a2444688b) (leaf 0x13d84a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x11f80e)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1358ba))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1da394568a5)) (.fork (leaf 0x1762dc598a3) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x145683504))) (.fork (.fork (leaf 0x109159) (leaf 0xe05b9370)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1f23646b859)) (.fork (leaf 0xfa1b435865) (leaf 0x1328b4))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1622bc1882f)) (.fork (leaf 0x1de2bc4782f) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1aa25449815) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xe615429813) (leaf 0xd45a1246)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ce39471863)) (.fork (leaf 0x1021e43b839) (leaf 0x11f637270))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb4d62234)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xed5d3254)) (leaf 0x1c234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(prev h 13 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 10 3 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 1 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 17 4 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b635469893)) (.fork (leaf 0xd619431843) (leaf 0x12c828))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ca38c52865)) (.fork (leaf 0x18622c41803) (leaf 0x125643274))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xbbd702de)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ba36c6585b)) (.fork (leaf 0xde1ac3384f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xde1ac2784b)) (.fork (leaf 0x1822c4578a9) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13e675282))) (.fork (.fork (leaf 0xba15422815) (leaf 0xd9dac248)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1be35c63897)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x130830))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x7a0d40e815)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1de39c63867)) (.fork (leaf 0x14224447889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xcad8e240)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1ea1d439835) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1ba354668c5)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14968b514))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x128820)) (leaf 0x19a32c6284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(inc h 11 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 7 5 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ea3646a895)) (.fork (leaf 0x1ca1b432825) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x2102202402803004)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19626c45883) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xc357f2fc)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1e61cc31833) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1762d459893) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1762744d88b) (leaf 0x144681286))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xdf5b736c)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1c23646b859)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x106605262))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0xda1ac1682b)) (.fork (leaf 0x1de2bc5588f) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1aa2644a893) (leaf 0x140850))) (.fork (.fork (leaf 0xb615429843) (leaf 0xd259d338)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x1388c0))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xb2d5e2ba)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x2023e47a8e9)) (.fork (leaf 0x16629c51883) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xeb5cf252)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 9 6 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 0 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 16 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1e635c69893)) (.fork (leaf 0xe619c31823) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x87)) (.fork (leaf 0x1722a453889) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1d239462865)) (.fork (leaf 0x19226444809) (leaf 0x128649276))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xbfd782ee)) (leaf 0x1f62f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b634c6585b)) (.fork (leaf 0x1021c436851) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x2023f44087d)) (.fork (leaf 0x1822c456891) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1422644a889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xdcdb224a)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xde1ac3182b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1622bc5388f) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1a22c448889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xced96242)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf21dc39867) (leaf 0x13783e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f63cc6d8d3)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1822844e891) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xe7dc8250)) (leaf 0x1ba3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 12 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 15 7 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1ce1dc33863) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x14620c11803)) (.fork (leaf 0x1762bc5588b) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1de3a473867)) (.fork (leaf 0x15a2744888d) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xc758723e)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1c23746d89d)) (.fork (leaf 0xf21d439865) (leaf 0x11462126a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ee39c5b8a7)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13a26c4a88d) (leaf 0x146685508))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12789e)) (leaf 0x3943a8670cc1963084504a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f23646a899)) (.fork (leaf 0xfa1b43582d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1da394668ad)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xb215429845) (leaf 0xd5da4346)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e639c718a3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12163b272))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xb6d66234)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xeedd63aa)) (leaf 0x3a03c0700d119c32048050))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 6 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(prev h 10 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 17 7 (by decide))⟩,(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b6354698c3)) (.fork (leaf 0xce19431823) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1ea39471865)) (.fork (leaf 0x12622c41803) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xb9d6c236)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1f63746d8cb)) (.fork (leaf 0xe21bc3584f) (leaf 0x133836))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xde19c27847)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xd8daa248)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ae34c63897)) (.fork (leaf 0x1ce1dc33827) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xba1340e80d)) (.fork (leaf 0x1da2b45588d) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ce38c53867)) (.fork (leaf 0x15e2444788b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xc9d8c240)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ba36c6689d)) (.fork (leaf 0xea1cc32835) (leaf 0x13683c))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ee3cc5b8b3)) (leaf 0x17a2d459835))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x17a2744a81d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xe3dc037e)) (leaf 0x1da334658c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 14 6 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1ca1d436865) (leaf 0x12e82c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x6a054)) (.fork (leaf 0x1d22c454889) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea39452865)) (.fork (leaf 0x19623c45883) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xc2d7e23c)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1e61dc39853) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1ba3544e895)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1762744d893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xdedb624c)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1c23646b8c9)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x105e04262))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xee19c1b827)) (.fork (leaf 0x15e2ac5388f) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1d239c72869)) (.fork (leaf 0x13a2644a893) (leaf 0x13866927e))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0xd1d9c244)) (leaf 0x37c3f8600bf1742d84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x10611b) (leaf 0x2023846c8a1)) (.fork (leaf 0x1ee1dc39837) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xb1d5c2b6)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1171a1) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xea5cd252)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 13 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(inc h 9 5 (by decide))⟩,(low h 95 [96, 93, 91, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 2 (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 0 4 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(bitC h 15 1 5 (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 16 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b635c69853)) (.fork (leaf 0xd619c31823) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x85)) (.fork (leaf 0x1ce2bc53827) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1ea3a472865)) (.fork (leaf 0x19224444809) (leaf 0x13b846))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x11d88a)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f637c6d85b)) (.fork (leaf 0x108a0f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x2023c440871)) (.fork (leaf 0x1822c4568a9) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f63dc79873)) (.fork (leaf 0x1722644b889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xdc5b124a)) (leaf 0x1ca33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xda1ac3182b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16228448889) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xcdd94242)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1fa3746689d)) (.fork (leaf 0xfa1d42a835) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ba36c6a8d3)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1c22844e899) (leaf 0x14c691520))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xe6dc638a)) (leaf 0x1a23344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 12 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 15 5 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ce1dc34867) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x11620c05803)) (.fork (leaf 0x1762b45588b) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19a2744688b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xc658523e)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x17e2dc578a7)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xe0dba372)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c23646a899)) (.fork (leaf 0xda1ac3282d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x7a0ec1a833)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1aa2744c895) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xd55a3246)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e6394718a3)) (.fork (leaf 0x1021e434839) (leaf 0x139842))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xb5d64234)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1fe3ec798db)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xee5d5254)) (leaf 0x1e234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(inc h 6 3 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 13 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 10 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 1 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 17 6 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e635469893)) (.fork (leaf 0xe619431843) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023fc7d8df)) (.fork (leaf 0x16e2bc538a3) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1da3a4728c5)) (.fork (leaf 0x18624c41803) (leaf 0x125e44274))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xbcd722e2)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1f637c6d8cb)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x20238440861)) (.fork (leaf 0x1622bc54831) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x10d197) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x12589a)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1d21a433865) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x13a2540e815)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ce31c53867)) (.fork (leaf 0x1a224447889) (leaf 0x13466127c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xcbd9031e)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ba3546689d)) (.fork (leaf 0xf21d432835) (leaf 0x11762744c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3946a8c5)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ea3545a875)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xe5dc4250)) (leaf 0x19a32c4684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 7 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 15 3 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ea3544a855)) (.fork (leaf 0x1ca1d432825) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x2402803004003004)) (.fork (leaf 0x1762bc568ab) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12d653278))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xc4581300)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1e62d4598a3) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xdfdb836e)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b235c64859)) (.fork (leaf 0xe21b43584d) (leaf 0x107607262))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xde1ac1782b)) (.fork (leaf 0x17e2bc5388f) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1d239454869)) (.fork (leaf 0x1aa2744a893) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xb615429813) (leaf 0x123816)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ce394718c3)) (.fork (leaf 0x10c177) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x11a804)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1c62cc51883) (leaf 0x1478de))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x12a8a4)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(prev h 5 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 13 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e636c698c3)) (.fork (leaf 0xe61ac31823) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x4f01e)) (.fork (leaf 0x1622a452889) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ea3b472865)) (.fork (leaf 0x11e23445883) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xc0d7a2f2)) (leaf 0x1f62f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1b634c4d85b)) (.fork (leaf 0xee1d439863) (leaf 0x1348b8))) (.fork (.fork (leaf 0xa611421803) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1622b448831) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1f63cc69873)) (.fork (leaf 0x1b22644a889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xdd5b324a)) (leaf 0x1ce35c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x7a0d416825)) (.fork (leaf 0x1de2fc588af) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e23a4738e5)) (.fork (leaf 0x12e25449883) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x122814)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1be36c6b85f)) (.fork (leaf 0xf21dc33837) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3cc728e3)) (leaf 0x1722dc59837))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x14227448821) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x129822)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 12 7 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1ce19c31827) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x12222408809)) (.fork (leaf 0x15e2ac4582b) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1d239c53867)) (.fork (leaf 0x19a2b44888d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xc7d8830e)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf21d439835) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x17a2ec568ab)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17a2744d81d) (leaf 0x1448d8))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xe2dbe24e)) (leaf 0x1a2334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1da1b43584d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1722dc1c837)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1da3945686d)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x13be704de))) (.fork (.fork (leaf 0xb215429815) (leaf 0x124818)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1021f42e83d) (leaf 0x12263d272))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xb7d68236)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x10ea1b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x12b8a6)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [87, 69, 21] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 14 4 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ae35469893)) (.fork (leaf 0xce19431843) (leaf 0xf15db256))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1161fb)) (.fork (leaf 0x1ca2b452825) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ea394718a5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13a844))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xb956b236)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1be3746d85b)) (.fork (leaf 0xe21bc35867) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xba15426845)) (.fork (leaf 0x1622bc56891) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ae2644b893) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xd85a9248)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b235c63897)) (.fork (leaf 0x1ce1dc33847) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x19222424809)) (.fork (leaf 0x1da2f4568ab) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ce38c63867)) (.fork (leaf 0x19a2b44680d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x120890)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xea1cc32855) (leaf 0x115623444))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x17e2ec5b8b3)) (leaf 0x1722d459835))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1f23d4728d5)) (.fork (leaf 0x13a2544681d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xe3dc024e)) (leaf 0x1ba334658c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 14 6 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ba3646a895)) (.fork (leaf 0x1ca19431825) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x6704e)) (.fork (leaf 0x1722c454889) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ea39462865)) (.fork (leaf 0x13623c45883) (leaf 0x13c848))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x11e88c)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1e61dc39863) (leaf 0x110619430))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x17a2d44e895)) (.fork (leaf 0x16e2d459893) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b22e44c889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x12689c)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1b235c6a859)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x105603262))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1de2c45782f) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d239c728a9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xc214426811) (leaf 0xd159b244)) (leaf 0x17e2dc5783f)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x2023846e8d9)) (.fork (leaf 0xee1cc33837) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xd613425843) (leaf 0xb155b2b4)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ee39c6b877)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x10815d) (leaf 0xe9dcc252)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 9 4 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 0 3 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 16 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b635c69893)) (.fork (leaf 0xd619c31843) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x15224444809) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x11d80a)) (leaf 0x17e2f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1f637c6d89b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xee1cc33863)) (.fork (leaf 0x1622bc48831) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1422644b889) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xdbdb035e)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xde1b43582b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x4207c0e81b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1a224446889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe214427849) (leaf 0xcd593242)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ba3544e85d)) (.fork (leaf 0xfa1d432835) (leaf 0x118629450))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1b235c6a8d3)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1822844e899) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xe6dc6250)) (leaf 0x1da3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 12 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 8 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 15 5 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xd219c31847) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762b4558a3) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15a2744688b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x11f88e)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1762dc59893) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xe0dba24c)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1b235c4c859)) (.fork (leaf 0xda1ac3284d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x720dc1a833)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x16a2744c895) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xd4da2246)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021e43a839) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xb5563234)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x10aa13) (leaf 0xeddd4254)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 13 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 10 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 1 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 17 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e6354698c3)) (.fork (leaf 0xd619431823) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x14624c41803) (leaf 0x125643484))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xbc5712e0)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1f63746d85b)) (.fork (leaf 0xde1ac3382f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xea1cc2a853)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2023c4688b1)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x12581a)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1ee37c6b897)) (.fork (leaf 0xd219c32829) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xba1540e815)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ee39c53867)) (.fork (leaf 0x16224447889) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xcb58f240)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xf21d432855) (leaf 0x11762726c))) (.fork (.fork (leaf 0x107147) (leaf 0x1da394668c5)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1288a0)) (leaf 0x1da3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 7 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ea35462895)) (.fork (leaf 0x1ca1d432845) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x610a212422843084)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1962ac45883) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xc3d802fe)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1e61cc29833) (leaf 0x11161b434))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b62744d88b) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xdfdb824c)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1f23646b8c9)) (.fork (leaf 0xe21b435865) (leaf 0x106e06262))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1de2bc5582f) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1d239464869)) (.fork (leaf 0x16a2744a893) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xd2d9e33a)) (leaf 0x2023045f8bd)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e639c728e3)) (.fork (leaf 0x106a0b) (leaf 0x11de34270))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xb355f2bc)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1662ac51883) (leaf 0x14785e))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x12a824)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(prev h 5 5 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 13 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 9 7 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 0 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e635c69853)) (.fork (leaf 0xe61ac31843) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x4e01c)) (.fork (leaf 0x1d22a453889) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1d239452865)) (.fork (leaf 0x1922a444809) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xc05792f0)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1f636c6985b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x134838))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e22c456891) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1f63cc71873)) (.fork (leaf 0x1722644a889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xdcdb2362)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1c23646b8d5)) (.fork (leaf 0xd618c2582b) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1422741081d)) (.fork (leaf 0x1622bc5382f) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x340580a012223846010) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xe214427811) (leaf 0xcf597242)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xf21dc39837) (leaf 0x1378be))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1d239c728e3)) (leaf 0x17e2e45b8b3))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1c22844e891) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe7dc838e)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 12 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 8 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 15 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1ce19c31847) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x18620c21803)) (.fork (leaf 0x1762bc5582b) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x19a2744888d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xc758730c)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf21d439855) (leaf 0x114621440))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1622bc568ab)) (leaf 0x1e62dc59833))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x17a2744d895) (leaf 0x144858))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xe25bd24e)) (leaf 0x1151cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1b23544c859)) (.fork (leaf 0xda1ac2682d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xee1cc1b833)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1da3946686d)) (.fork (leaf 0x1aa2744a815) (leaf 0x13be70280))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xd65a5348)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1021f43a86d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x11b806)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x3f43f87e0fb1e43a85d07a)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x10218428821) (leaf 0x12b826)) (leaf 0x1181d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 89 [91, 121, 25] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 14 3 (by decide))⟩,(bitC h 36 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(prev h 10 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(low h 125 [126, 127, 121, 117, 93, 61] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 18 0 (by decide))⟩,(bitC h 39 1 5 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xe61ac32863) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x2023f47a8dd)) (.fork (leaf 0x16e2bc548a7) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1ca38c628a5)) (.fork (leaf 0x14622c41803) (leaf 0x124e42274))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xba56d236)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ba36c6589b)) (.fork (leaf 0xfe1bc35867) (leaf 0x1338b6))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xda1ac2684b)) (.fork (leaf 0x1622bc56831) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xd95ab248)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1ce19c23827) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1622b44682d) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee3bc73867)) (.fork (leaf 0x12223c46889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xca58d240)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ba36c6685d)) (.fork (leaf 0xea1cc2a835) (leaf 0x1368bc))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1f63cc5d8b3)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14968b288))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xe45c124e)) (leaf 0x19a32c6288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(inc h 11 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 14 7 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1b235462895)) (.fork (leaf 0x1ca1b432845) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x79072)) (.fork (leaf 0x1d22e454889) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ca31452865)) (.fork (leaf 0x15626c45883) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xc357f23c)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1e61cc31853) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ea3545a895)) (.fork (leaf 0x1762d4598a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1b62744d893) (leaf 0x143856))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xdf5b724c)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1c23646b899)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x105e04406))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1de2fc578ab) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e23a4738c9)) (.fork (leaf 0x16a2644a893) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x10c151) (leaf 0xd1d9c336)) (leaf 0x1101bf)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x202384688a1)) (.fork (leaf 0xfe1dc33837) (leaf 0x138840))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xb255d2b8)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16629451883) (leaf 0x15069928c))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xeadce252)) (leaf 0x3b06e0d019a3286208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 5 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 13 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 5 (by decide)),(prev h 9 5 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 0 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 16 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e635c698c3)) (.fork (leaf 0xe619c31843) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x7)) (.fork (leaf 0x1622a453889) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1d2394628a5)) (.fork (leaf 0x15226444809) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xda1742680d) (leaf 0xbf57723a)) (leaf 0x17a2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1021c437851) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x2023e440879)) (.fork (leaf 0x1622b454831) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1b22644b889) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xdc5b1360)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xda1ac2582b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17e2c4578a7) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1a228448889) (leaf 0x13666527e))) (.fork (.fork (leaf 0xc214427811) (leaf 0xce595242)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ba3344e85d)) (.fork (leaf 0xea1942a835) (leaf 0x118e2a452))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1be36c6b8d3)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1422744c821) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xe75c738c)) (leaf 0x19a3144684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 12 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 15 6 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ce1bc33863) (leaf 0x12f82e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x12620c09803)) (.fork (leaf 0x1762bc558a3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1de3a4738c7)) (.fork (leaf 0x19a2b44688b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xc6d8623e)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1de39c578a7)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1422744d895) (leaf 0x146685286))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x12781e)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b235464859)) (.fork (leaf 0xfa1b43584d) (leaf 0x10960b414))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xea1cc1a833)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xd5da4246)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021e42c839) (leaf 0x1398c2))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xb6565234)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x148860))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xee5d53a8)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 6 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 10 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 17 6 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1b635c698c3)) (.fork (leaf 0xe619431823) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1da3a472865)) (.fork (leaf 0x18628c41803) (leaf 0x126645274))) (.fork (.fork (leaf 0xda17426845) (leaf 0xbd5732e4)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1be36c6589b)) (.fork (leaf 0xde1ac2782f) (leaf 0x10d613266))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xda1ac32863)) (.fork (leaf 0x1822c457891) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ee3d479873)) (.fork (leaf 0x110197) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xdb5af24a)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1d21c434867) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xea1541a815)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x14224446889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x121812)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ba3546685d)) (.fork (leaf 0xf21d42a835) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ee39c6b8c7)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14585a))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xe65c5250)) (leaf 0x1a23346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 12 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 15 4 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1ca19422825) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x640a813024043084)) (.fork (leaf 0x15e2b45588b) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x15a2444688b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xde14427847) (leaf 0xc4d82302)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1e62d459893) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b62744d81b) (leaf 0x145683286))) (.fork (.fork (leaf 0x2b03603c0600b21582a018) (leaf 0xe05b924c)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1f23646b899)) (.fork (leaf 0xe21b43582d) (leaf 0x10760740c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1622b41882d)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xe615429843) (leaf 0x123896)) (leaf 0x2023045c8a1)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ce394718a3)) (.fork (leaf 0x1021e43b875) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xb4561234)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fa3ec798db)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xecdd2254)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 5 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 48, 60, 12, 108] (by decide)),(inc h 13 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 1 2 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 17 3 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e636c69893)) (.fork (leaf 0x1c61cc35863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x5b036)) (.fork (leaf 0x1722a452889) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1da39462865)) (.fork (leaf 0x13623445883) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xc157b2f4)) (leaf 0x17a2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1f636c6589b)) (.fork (leaf 0x1e61d439863) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1f63cc59873)) (.fork (leaf 0x1722844c889) (leaf 0x14267d284))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xdd5b3364)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x131832))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x15a29416825)) (.fork (leaf 0x17e2c45782f) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16625449883) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x122894)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x116a2b)) (.fork (leaf 0xfe1dc39867) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ee3cc738e3)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1822844e821) (leaf 0x14685c))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1298a2)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 12 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1ce1dc37867) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1322240c809)) (.fork (leaf 0x17a2b4558a5) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1de39c71867)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13e84c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xc8589310)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xfa1d439865) (leaf 0x114e22442))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1722dc5a8b3)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ea3cc72875)) (.fork (leaf 0x17a2844e895) (leaf 0x148689288))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xe2dbe37a)) (leaf 0x1a23346588d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1f637c6e8db)) (.fork (leaf 0xfa1b43284d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1622bc568a9) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x10e195) (leaf 0x141852))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x124898)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1da394718c5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xda14426845) (leaf 0xb8569236)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x10f1fb)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xf05d9256)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 14 4 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 18 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28ca214ce8104be3a0a213c613129d109635f86bd03f5108e4ec84218c261ba2202c8190809107e35c86b703f510660e8824e880b205c0fd4401943e1bcc56286ea87f719cc55d867487f3192c55d864887ef06cc10243f594361d141e643f3903e1ae42d3856287db287c35a89d90dd10fa640e81fa87cb288c1a08a8506790d061a08a2287c71ad451343e184be13e204dc09b0b12287a1eec25f075613e21e6ca1b118a16b42e443cb87fe118a170c2e105b607da1c1c2e707050f0e50f89db0dd10efe11386ad0bea17ba1deca1f02c208521ddc265038a09521dbc1b704b10ed63cd884c876721545678852870318ac1c043b1944e26ac56c89a6875f286c045826501f50e7647b88f903f50e3e0eb8195049d0e364eb8a268717173450d438991b2236c519437589ca279c50f437386e60dd40fb438793a61e644b48950870b174450d438385c607da1c0c60f11f217ba1bfc67d156e19da1bec125024e07fa1bbc36d06d207da1b3c37106de07da1b2c347069a07fa1aecea31d650b1e1638d0086b70b1c67f4359858e33f21a9c2c719f50d461638cf884df09bc60a434584de304a19dc26f18210cce1378c0e866309bc60642938526301a196c29318090cae1498c02863b0a4c600431785262ffa14bc29717d10c4614b8be6861f0a5c5f24309852e2f8a182c29717c10c060058bd885ef0a9c5c342f5854e2e12177c2a717050ba61538b8085af03945b242a185422d5216ac2a116a50a8e1518b46855b0a8c5a24295966e0ab414a8b2885a70ab4592415594260552168c2df08cd0b3e33f85fb0ca10b363c789610f65015602a81f68597047450e42c99a2a1e7468b42c799ea000467b42a5810201da0cfc19f0ca500a618f8029064d0a7e3288a9d0c9d0a765ae8b5f011f023c512429797ba089c5ef429397f618545fe428f97d6297c5f6427f982e18c460c426f981208b460540eb97962f245d08a5b1745002e0058bb9178d002e16380eb054e2e2414c8b7b054a2dac1508b5b051e09fc1498297053a09bc0058eb11d5e2baa005c00b15f109be1378b06853b0a745884297852e2c7a149c293165d09fe13f8b3e851f0a7c5a640eb854e0a6407282a105462e745cf8b8b171a2e1c5bb8b7916da2d9c5aa8b4705920a541478b2716522c8c58b80eb16290b2659b8b31021e2872163c2a7053203945d98bb517422e8c1588b99170e2de45b28b5d149a2d7a158cba317422e2c52b8b8c855b0ab4589820916290ab61478b16854f2df41158b7e853303941528b6881cb0a9c1568299052a0a3c59c8b3b16662c9c5948b23162e039458a42ad85462d22153c2a116ad0a9615282a3053e2d2a152c2a116b10a8e5a0800316850a865a7822516a10a7e13f8299167909fe149827f16590a4e14b829316390a5e14e8297161d0a7614e829f1d5e3ab4574429f80162bda14ec26f16090a6613f8295165509fe149827f16350a4e14b829316190a5e14b82991d5a3aac573429980162bd214bc26f16050a5613f828f163109fe149827f16150a4e14982951d563aa4572429580162bca149c26f16010a3e13f8b09051e0a4c7538ea515c10a4e0058aee851f09bc57e427f84fe0a3c7548ea715c50a3e0058af084ff2bfc137ca1715f5002e5098aec8013002454d800a84d3002454c800a84bf002454b800a848f002454a800a845f0024546800a800f0024540800a800b00145218006845b001452080068457001451f80068007001451e80068003000451d8002844f000451c8002844b000451b80028413000451a8002840b286450a8a2e83ff285c5098a2c83f7285450c8a2a83ef284c50b8a2883cf281c00541e593d6002a0e9c8e300150736470800a83671ec400341b18f5e001a0d2c7ab000d068e3d4800683431e94003419d8f46001a0cdc7a1000d06663cf800683031dfc001417b8ef6000a0bcc777000505de3b8800a82eb189c00341738c4a001a0b8c623000d05be30d800682db17ac001416b8bd2000a0b3c5e7000505962d1800682af168400341538b32001a0a2c597000d050e2ca80068283164c003413f8ac2000a097c55f0005046e2ae80028227154400341098a96001a07cc547000d03ce293800281e3149400140eb8a3e000a072c51d0005038e003851b0009037e0038519000903460038517000903360038515000903260038513000902e60038511000902de001850f000102d6001850d000102ce001850b000102c60018509000102be0018507000102b60018505000102ae2808008815313c400440a789de0022052c4970011028e1fc800881430fdc004409f85ae001204ec2d50009024e169800481230b44002408d854e000203ec2a3000101ee150800080eb0a7c000407382f20012038c177000901b60ba800480d705cc002406982e20012033c16f000901960b6800480ab0514000405382860002028c13f0001013e05c8004809b02dc002404b816a0012024c0b3000900de0578004806702b4002403181560012016c0a7000900ae0368004805301ac002402780d20012012c0670009008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x15546f7435388fe37ea19dc33b06a60b2469043538ab234ba19dc5571a790cce199833b0592347a19dc5591a590cce2ab8d3a86570cac19982c91a390cce2ac8d2a8657155c69c431d863a0cac1648d1a86571564694431d8aae34da163c2c7063a1584672431d8ab633ca184c35b0612158467143098ab633c2174c35905d2158467042e98ab633ba16ac35305aa158466f42d58ab633b2169c2d306760a8c5f9832a85a709fc60f42ad855a0ccc18e830917e10ab613f8c1c853b0ba42a5829d05aa0ab4169855c8a8315040238a1a8b8739442488e528b8328946ef83d91bc10fc650e83f11445019e0338a1e80ab1184233819700a9147611280990a39150e0c382a68a4b089403f80768a471a0c2a14515844a02f404c80768a1b086c0a785250a45125e51384c3092d12fe11384be8a17287c0b0851489ff25744af850d0a150fce11283f2878f0b7c51142cd800a0b321c0c227070109a61e3826908ee13fa08ec11d0241113e47c844e817708ac05d44b38966289a256c4ad144d12d625a8a268b7f1bc450f45bd8dda287a2ddc6ef143d16e63758a1e87270e4c51245b780021e02123c247131916a612f89ec8b4b09a427f40fb81f6286a2d1c5c9143516862e58a1a85530004154459f845e23a20a3c227028d0e461c88a24872b0e545124397872e28921cdc39b14490ff611783fc87330e64512459d845a18a22cdc22500ed03de07b8a1a81fb03f450d4599841200ba16cc00505b1126e123849a80df000c037429b844e17ba107c20f143d08461088a1e800f001c14d42138426287a2cbc26914110d0e1a18a228b2b0ce45114593934e289a004c009142116464d18a268b1f26b451345639352289a281c9a5144d046608c8a1c895f12bc513430f844a158a177c0090a050a8e18782ef17a603ac5ea8a1d17722ef45d382a3171603745c642ef97720bba2c6c1b70b170a0c12d45899b7613cc6de42f185d60bc40fb457f914e2b44456457d98921a1c625440b881607da2bdc0090a05047e08f8a1c8abb157459a42ef85de2f022a8c5511ced15e62a88e74853b0a745b0454b8a962dc22bbc1ef14c207ca1a7cd69069e35aa2bacc9b0dfe32722b8cc9b0e0632722b7c8c509ea22a43db81fa8adb0c7c0498320836b1a4c0da82050ad300140ff456199b60a2c66c455f995232ac64d8c9d191e29f4643452d8dd2287a07aca1b01ee294c07a44918922288a1d3c327148a0c8a1afc373096d0cfe20a830189160b5a17ac9b9136628ca16bc465150e117207fca1b01fe291407d42b1830e098c12b428b85162872153c26b04a10a660ec81d703ed0a5e30986728527061c128428f874e2892137c33f1445039e104852c81cb35a41af8d6a80170a3c2af826f05260a845fc829705ea0b5c00580e505320a9c5ec8bdb05620c045c68b8b17962f245ae8b5f01ce16dc50d430196ca2de41808b8b17922db40818a1c86032e1c5ba8b8517362ebc5dc8bc285af0b5c5ca830101d62eaa17ac30101d60bd45d78bc500162f6a2afc27f18450a3e61a8c330abe0a3c612455f85422fd41968345062309fc61042a18622157c1778bc505420bd45d8455f97ae0bbc5dc8bc085df0a845d68bab05620a8e14a8b9085430a5416b8b96852b0bbc2af856105420a8c2ae82948ac30a745b1455f8a962dca2aeca1d1662018c599455b99ce001c67445599a46001469245579a620bcc69945559bda23746f545539c8e25f472445519ce61324738454f9d2609a474a42f79d36002474e42f585ae2e6c17b854b05322dda16bc2f50a9e0a7416b454f8a962dd2106c20d143d153650f86130eba1bc211fcc9b047e32722a5cb6d01362dba2a4cbc9179617742eb820487db287c309875d07d9151e20482b30861150e29c86528a7715cc36c4215842a287a168c48905a112c62588a268a57017419c44c9937e1324513452988da11dc51845278b9e286a292ca4f03e1148e10d814f03e514861be81ff0082040228fc4cf043e07ba1b0c46d06c20c9a28ec1bb00ed032e06380cb03ed146e20e841b03ed14663f687f704090bce1798a228a2f0d9419043f790ae0fdc42645158436084a033c20d0422019c289c21d03fd14463a2874914360f5c287c08b01ed14362ec85db1465142e4b1895f12ba258410285d30baa28ca284ce2d12ca38ba283c8af155a22c2282c1ed149207c2280c4651512117a031c063144513f650f84ab094a083227dc5df0bc228ca1f4c81f07d113e635986b109ef1ed40fd44f5903a1ed445444f390e621b410244f192ce25a4519433d867a288a277cc4f18c913ae64d8221193904860908a1c89cb1044244845c89bb261c250412f825e059c0fd44d38f3607ea266c633097f17dc2f744a78cc219a432644a188ba2a3c23044498912112224fce5b048e397224eca7904a10fde0a283f689331e6c4a74497880e12d2091c1231439047650e8a51023912564d38ac71359026e04d8a1c890f36346d1447f9bee08bc6fc44579cfa115a23cca8b096511ae3798a1e88b7101c25744599446123c19e442988523a1a22bc4291d0911464af895d1465113e315860f077d113632c86650c99112e1298a75049d11261ff845c8847108c50f44459446123c19f44418aca07ea210c9e1084110d63168759085f1a0433d442d8d021a14519442b90de)) (q (ReplayFast.packedGroup 6 0x362c3218d9f0c8a36cc32b8dc70cd2375c21483590eea382c22b8e170be2389471985548f43289404584d707211e7e51386b513b616423cbc9db0b0a21423caca1f13b2184c2df479391d61a54498479183221e3614082568f1714cc3a8864a8f0f0a0c06082548f070a741ae827f0afa13ba3c0c47b030e1dfe22f8a9108c11df61a4834b1461143e50d804507ae143a3bdca231aee0d3a3b9c5b9157e14b2302c7450116286a005c35d0c0a1dec61b87790ee6002a3bdc2d300151de60d68c248eef380c4788e0486bb2fac3018bec853b0a742a0835c8eeb3a4417b477385460a823b8c48908d11dbe02b80350b311db65e5812d179106860d089568073017401c41a38346066442b4039807216623b5c191050e112a3b4c9790c020fe2159c2b30ecf0b0c15443d987b228923b2c03d0b3106860d0894e897312e425b476384d6061c1294475830e11d422f435586aa07fa04cc4e3096d01de04c80768e030a0438042ad8cfe081214acc9b0e0e3272075c29501d60ab23a9c0470a7e03da3a6c35d008e0a723a4cd7301f735246ae402781f6009c07b41ad989206b462547439c26388239bc70b04091cce04d852c82130a5c30981088d2731243498c4a8e5331c463c4171943e181c33d817108d51c8650f86070b7e05c433d471f824e287238ecc9b0e16327238ac1c1038607da37ec857028a2132084c1090cf51bde37b86fc85370a6c0fd4119943a0a1c08c46fd8dfa28ca389cdb31b8d01e603c859a8e1f340c15e8d048e0b0a1c380c191049d1bfe2448466858b0b1415446f385061062089c64b02261942378ce170ddf389471946ed851e07fa375c6690aaa10a42f8831108ae0d12374c6010c911b9e37d82048dc718ac31781fa8dbb31e464746db8ad60c3a298c53101cd1b6650f86070df216fa0bac17502de16fa36bca27038a1b4e26384ae8da3064422e46cf83221b36247845c84c3098413c82548d971d1431c46c18c0225f449842bd857a289235dc8b911921142354c73f0c7318b439c413d8922118209dc13d027628c229ac53501cd18de31c863703f51a9e0c181f68c6718d431981fa8d3b14dc07344bf8c6612fa34dc931034a24aa34cc8ed11de07ea34bc7890b6d1a564b0896304091a3e22f8a6d08cd102e204840a8a1f286c138850e8d1b0abc154468b944e131c0e584b08d1328942638083072506ae15982a8835306a40d581fe8ceb022c1c946738076064c2cc467191e623d40fd418187b228920bdc17b0302253a336c47307fe0b422fcc47305be118a2f6c08701f517ae7088e2286a7381c6f183528bd336fc6e845e79b2e36c22f2cd971b55178e6b78d8485930b246ac45cf9a8a35622adcd451abd155e2ad85568b9b328465a45cb994232ea2e4c3171915171e63a8c8a8b8b31d464842a5854a31920dac1b51881154e6148c408aa306d461d4351985230ea18ec2d50bda370216ac2d50bd636b216ac2d50bd2366216ac2d50bce361a16ac2d50bca35c216ac2c90bc6356a164c2c905aa0c741a88d0a85930b246a342d58a9e0b542e78ccc8a9f13342e68cb6899b0cc42e58ca286630c5c2e48c8c862f0c5c2e38c76862f0a942e28c66854b09fc1988c5084ff06d418b8c3c839f08940098367054906d6182827f185500be007800d04120174170802e80ef08940638081039e01da0d7c68d035e06d2148c22711ea1af426641598522056214ac2950bf10ab614a8bbd055a154c5e84305852a0c142a78bbe893f127c2a845ef8bde15422f9c49f0be519a62f785f28ccb38a471c465f9c5638da32bce291c6d191e7068e1c8c8b383470d46439bb60d6a320cdb91b9918fe6db8dcc8c7b36e46e5463b9b6e372a314cd8d1b49189e6c78da28c4b35946bd46239ace35ea310cd671af9187e19d8d508ab315646a842c799820b1a30eccc3058d174666185d08c3732646564619992e32b230bcc99195d182e6368c808017002c62e46058016316a2fccbbd06090a562fc8295172517e65c78ba885ef3a2c17b43459d120bda196ce8b1d1d0c467448e8e85430a8462242d38542310a005c2a10016311a151c2d318590a862fc8311068a0cb415182a117ed17e61698c308beb0b4c61742f79d1a0bda214ce7f0851154673785508be739b42a845799cd615e22f8ce690af1127e722849e8bdf390c24f455d9c8215722aace3f0ab9152e71e854a86b737a41ad43599bce0d6223fcde508fe15546f8447f88fe37f22f6cda90bd736542f4cd830bcf35b42f2cd570bc70b246a1433b9a220cea2accd1306750cce68783328657343419545579a120c72164c3510aae156468382c91a3115662ac8d268aaf155c69a42c799aa0b1a2e8ccd7058d0c2666983088ac3334418442e9999e0ba22adcccb05a90d462e783510ab633242b08cdc8ab7156c67545cf9966173664f85cb9912172663985c798c61716626833198720c5e13f8c26860b2f3c156427f8aa609fc198831717de2f34182427f84fe306a2a9cbbb0a9f2e3c5d2429d96460a721aecb2105390bde1ae82f70a9e3a6217bc2f71d410d761ae85530a9e3a5a2a9c2f71d3d127e24f8e590aa6393a24fc49f1cc515762ae8e570aa639322aec49f1cc1152e2a58e550aa6392a2a5c49f1cbd0d6e1ad85551be90d6e23f8e0086b30d642aa8df286b311fc6ff435386a6) (q (ReplayFast.packedGroup 6 0x17ec37c867f0b392236145875d0775202e50d812510151ea6663827719890a863d482a1111630fa150c2a118ad222e6248c4b14e230da338c6710535222656d892a910f098c06d81870b1906e6248845c827f04fc0b681fa831f06e420a818e91071244244895690fb289c475850290f7289c1b386d28dff104437f4039831200e207aca1b07ae011407a40bb944601841f58594806f07fc2898089005b00dc024802d0175127624e8252902f205c1da487984ca032c128442b90ce10aa43bc67f0bfa1942031c063143921d6047838490e7022c0f540cf84ca033c128486583e2293c0f9486381b61daa1cdcc9b047232721ccca250732293c1cd486189aa169242fc25114b2095a30dc06b03fd185e30d8617193632746498c8714fa32120a9c5a102a6168a42ec2650c8f071412d464583a21e1a281ca270a062b142c745c18b82191a1adc35b0c8d0cae1ad864485d30ba419542d385a6315a3d4c2a118b1191e3d4864686771ea470c433386661c3c19d8d52903b0ccc6a747e9866635321accdd906b1067e2a0819e8fa7037450e475781ba287213bc2770eae286a3e7c0dd14391dde1f287d28673288c4ab8953130e1e7419c4767958e1fa233aca2509ae19d2201c47b0eed00e605f80388567100c15946c188e61b02339c2e70ce5073e00681ce882f0bac3b342db882e0b6a2c0c81d0f9d159e35185670b020c3a42dc1c70c621cb412745538bea154a1f9c58707e517b62f68a1a90ab0a2c14187738ee6287a429c9d70b1d212e29f897907f121264ed8562908f12145184845882610540fb48438d56140a420c0d30b3520ee3ae86370e7120e6242848d105120de513851b095d20d628d82a8906716b4418c75d0d6a1b2a417c9d7076120b61c1882b88e6117a3b3c4130ecd16666eb835880bf017c2cc448189021692414c26704ba28c207eca1b007603f20d5c1ab03ed209e29f8541063d20960678100904725843cc8952904307143f0c26503dd103e35287e0881b103420781f690370fac1dc481381a6035c0fb480d8b8219121d6c3ad1449047e50e811f148e048a016c02d006207ba405ca1b010a03fa3d5cdc308ff1eac6e9847e80971e644a840498092013c0f74037806e012c0f748098042006450f828300cd1f0e50d838b153a149a156c683055917a635986b103f505ce0b98204875b36ec1d68dbc82632f2c5e481311439175e2f483528b5f1f0c27bc7b709ed04b609685d714350c162dd8ab50b79031606285af171a2ee407540c594362e8c0628b8d060915ae2d3856b0d461fda403c53f0eae192a04fc09f03fd201650f8c850aea200e6478ca48de31ea437845138436144a1e9c77d07a50ebe50d80c1075d200633f86070cf510862108a1e8787287c2c386b907851ffe407881303f51fde4098587061d0b6e1b782af05b61d9a3c9c9bd0f2515b60cb800d05ce00ec3fb40ef80760c7a076c0ed01de15b41be455f9956157c6428c8e8ffb095c52a824e8ff723ac34a89568a3f06dc28f47f981ae16623fbc1f701961662073c62f0a66039a3fac2950e3a08123f8ca1b118a14fc2d0432186462a0c19047bb873a1eea28bc4730a2d1fbe05e80bf03ed1fb60c088ac8fd71ea470b47e989ea22a43db842487a711b429487b107a60f9c1fe47e795060e5a2fcc48f0bf11f962d985b103f51f8e04d884c8fc3276c4d747df9306255a22cc06108b11f764ac8ab712a51f6e02c811c8fa70cf41a084910f3a253a3e8c92d156224ca3dfc6b513b226ba28bc2df0a2d1c7e3cd85b68b6b16b42da871f0f7d1f3e4798696841f287c1098a51041d1f1e0308a1c8f8b052c13881ea8f8716b446288a88d2f1ed434b47bf943601041eb80fc8f730f5c3dc412983f60e743cd87b50b6d001e094800687eb286c29f83f48f7b23ac3ddc9d7135d1c7e2d6871f14350fa62d983e8818b031450e47b9857611cc18f406b83d601ac0f747b3856a0c9a3d8c129025628c20afc14902be051a3bbc60112fa192a3a6c97d08c20b7a22dca270986116a375ca270e9a1074375851a8e9b289c26384b3096a07241b346eb86ce1a2a182c0eb060a1db45db4099898a0262321c4c7072515461ae8c3714361d345d185510afa13ba2e1c5c30dd517be2e185ee8b83170432143538eee17041a9454b8b86152a23fc5c108fd17d61ae85f48aaf1c3c2ab432b8e1e0caa266c35d053a133465d43338e1e0cca30fc70f0c3d0b4e1ae82d285470d7415141b5853a0d740da42a186ba0a82164c29d06ba1c3c16445c986ba0a742e4433186ba0a7419842d5853a1c3c1ae82d48f5f0a741ae85508a9f0d7414e854e8f5b0a741ae84cd19690a961ae829d054909fe1ae829d04fd0c161ae829d060903ae1ae829d01d50c5e1ae829d062e3242305c00b0c1519a62e18668893f170c24f45f38b8617ca2aec5c30ab915562e185548c8f1ddc32346458eee19121acc5c106b10d6e2e08ddd06b51eae3bb8e088f531ddc705418f82d2051a0c5c18b031e07da3d3c195032e07da3d2c4eb19511dd629185390d061dd214bc05d03ed03c635886b30eba184c0bd81fb0c6e03c414b47a38ca61dd6558864c8327123c0c9845c8ba300ec07b4559993608f464e43098e1e17043bb85c3143e321c27585c7194a172c65f83090ba20ccc2ac8d4d0c4a35842438d770c76) (ReplayFast.packedGroup 6 0x2fe05f83de8a6b1edc29a419f8c06067a2e6c6b111de184425f41558c0605520d2c929100904fe0d2880481e703cc09f4185830a1bba2abc5cd0aad272e50f86b30b0e1d7421047db943a049c3ed45318a8a14c203fc07f0a29272626284ae938f371c6d38db285530afc154451d810614724e0c9c108fd1eb63d685568e9735846bb473d8e961cf422849c5943e06f40ef82128ee7287c4f0875d0ee51ce63ae869f0e7100264ee8008938732942e54929925206924e0cdc3137f369c6d744cd8c0607aa174c4cd05d1256634a89589377169c2d581fa8683288c1b281ff057e0d024dcc263038a095a4dbc5990b87387c70785090b8525ce27785c48b9b172427585cc8ee7184c3b9493b9aea24ea494c9b319491d263a48972826b2f2c09a8bc88ddf035c4944137979204dc37749b38aea321a4d5c9ab0aad26be19d8e24935b15042d149ab8af217324d4cd41144635541a7894a854f032c15349a79aba26321dbc283076d269640284eb1949268e11681fe934332f42b04997838a217a2bbc20f0aed265662989368d271a4c3fa498f868e1eca0d7c1af189526366b9893a8243026c090498b86a213ba16cc34705b126260f68a5d03dd261e2778c7a8af313bc2e344578af2115a4c0cd4b1ab915de047857692ff171c483497b9b5e25d66b989739276366a4aac69512a9231e11e80050fe9201663d8c85100a323c463496f9b5e1eaa4b6ccb905d125ae2778c7b191d1bbe09c8a308a9f153c2ab45c38cae1fac37785c292d338b44b28e2e8ce719fc2fe864e8983016c05f867287bf00ec017427584ea0f7c26045e380d614822c6c0c104ca1632164c2c90bc60d3a4b3c4db129b12f4259494b8b9e178a351c0f90cf11a8635086a303f519de55a867680131d7c0044947838e093a4a2c09703fd250e0a6814692830a0c06d824e927f148c10245fb8cfe17ec329427b84f6097412b493d8d0614e4326491b8b5a1bcc50e470f986e1c3a48cc1c70d6a098c12847499aaa288c6a0834f0e911c3e3d7870e922f185430181468f5306dc3c846d383921b4a387c57d09dd1b860a5818e8dbf1d2c27f423d993608f464e46d38296051a313ca2706d61b4a25cc4db097117c6084820486bb09f451843538dc21b7c4a7431d8be2115a14ec9191236189a06ec91901ba245c3d483530e1e0a741ae831d1ba10c2648c891b0611154606e89170aa11e0e48b80dd0f05170e48d85c28bc724642f144cd81ba245c2664629923218a2243c919090d06d606e81b48593037448b82c88b93037448b85c88663037448b833085ab246448b80dd0f520b523d7c0dd0f5d153e06e89170a9d1eb606e89170f590a9606e8917054909fe06e827e81d7037407544ef922e13ba18bc91701ba0c5a305c9170c15002e48b800b18da320a214c91b0851115e48d8456927724646c44939922e31aa49bc91718d124d648c8d8a925718244b183fc8dcf1be43734929807a00ba06cc03d01b200ba490c4eb1909231e6538c710b8d210e0458a24846b08d451845cb8b960ba204fca27137a210a026c14d118d00ae026802b013d07ce03881f2923739e44f18e7a923335fc40a8d808abf32542af445988b2288a11ec23d047207fa48bcc5f038e31823d2ca1f190e324c3d2489b91e2226a469ce211b86234a021c043069a0c82488c7eb1c49243e06f80cd0d2a1e643ee490d81be033434a49098a820c7a077c3d701dd1a9e0c486a6920f17342ab4905833a1e643ee885711b213c228bc1ff0082145a481c2df0efa28c4242834292030aec19341b188161e9c22f419b833606c43ee472198e213ac63c880283670a0c0c3826b0182096a0cec19d03661f720dfc1bf158e1c82427c85115ae213a47fc47d08c116de0fd87ff0b6d23f606b840a91f703740818bb9179209fa472c513042922f647280dd97162e3406e8a1c834b31ec64788bc833306640d287dc91f31fa46b044b58986101c22d8a7b096923d63d8811c91d31cc465848e786ca08cc3be48e5977203aa471c1c7095d2386239840708cd237e0c388dd88f6118246bc03d0a821e8a1fec955159e255a149c263038a0a4a1b1c2bb144904ce099836307f9048603181208a6b16ac29a48d585d2329465c48d388fe384a1dbc263076d0ba63d482e88aaf1ea42ab45618f52158230ec7a90c390b1e3d482c685931ea416448d18992163a467c3d714492336140824e8de30714132885e89f31edc27c44a1891e1282313cd491ac623343108d8b0c4e367c31d8db3101a371c32b85990de2170a466cd630ef5046650e80610231232e51389f910221642394cca90abe15d439448c789ae07aa460c4c9137a07aa1bac37509c6254245fc47b030e117a390c79114aa1c020b8ca1f02e22aa439048bd89d632920b9c47d08e624a2089c11302e61942260c4c10b490d564a78adb12a103966b48d6b01ca0d5245dc6ff14d213923b3c7670d7a1f9245ac28b078522ce55086508e771cec3a38a3291630dbc51248a78d021a141c448a5810a0402451c5850765228610d81f0913b07c40f68277011e168a44dc6310a01226623d81870a01202605780b30c5617dc30686708f7f025c404444594460d94222421f93f21efa107c21f043228c20b1ca1f0436058c107489794460d0c523826e912b1ab435781fa8a3335a428c8d6a9123)))) (q (q (ReplayFast.packedGroup 6 0x28a61528a54816b02d451447a98e8a1ea22cdc1cb0b351e26476878891c71a94471494d8e7e294a405c94d144d12b62d6880a801326140044479944e11e42564305860a287a24ac495144d07561b881d480f302f403c41bb87e228e203fc1bb00fd1bb63768dba90a7214c51346db903e1b6a012c343004a16522c1c695040a1e643ee45658aca160a0fcc1f90da529a622e8a6908cd00a62398028952f11cc233426984ce09a21acc3591b8a364c2f24a6b8e8a29aa48bc931122e255a54ac97714ff26d453f42479306091a549c473036129de53b8a24952323ac4294a8d8bea28ac52e8c25187e30dc24788dc9517068c102422d845a1622544c5fd053d2a163d3845c9507180c0a583f8899b09dc2664a8193ae215a53fc7550b2d20b6204882c94fb28940458393072e01ac04e802c94f709dc3a282548f5309dc3d44827857a0e4a376cdbd075a1bb234dc69b0225010e1318043006d01963a288270c950146511805100ca0d945274675944a0aec33a4a798092148253bc2af072517b609285ec94e702240f64a718e2a0ac2287c7570b5a143a536c7450c5a1dd2535c62d10ed1a6e30089bd0d3523964728a1e9093289c4fc879f9022212456e879e94cf26f42c9485989c22162532c18d083a0b5a347c473080e1a3a41ac83503ed075604081d4920311cc4804a6381122622530c9bf1b910e062fb83808a1b06dc131850c94bf11f422f4a5d8afa2652254c63108bd0a9e20d841d09520a9a4c5cc37184a15f44c5487384ca131c0e2887290e30714263806a90d321a44388a328f131e2438f4a5b8922238214aca0b052a241a52cca270d4a27641d84a5787e21dda52ac1a512d91f8e047808b07e9048e3f1812294a709dc30281ea94a30ad41944a4f912e0cf402c805d03fe0afc0fb4a4d855e0b1210bc21b042d292e0a982ac949309dc0f74a479446058c0ff83650582225a4dcc603137105fe138887282532044094403985e200e204ac16102fd01e604a8078948b16242eb4a43937a1ef640887bc8317183c4fd405f83ee0b840c5805e8fcf28943f38394936731e43d28c950e510c5e30a86130419069645e85f5187e265463d8317034a0ba21e2c3c5018511be237846091670cc44d947ad990e1eb22c1c583061d1cee216862d04061cec45942038c5a10b4101459b801a0d9c041859a946f289c4eb88ca83bb078c0ee885e85eb0bd451b4a4184ca06dc3c340f59436022c13880f485d322f42fa8c3f132a0d44277893718e20cc417489210b9528fe3d3858c947b14f43d14a3b942e00b211cc151047207a251cc79d0b2909a626a8268847f121c31d41a78026005c0d3423b87920dcc06141a9868e0d3411d41a7883a064a0bfc17f0352069a01cc03903ed08ee11d823e92f713841f782ee8ca71a0c32742038e76194a05dc79d017500b6289802d03fd07e60fc820303e1212651386b51091222623f897b1b8501b603681e882e722240b9422384461df251bc5a9146508ee11d823703fd28d628d8468842f058410b494d88222532517ce3b0aa928b62dc85bd1586287a42cc4db0a511a5e0e5852489a716cc2d88696810b134c42c402d810a00b246ec17f11b903de13b874501ed09be3ce826e888b1e74222480398f2200c4b6427588ee09d2515c5530afa2652514c39d0e3d28560608a14943325f42334a178436285a0c9c48f0326286422e4a219c66155424f831108ae152c7188e211c2611fc6e18da71b5d28660c681f6942f05442824a1583220a1c42e4a13880e119a508cca50ac127563f489d4941322f450445c18b321702507cd770c512836483857511cd282e47385c90aea241a504c5531329281e4758a0682eb287c30981090a5a05d42df476381821d8a0ebc54303ae07644d34a07943e276430984230f2a04240bac14302e906be38e8559035d1466072822b0a3127ae4f58dc6940b13140e284ae934f0e0c45f41a1944635541a789a682eb255c0d081750409280e131871510bd0cb63fa800304790bde19682f688d7287c3ae869f08d5280611a8906826f04dc5e549b38b9626cc17449ff8d4e117a4fecc85174222f41a884ef0b8e286c50f85cb052a0ba237ccdc306b10a5614a85488187030c40d4515903a35820eac1d50a2911ae50f86070df211aa4fdc63705351a5e34c869703f51b865e584fb1791060e0c186e09373098c0f549b7901a26da149c187052629644dc480b8eae202c50e49f18f3618da1a2c61303410c46188834493db1e641aa49eb939e36ca36cc8130b1511ae2358aa90db127a654984ae93cf0b7440d49df81d60d424eacd61139f35dc48d49cd9b4e17923c6c96307ed05f60be878c934b131c04581ee82772f2c09d8bc8929b13644a6421f91d6087a4b3c79d06a924e602c806e926f31c463c85c5134924d611387e491cf31c4198890712421eb211fc8e704621df211acc9b193a08fc11a41af835e3122469c8d31c6117fe2ff859c90130714067461d816e1adc404456d8022003c2b643338c3a0cca163c2c70665187e30e861e88530b1c30f432d88520cb2188c429062118a649a8628925324d46d0491b926a367a169c2d312710a8615089388ac332fc2b0490398aa24da3e3c90314450f4e23b83d28ddf259c51346118eae246a0d9c1d1036512d625a8a2687bf288c1f887c70679) (q (ReplayFast.packedGroup 6 0x10845118585040a2264536437586ea28740608a1b0f9e27e4418442b891213ba1bac24b006210ac23c8a27049a184c1ba44ef85da1172215ca1d049600c404481f9049a1f3c0608a23018a1d743098a1b1536226416b862d14da124436582050cf610d44f989f70b0a1a1437a86d708561c2440a88a70765043e10286e70b0a1bd2062c5010d9e2a1a044c1f900620854707824d04961cc435a869f0d661ac45138e6718e2182c06286e50112031435a8a270d3e00c41258243144a13d423c408994362e8450e88bd01b6035c2fa8dcf054231f45128d930c2e116423c84c70dae21ec6d3820b040220540a386d3149e16bc5118d55029230940448d41153a039451589b31772187c31284870c7620341ba85490f0624dc2b087e9021e246c6d98dc70b3238ec2e1437592c21e64277837489eb08044d240c5944a1ad451381f900620854707824d049603145118a1d018213d416f84e489eb1acc34f86b50dae189c40a87310d62286c2d78d411536288c6c98bb91b4e373c6388e670e5a1c942848e1f0c1617d41508c7d0c2e38ec16b889905be12442478c25151a30dc4c58109136615f430988050b12158430f83550fd21e644fe829c83f307e450d80c1143913be24882d6890314fc3244459944e138c23c42ab89aa1202154c2ab055107e65118031049a140423e847b14d5052e0a581f8806300c450e44158d2a0ff21dec1fb09ee2a62029cdbb074636f2018ce3b00622abc638860b11e2085412582490486030406d80d701a6286c5d08dcf0a36211445e8a271cca17d44fc879f1022014c51b88530542287c6438a251b261afc2648c7d09d6324c2d78617195235045118d550c3e0f1c1a7848f11be2a343128c250e42121c2b087e91ac235dc48d89b71b3606846a485cb0b8e105450f857d077a23ec2774415914211640838bb917921e0a184ca250116131c53b4177936a165a087ca231aaa03943a540e98826204a018c031144e107420d8813143900c64fc803080a7289c35e8a36806300c406d8a1c806323c43e784f50ece2abc638860b186e0b4c63e8617018a17d461f8a5d1366350430f8dcf082a38ec47882150496090c40883c7006228745578c710c1630dc1698c7d0c2e03142fa8c3f14ba26cc6a0861f11e2105430a8a23069e355431280530f9e0f1c40889d71b9e38ec10a824b0486035c06988130a3601d47328a370f3e214c5128d930e4a1cb438d8a1f190e13244d889b5090e13ac39085610fd235846bb891b136e366c0d08d490b96171c4c5847b11be14340218491110622843d9867b12ba0c8c3f68177071100c601884a31cca1e7c4298a251b26287c64384c909d62aac3908a231aaa03a41eb8561069e189450d87e9090e2ee46b08d77123626dc6cd81a11a92172c2e3898b0e1e11ec46f804309220014495854880630f1c4eb8aaf18e230dc1698c7d018a17d461f8a5d136631e46e784151c3e38ec10a85090c16185c4788e0f0496092450e80c101ae034c5d0851b1cca1e7c6c98a1f190e084c1068c8f0062086c08781030222369c5118d5506ca2f245dc834f0eee1c3c184860915391d9e513841b083a204c50e44f5943a030406b80d31436146c4628a27146e13d44088766955713ac638860b186e0b4c63e86170bea30fc52e89b31a82187c511834f1aaa18944088e650f3e214c5128d93190e132424387210ac21fa46b08d77123626dc6cd81a11a92172c2e3898b08f614345554415882a104c4098a1c9557010c45087b2926724cc559892e9157352455548a991562b5c4544aaf955e1aac513841d0836204c50e46558c021952558c48f0e992abe557841d0836204c50e4aaf91e228da2e4c5c909d6172a555c1a11b350ef610d83bc90d321a46de48a1868e0d3401b4215842a034c50e4215842a287406b840a86e7054445042159556288c16f41f18c060a7a028c1f1042a18541b98050809f013c1c84065924a0192265c473091e11a21ecca2509960ea41c84323864e0f641918541074e1682555c24d10552aa629f864a8863130c15d896508612a9e318845c89430b7c25043cb88e60f2a3b2cabd0c910b06010802314460b7c1b282c10912225a0c4c18905ce1d92509c5bf028614b2223c4471c3d206e2398a12813f289c475809e82e725f40b947f38a7e1da2348c3770782206a31ac0ad09ee18d233cc6830a8a19e2123c7f30d22091a552c05d144512ce51389e313c212cc0e88a1e95470bc422e4aa1837a141254fc81114a9169613685a4953b162400186ec84a70a2c3ae82529537278c4ed847895331ffc3c44a6f840a1b9c38381c51349298650f84210b0a278430981710212081434a879912b505d650f89e102e9253e045887088b7289c14c845a86e712444a742b9883a0dca147c2b9051e0e423f6c3c10fd926de7078db50c8229844db481b81b6206a52ac9d710a62b042c84a5388fe27364e68dc48c6b18d434e42598eae1cbc12c49e9944e27a425840e9974603a45d04a4f8496090c0f749fb8d3227ea319c6330c95191e13186469473105422e49e586d60f124e4c9c9144d05160b281450b711c76275871d143d242616f89088087143402142d385a6312415082a3184a29bc62544e9943e279427448b3949e288a152c8b305d1062e057818a84770b7411d4099837a02620d2c2a50349) (ReplayFast.packedGroup 6 0xe7440889f901da101c4eb814d016e1e6c38f81290fba223c0bd816f07ee1a0c0bc8717144a1ee40cf843082f324543dd414d83f6183c148411d944603b44eb8a1f0b66272c1ce83ed0b0a184c203811d0f3217342db817b08e60b4208ec62d02fe288c05a85b3073a1ad42038a25023a053405b818b0c06212a0a6c5b30fca188c17988050fc902d62d982f305e202d449a411d8c2618b4156875d0cf6124440d40ed8b6216cc40889f9023a03b43cd8580823b109449187ba81fb0d4451140ed8b6216cc40889f9057a288c0bf87cf08e60b7c1d3834d068e03b41f8811d12461eea076ca1d01da288c15e82df08e618b440885ad02fe1f3c0c08881063e00ec07e82bd08e60c7c1478927095503f6540879d0f361f9411385ec81db288c15e82df08e60e9c1a3834d080e20442d985ad0b6227e43e78605038e1aac35a8425143e05e426285131476285c2838aa103c203b406183c9029a129407e835e823b28740e386ab0d6a109450f8001098a144c51d8a17154203b40a682970239181649187ba8bdb07dc45888348957247c448428f944a130c13b873f0c0a17b41478393004e12ac30d42cb8116131c3d6412385960fc409147ad83921f1234bca0d0f5903be15d80ee82ff05fc512417b85e61f940bd8491103505fe50e81d5001a004c1b387cf0d2e026c1f6403f82fe09c40a781ff06fa00fa2b4c131026a15a42a448a1944e1f6e1b386d682b7287406087da829305240ad841d028d02d605b84050169224602380450c95116622c8a26910f364c2f389cc90d303043b54861943614fc0a9484b877e21ca3abc7570b5a093a418c4c70b9f104425b4493927635542e740c38792030a1f7c3ef09260bba402c00103251dee3bd8a248ceb28941eb86748fdf233c53b4765832e1392366c1910d9917463b2864e8ae7286c04583d704ca1742265c2df0322132a1faca1b0ae60fd23efc9db0f7f107c2c847b383aa146a3cfc48f14ca0d9c512470784ee1cfc12a46e981a61472306c9e313ae11e21dfc60d077d165623e847b0ea21ba22bdc7070442287a273c28309120fbc273857a887b0b7c45d420d887a083221bc4370b29116620884588f1f35545118625069d165621d859488df1214237477b87ae0c2201fc03f0201149638a85248ecf0494452475f8fde040224ec18709391d6635384608e970a642a14725986e15f40f3472193662682326ca4b0c991c3e4be82d08dcb205451284c709611b4e00c8021006d1ace612813e8d131c3c2e3464188a21f7a31cc4ff0fb9188e3cd85b6845b08b437645519772287450d876d0aa1188629987a28c0f21a46dd45f1944a0dc434445cb8c4235546b0439593c227b4087435180c2123c2ca41db917a0d42050cc9b046a076c1c980a10729118e23d84628b871e3c4b089328b2f04c409a89a30a91079e61f899483cb0fac51141d383ce074c0f28a32884323c420887dc87c3124455341ef811607bc4d288d0853b23ac51b40938eba18e2015c02b06fa024c1c84285946225941f04279830e036c48c8887143d093613c82851461092e24888de8493324c6544243826a231a10ac607112107e6387897e8343289c0e8845883373504185414b8a361b3a09fcc7109d6153a081c2df11bd031624782df11b9022616f88de80a30f544304031849a00c40288a23018901460288a1b01822872028c051186e0b4c0448c87143e07e40188215049a092c1218a1d01b6035c45e85f5187e297463f87a5020611645124103944e22f461b85f5187e2974169800b18fe185c51284791b4e142470f8dcf1cce38ec7078d930206288c30087411b4e30dc169800b117a17d461f8a5d18fe185c71d8e0f11320d3c4258a6d131635042c4813f0c3e15843f48623090e18ec40685c30b32371c6d9891b1aee35546b0410398e21c8427584c710f615840a5833314da262c3a285890b8e172c40e829d1a8225e429f87e3150607aa053c4211449019e3cc819d03360b32028c9f90b2e0144018824d05ae1224511405190222e8450d805101b62872028cc3705a600c43e783c7117e15f461282a3187e265463f80890f4a321c45e898b027e158450f800b0c2e0ccc2f886cb0d5613ac63885c70b962074511834f0c4635546b08d770c52093416b848d0d7a1afc4eb821511d607e4536858908be11dc2368e3b1c1e092c12482431b9e16bc6a08d49034224a431e880d0c8226a450e8bb901a6153c5e481310a9204d409b8103020e00143cc851300ce029c02846419c3e142432b8e0f1b3a36d46e385990fd6389451045f193ae085447585091c3e07e401887cf078e22fc53685891c7602246438a1f1c1e1c943ac875f070228746c980db1b9e204452187bd18e226d427585c71b4e24142e582050aca16bc6a085008b2f030450e4555873e0ad41c8452d94aa289a280cd55103a3584310877b090e246c6d98641101a195c6e385990fd638947198555093e0c4422b854b1c623884709847f1b8622ac6d744f5884a1592210c811102a1b5a1bac7bf143d02265128a2301121224018824d05ad0226210824b00620dd454d808903f209343098a230eba2b6c476852d1426161c16b84ef8922123c4a887990c6e17c2210c031049a108424882d68843092c0188a9b0842184c4ab4421943a030450d896106ea00c404481f90eba))) (q (ReplayFast.packedGroup 6 0x399418e48339cce19a240bce670be5200e733831c861f023c18747b393f2289a3cfc8f11065188e31181fa851f1cfc14746d38da6289a0b9c47302e51b6e2d386da8c87190c51242a590220a920a4c1c90291102e1e4840a852316cc148413d8c6204f2399c80314450f261df83c880ef0db403b47278afa28a20dac1b5132918f6243863c8d370d1c52845bb9446031450e819114461a6c4f0869f098228941eb86010e7e0b7c247888f144e0b5c47f84a10f3e23c420d87b30a3616ec040881712c2044c30982990e4e1ccc42048dd8b0e213240bc81712611a6e4478a27091e289450f87b305be11722d2c6bb1151134634d86c080b7016c0c4447188e213441edc3db0b4923465d18a0a8447088c1b245dd979617745e443218a820c82467cc9d0af6326a072c02300420392463c0190036039245eca1905c5052e0ec814a8b77287c34f85850df616ea25bc4db096d159e3ff856703f522ee4b987de9157124c6cd4697987e1a5a452c49903f521be3558a268fd3321c3f48a1e8dcf1b9c43747b389821eca140c2810062096a447c6ab13f2290a445c5c50aea284204ac09503fd17164c385c4910f150420148819b26273a437c53b0409209e4c6855085670bac15948179266132441341cd8f36073440b44c3944a0f5c04084c290071454401486b9b760eac6de45539a92154a3f4c9870fd121464c3897289db1bf44ac415982b213b22a9c4c50aa5152e1a789d486031044180445788ae38ec2a54469870611a2425c8ef097d130e51282bb09860e4a423c031196120ce208895486d70dac1e089e6903b12344234805943e321c27589aa9007273c1a747f389d6200a3f4cc8f0fbf13ac46a47c598e21aa223fc88708fd1efe4bc8877055a28f410246438116190a3dec1e118e226ca256cd49095902de05980af0d3202da3ddc1d90f4d07360e688508ab7352c2ad44bd83aa1e9a213c9d9084d01ce26c84bd0b9d01b6039806c8f73287c4a288e48f5b0d3c51140e581ca288a3c4c57d13be15e23c1c21d14c5154e2a98d551ab91d661f489068e5311cc4808321030226b2390c49108cd1c5e0c3826304b519be13b873f04a10ffe1ff848905be2a5a2ddc5bb0cde28b21dfc3bf132a240c44581da8dcb136c270877c8da727643df46a992e6235425286a389d6172234bc9950ef203aa33dc5790ef20fa232ac4f702dd172e51185cb11d623c416f8a2714461d9422e81951142289231ac03104b518a634186a30f4514ae51182f10a5607da2d4c5a910de21ac102461b89c606f441846058ea21fca2fac5370ed117b60ed85788b971224511459d8af616722e4cc850af1171e23d89fe8b8b287c64384eb191e2842075c0eb132a240c44589de8b6f05f4392459b984a15f450445818afa261a0bfc60b02fd064e21284310c2e07840c94561884a10c430b87a5032513be24484ee836b05f40da45539af2246a2a8cd79125114766bc86288a0320742e544c5903a358a259c7e90b9512b63f48d628957329c2b044a5994e25b224ecc9319550b4e1698c7c88930b4c63f400b85a6002a150c2a118f910c61508c7e884b0a84005440b8f0617121f4c7830b8d0f263c18c7a877f22f42a943a7917a17d2075c0eb0aa50d7e23e849108cd06960d285c885bb0b7434843518fbe289a152c6e5144d062e0d282a4816f02dc0c5418d93f220ca0a4c18d02910c7e31583be81870b7406142f39522289a15ec01f0da50a7614e8a26852f275c2594259838e0962148c0af0c69053654f8a2681ab03540a6428f8c5a0ab432a426b8f6a203c3c441b391d629620bfc61702fd067e135849c83272684163417f8e420b1a0bec0eb0be905ee50f8c8709d60922049ca1d02f605f415182a1033e05f415182a1001606cc049817f02fa0a8c1508bb901d628ac0c98c7f0c3e157c63d8a15131506ce6388c7d0c2e187c4d988bd1455067e50f8c87033e13ac30f8ca9192631f463f8c710366285439241e1943e32142ba8248810f049404381008367289c35589f91485024e0bd8a2713f21cfc34f8093089e0fa44fc86b513b21f9404c88f70b2105fe0bd869f02fe289c4fc875d144a143c354417f82fa0a8c150817f177203aa0bfca2b0326187c0bf81b3190905ee0be82a3054232c4214819302f628ac0758a41176d05f645e85f50542002c0be81e11446031461241e18e4a31fc30b861f0f4a05fc2af8c8518f607844fc88330aa107865138c25036628720cfcc87143e002c27586188327002c63f861682ff31fc649872882fb22f42fa82a100163094658842902f6185c63f8725036e09ac0be417b990a287c00586190c2e15d46388c7c82f30cc434b416f918a16b4454414d86da1472077ca8f01de102a094c47b0eb103b6009859a813302642d68a1a8133288c16f80991c1e1cbc4fc8a25144628744f28dcf1b2603b46a08a4318e222f42fa82a118fa2ee42d68ba30eda06d452e89b301ea30943c189370ac2182c30b861f1b4e1ef442185b502521324284817f023a15f43f280011c76064c61b82a5038a0994256806b0dda07fc28082c11c3d03b640880ed0e5e0e02094ca2302fe146c50e805d0ad903b63f2879b09a502d63d180f906fd02660bf8a2301da02d404c411d8c1e0a4204cc129023a101c511817f0892026445887a6825311cc31685b30b62) (q (ReplayFast.packedGroup 6 0x18244b1867f0bfd294e0db81870b16291a31ac813005d0ac613181870c6a0ac2528c13d0c5e0e7218fc31f073928f63cd82228df31be451e48198a3a20344ba84bb09811abe51386af1032164a507c23f0aa6283a3e8ca6d0eea18c44b6421592c608520ccc69514361d4416f89bd11d613443e88831033129361b38a4c949f14742714a4b880e20aa231c2df0912118a523c263030e217a51ec32b098324443f584c08bf72e8450d88d5046a0e6c2fd4a3b8eb61aea51cc97501ca241a47bc4871b5e1c4c40687ab0df2197c47b45f3867613064be85f3098123de28488f68def1bdc3ad879490771d0441d4a33935e199431f8a3305ed28de6d78a36905b005c4164a378f560d6c51b48f7867623da51bc9af0cca18fc1888a33863a28be284897c91ef18fc4be88f6945714247184a218afa172250bc8f111d61b5a507c71309c5283650d88bf09521dd2505c91112f9002e4ff800a94130b4c00549ff84521122463c697089120a6029886b1051172642882358fbe172425240e581ca231c11e40dd846a03724fec443112d27b66d38358939b23b44e64359917623b46d783588013236c00449d9990e287c2758424881b15940fd42238dfa2a2a0d5c40d05c20d9c0d54161943e0d940b08223042527562ad88aa93a3355407d44d188ce2a9c50c84d0939b364c4ba498d855a2a2410244e38b320d6c32b866909c60c422aece310ab914766d3851c931721443514727874e06d421886170792187c4d084b3090e1c9c2a944e3922225f440142ab98e2138c3544169838a05a2139c3d504e60aaa114c3a7045216ea34bc5b702fa1a5a24fce35093d261e71a8a2e8abb38d42ae45f39c6617ca40bce33102d25f67198a2e9067385471045eb9c2617aa262cd4b098919a671d88328c7f38ec33445ef9c7617ba31dca0f0c7d147628e863e890f121c31f455f941e18ea1e4c3c90abd15464c3855e8927124c2a849518926367245dc98d1b392276478845e85930b245114295852a2872271c4e31175043e34f810e8b1706dc2c541ad89c606b228bc50511390ade15b8516906312244c546db92a2289a33dc67b0d11160635786da89c706d42c04169943e0a0c271883110ee22c43d3885f12da05a44e240e78b56039a253c1950f4e204c07640e78a66129c073487786e21ba22fdc5690f5d163e51389b113a2163a190ca1b0ea218042918605045a16241a688770bf625f419042d9856a0b624dfca270d4a299a1bac375148d105e1578416836b06d42dd405b81ae016a4dbc54107f1118e422846292df2ee4205419983320812417c959186d1f1651388eb105d13be248848f140d06b63e281ad0d5105c650f89e114261244247810902e21a5427749339b4e36f44b74563944e158c2c84351815a0d42127c91b049e03a422e456395ba158a20bc369082d101620281fa873b0e7449949ad90aa093a4d5c3c9191d06ce51389bd0365268e6c985e6860b287c2c286fb0609043e4f086130eba043a25dc8ed0b3112de25d84b6932b122470f45e78bce294a476c9bf11d91cde3cd83548af715ec39b458b84c600c42c5498b892224aa4b9c41b083a25ca202c41f080a15924bfcc250afa239a45ac6e3116a24da4b9c7a712db204c37942d58fea0b524b4c2770e8a217a4acc8130ed525561bb83c10771254635f88190b21090e0ed8c71077e31e46478242924f097449346a998e230941df8c7904fe1aa24a2c19109411aa6638857d0d51090e2bc82428ef331c45dc80eb18f2323c50e8ba10ef223542528005047a04d41f4477981d631e45d08a1b191e235425288cf0ef12506137884c8997101c2654243977228745d08a1b1386090c17445df943e321c27585ed138515be4c781b700850ade23982df056e0d1c19344f197962f242a485df09e102b605780ad0b5615ba0d7cc710b7631e46428c8f035e287a3cbc5ab0b4e1e5c499c93303f524ee0c68c86923309dc48c49378c5a18c422547978b5624da0a2ca1f028a1e5a06ac1b701aa1e9c4a049378b4e0e7249ac94b0f5906be25281af0bd924ce3cd8426925306dc14182b0924f099c3be49239aaa23e21b5c0db06d517b661b85ec852b31c45d081db0af20a5450d41af98e22e842dd8c79190a323c61b81af143512ae6388ba10b7631e464783a7054226cc50d8a110956090c34446a394221a8c25545ed984a15f42f6491f8c4207ea48dc195147103860cb80e1089506be0d787af11aa090e2ee82428e0b27bc4fa8a32852b0a54066870492330dcc01b44ed91d613b2482c36f06e21e9a47dce1511f5019615d80648307098c0db82830306204c12a49039026112a46ec1350bba08b245dc1af0afa22ea469c5090fd51de62a483e88bc317c41c144f18bc213c2382cc71120e090c0bc41af990a323c50f88d5035e1aa22ddc3a70e49083621c820c89830c7418843a593b62372114c779077d088e1148222871f25a411688d283b30644180414b8b76288c50e80c10e0a0764143838f05e213040a542d985b20e7e1cf83a514611de63bc81e6836b03ac3bc81b491ef0c74188465f9c2623da19dc33b0cbd23ee19d8e268fd71fac32f48f78fd6389a476cdb51b9118fe6d9863e8c3336cc6e44425884a1862305c60b0c31185e21286168017002c30b48418c16185a334ce650cd117ce73285f2863b) (ReplayFast.packedGroup 6 0x18ea15cc48d12f50ace61b8496847717bc2f5823a8297154c07d871312ea16646d7814a854f0b5c23082e70a35052e3d5814a84c326bc3a1833b04c100264fb800882970d6c4d7833b02950a6640685990cae24440a5c669029509b64d7826c839f17bc0e7428f8f5609b64be87430bde08ea130c97d093e08ee71881cf88ae0c420a5c97d10060c42003c27d000d030e4c0834f12e9002e0e78a27143a002a03bca05144d002e0058a2305da01dc0a580c3096a08ec15c8195085606e41ca8808839f28740058a23102201dc17688eb137e279451241ab8216040203bca1f143a288c00582ed144a0f1403b83690f4e16320b9c7ad1399048e1bb83c4810311b424184668017002c4478081144a0a9c3008a2305be002c40889d70246287c3528613060a23ac10a8a4313de27d40b9800108360abc45882db058a208c2138953040a0ab44c183e106be257c37b864f074a14bc33841738016048c50f86a5029628940408a23054e113c50e89d7060a05cc25a80c10c26180416f82990356073c04d8855077506ae14c814b0a361e9c52f87fd0cde06e41fc8793051603e41fd4173896a184c4eb82df05760ffc2038a5b105606541b38173058a0d520b9c40708e612a40d88225073a19dc3fd41238016275c4088081144a0a9c3008a2305be0f5c0e88123137a23ac50e80c1096a075437986450506098428d8631032a1e9c13b826d06ce0abc34682c5096e06ac23384d1117a05cc20186fd11221f5c1f88325051e0bbc3be41ab890a123419b833511e9048e15381d10016275c4088a2305be289415d8471080e23844158485091a065c0ca83670972287406081d505060acc3d881ab058a0cdc09142a783660a9a0ebc8f901f6075a153ca1f14822872120c5390b29075e41389cd0a3a29520cfc9710d0a193a040c08101822872040c00b0102067c0d98a1e816b23ec4198665130e17bc1888a2b08ad02060c382a703ad002e512800b143a02d45118a2705b603041eb841105be1224261862d05a213945428a1908f211dc236873f0c020904040889109be13643d88100816b287405a8a25144612d425eca2703aa146c0e88a3f002e21ea1cac62d0d3e1d7410a8394896b01742b6446b944e101c41584b506de1e9a05aca2305be289c0a58a250016287c23589cb0ee61a7c3ae861313c21614224862d0e7e02d41ca890d0f32208c2108699037208240ca88a0892f30943c443958c260e5205ac205055a02d222dc71309c5112650f875d0c26278451182df1132092c478835513e205d2193c5850b7109366438a1f037e1f7a0c9c1270499002e0058d410126052c5138193083610745128327143e0acc5db85b7186e231c3d280cb033e15f461289df190e06fc44584b319621fa42568411080e142470f8e0f1b9e288c1a789471aaa03ea193ca270326289420d841d064e0acc50e4327943a32140058d410126288c1a7814b144e064c20d841d0822101c6aa86250aea142470f80cb1c1e32c46e78c370e9630941518725089207844d088f9128e2ee42cf80fa856712f44b6428f85be07441eb80c103aa0a0c3c382610de61c1c13686e50c621e9c1578327064a011c201424d80820d3449c4193943a116c512413b8a1225f2005ca25144e064c511800b0836107409d87a703aa287209dca2703a221e2005c14b144a0b7c1478da71c1e15f46588dcf186e2264612860505462e8c39289ff03b615444d0800b144e074423c82070ffa065c0ca88a08017321c3f4800b032e0654450400b9962002c1638501144e22646128a2503a211e426d84e1069e0b7c3b48d9305ae117c3fe848508ee0a0c126813b176e08fc2ab84e3098a27aa147ca27080e12d41b783710f4e20aa0c9ca230326288c16f8a1f144a289c23984070566184c39084971055064e4bc8a25144e064c16d85cb0b860a3a0c9c9791c1e289c658819311e2106c2e1828e8327387c284834f143e15d4642814b0afa373c61b8899184a0a8c39289ff03b61ef40c9896b134223542808d550eb614544c08946851f287c10a85f5051e2874261c2990f7602fa24bca25144e0aec0cb819506ce130c24b883513c6259a159ca27080e0acc3b8474b830a1d2a507c9df0b911bde50f86a511b21bdc1c442f7939a252c2cc8951122225f44d182f6928f209c4e68a4e8eb715f450e8bb90eda1d6a468ca2704ca1b5c0e28a588ed3289c20881a085ef1d0c2f78e3108ae0bda37cca2703a21162271ce1f0a12138a2a1c1c70e62150a1cac1090729167e65886f88283167c0a0884e8eb7321450f8c37184a181446846a1943e16141828855128d19de34186790a8a19da25dc55b13aa147425d465389122a8a29ec53d0ca50a3e4bc8205055a14f4147875b018228722faca1f0b0a037c05c861304d627840878a1d10aa0c140608763038e1a8438385f48eb725e430085430ed2193c318866e8df323540e28543037d12ee25d86f8885f1d6c217486b8966283a22dc45b144d0936029886b04992966482825088b71bc40e28197032a21ea159ca27032e06541b382b308b506fe2db8c37184a15f44ef896a8297052c0df8a1e94ab166437cc80d0981052e0a58a548c33186437c44938ab6124a0dfc14b144e26f440887c5037e0bca3e2ca27137a1f124dfca2713b626fa52aca2713b6204447589be8bff))))) (q (q (q (ReplayFast.packedGroup 6 0x108436784af037e0dc41b78da711aa2a1411f85530912116a09ec695029a021416f89d711d626f452186c10d861bfc09e4133829a01740e2845910ee0a0c34a82df026610640d980d70d82146c36a860d027b17fc2c1405f88b2138a02eca2500ba037c05c80d100be28740878a53143d017e02e80df017203440878a1f111e1be46c9805d07ea35041d38c25077e10c430b80b901a2037c08787a50c3e15f450d8741006218b450e814d143e21dc09e814d05be123c0d386cf0322106c230888700bd04f661b81db0b8a12cc1b58dcf0b120b7c1a7888f00ee383c6d3823f09c61c4c49189ce826f273c4ba829880bb017423d8a1b0b5a1d04042814d05be10f409b805d14a6287209bca1f0ee6272c30989e10e721a7c3ae883b0b7e226c09e879b06a5017651280850c5a286c3a085ad0e72287c0a6805d03a2183450e8877026e00c40a6860114361d0416f81a7033e064420d8ab1136e017a09bcc3706d6373c300852305be223c36b845900ee1bbc1b78e0f0f4e2a1422f8a5f059e1e2c2c181370d310176042862d14361d042d68739143e2874141814d10ee0744300852305be23c420d841d0822146c3d3805d0ff21b6444786950a820fe420188ff028612444f183fd0c2a27120cfc2df0d990216042814d143a0a4c50e8085029a031421e82df0e621cd439588bf0496294c4788174833322e40a941659436160c3ee867f0f36247a042c085143904ce2638601038a286c3a88631032e065429183670dd61a5441b89e30fba08942c1879b0c1219fc2ff86210d860a6a042ca2514361814042860103461d440a6819f08fa0fe42a085330a72055c09989e30dd6035c0174133829a0714099841b083a204c017851b10ee03b450f809b0c261dcc4d6413385be053427280a708ba1b5c0dc883106de160c1158165044e06940a686d706de05940e286ef050606c40f188390332051c1f383cf056a0de40ae813303fd06c60e2825b0062265a0d2c223143e184c24c8566833f053426380850c02068c0e28a1b0ea2050c4f1829713a627844ee8acf0dd60a9420d841d143e00340cb80d7005e0a0c36c896d0fa20a9c2a0893703be27144f98491033e1e8c10886150406229c04d879f10ce0eca0ccc48d05be20e449383cf0649059631a88a082af065c22a81950fb5050e0a682df0dfe286c3a880c908be118420d841d092220c40a183a7184a0efc218857d091e30dc0ed8551029a107420d881309220b7c03b8e0f06d6373c50d86051a82142406f854902ca25b41ca8c870b8a055a0b2ca1f0c260e5435041438b061dd43e8862b0c5e287c309856b1149032670f82df029a01dc707836b1b9e131c50d86051a8215f428481c517420e9c61283bf0862185c1a78191032e065461b83671142076c41b841b0aa221dc253861f143e321404d85750c2608544b58bb90ee6208c6aa8549142232c431288f9145203ec4a34077880e292c4828076810b28940a681a3132226744cf89ef010a287450d875103461804302844f0362275c0a682df0dfe050c06480d1042a20c40cc8a1f08c2106c43b87a68287053416f86ff089e286c302899f13ae18040d18751028627bc4fa89f9133a275c16f8a1b10ee06cc31881650a46088a0b2c2df0dfe286c0cb81950f4e146c1b382af0d1a0b140d284668287287c18286130ad6208c528893e810b113c4eb860114361d4423e86c107f225744af85330a721a5429d871102ca050c1c48581010906ce22f86f301ae146a0d8c14d13de27d44cf899d1322275c16f8a1b080e11cc525881b0cda0d8c52d8a0d032e0654418836703620d1437341b1943e088c0d88877143906c616f8a4b032a065c336881b08e6101c50d81b1106a0b140d2c32f0fba13fc19141a3829a071450d875105be23c44cd86cf186e289430086d70c4e0dc41b78dcf150a1e9c415845f14be383c1fc85330d3215ac50f86ef143a04de61281db0afa0efc1d384310aa2286c2b585c5190e287c3028d410a1211dc2468485026e055e5d083a7077e10c40ed85510c2e187c25984891c3e0d3c5dc81a5095a251c6aa80fa829b289c47581570299063e279839082af287418f81b3143e0e943e28a2713ae23ac4de86af038e291c14186c70d861b1436489ef13ea204447589d7143617fc0ab86310dc6216c0ee875700021e6c409818f0fba13fc1c2838b0a7221fc1fb41578bfe1ab44f789f5102223ac4eb8a1b0a460c8450d85230bfe20444de88eb13ae13fc49689310b5225c40d181570baa174c17a41a3840a068c3c288a7123d0c861118385071614cc442887f0c4628f444a4223943626ec44f88930f36088c38f431f943a289c408831f11d614b218fca2708e60b7c3e286a5143e0a0c18f89370952034c47e431f97722e841d28a27128a16ec1d38cb10f8a1a942b08c3713fe1e944d081c7148e30940ed857d0fd214046438a1f07fe275c4cc890f0d860c7c6e78a251c3e369c16f834f1436181419085ff1a82152425685570abe35544d48981066a25444e68359146d0c7e1d28a27144a0ffc23982df14360f0406d89e706d20db406a81b10f4e287c104889d09ba15ac18f43a5944e1aac3e2428f92220a3a14cc51d11da0a6219ac98106690cde6aa8732866b209c1a742ef8abe0d3a173c7130b3224444be88030622205c32b880d069e) (ReplayFast.packedGroup 6 0x30c6c9407f8642275c40881c5143a0a0c1588877063e0b7c0728a810dfa23ac03f832f033a12440018111042e287443b8a3f096a0c8a10bca1b02c229b42898973150a22c4154407f90220c844eb82df01ca213404d81c5143a0a0c158887711d60d5427684270c2a0c5c00188e509fa128c154807f0f4e286c52f8969027f14e43e88a83028d03960ef831f18e22ee40be82a1038a287414182b1184a03ac4d9861701fa04f419983210f1e35543cc834f186e369c15c88771b9e15f470f81f10b1a23ac50d8ba10c22142410b8485106215240c58515049a35546128c710afa1e642a4818b0a2a0cc40be82a101d626cc30b83330f1e277c42888111b9e27e4536818d0afe16246438d411b260bbc09f80fb01ca26a445589cd06b2179c2f2835b0bae02d2126ccb110be239c4148981066a0bbc4e6859906b6195c5258e0f122225f40e78e310e861eac6d780c31b25085e50e887703e2163450e887703e21e7444b834d068e144c0e282830562044418f879b0f32204450d81610c220b5c4b9851b023a084610484f503f507c60cb81950f4e146c5264161855a058413b896910ca18c40f84161864a08144c68a6b12e62a9a088c211143103f619089d71022071450e828305620ae443b8a15032208542478061143623ac4b48ab104ce097416f80fd04ba099c26381c503760f7c3ee834906961b9449381a912ca0a141ee83a9109e0d9404d821681fb0c94197879d0f3209bc07e86e5068a0b7c030822b049a05840c68217022223321a2c205131a19ac495432f8f1a1f72192ca6d127a25cc5534323802e0bd2190ca250c360dc451188b105be10442448a84863f002c02e40c98bae0322184c5f70ca1032e12a87fd032a032a182c8b106110bde23b8050859f1d1455440c98cca032214bc5b30b621a6425f84d282c7071c35a816284f3203c1da40bb859e02ea010ca2713f2007e14b8a268033006400f80210059036606c81df144e0a7413c8a1c81b3288c1728263030e287442f80d903821a4451242f5944a0d9c3bd42cf891e288a0a1c143144d0a6e0e28a27038e06dc14d8562813b027432142a79362289a14dc9db143d0a664088a2682ab21cc20e8154852f20441794281832228cc2f98e1f0cbe122c1e58e0e84b70b7c511424d8456111437e4241944e286c475826b10220d420f0c6310c5a09420d3c1e1143902866aa851480eb004400a8075144e146c45f407593f2069c51282731b26237c2488017002a269c0468075083601746388ba1074e0a844eb824111d61e0450d8e0f030e32c4008892b143a294c5238a1f190a071c1a283b1144635542a48bb9099211bc348848d091e0d3c0d781b5095602846e786890a2a05fc3c789071302088a0d3ca25034e29a44fc8017002a061c0088001143a288c06083b70ec606942a18a1f0516108c27785870dc5069e4fc808b11e2106c046824d143e276c50e8a47034e1fba126c1870b1a2872120c40908e9088e4138e1f0a12206210ac19105021e42072c553139e03944e1421188361e9c3a6420b844215ec50f42038d2a0ab410286090b3901fe03f8a3e83e7001429041e38a5206c20f0c9690ee9077e5128a2306d628720eec4e50b050746513881f0d7e16420dfc2df08f615ba0d9c493097506c60ca800f002628d2034c06903e5069e0e384c90761069642286528347002c02e407180d201c20cfcd41069e024c312416981d630dc2be8a0e82cb03043b3407180e207a20a6c12b07a204020a1c9f910d104f6638817d054216dc4d98c37184a15f44ef898a8267109430b857518e20a82064c833130e28ac0e740a78d2a1f743cd863714361d140b24085880e272202fc5ad14350176511814d00ba017c1498a1c80bf017c50d8085029a287451282df00ee0ffc52d8a4b089e065c0ca89bb0f2e0d9c0008a1f0dd22a4a02fc05d010a1f4c0a68a1d144a2ee40e28e0f027a04cc02f8a1f0c2627842c286a1060a21540cb81950d4a032443d4085943a289450d8751029a021416f86050286101c15d807711c2292c05388eb137a290c0cb8195081e1b241b38a1f0e521ba419788348287289450e813d00ba32c45d083a70b3610c430b8a1b0c0a35042148509029a0dac6e784c71b26309416f8e0f0286034406f871d0b1215245dc83c91342017c50f8c850c26278437d8585135616f442a88d50d4a0324471837106de369c542899510d5050e5128a1d027a2ee409940c9829a0174478841b083a1044064890280bf01746588c251436034406f854917420e9c2cd843107922684512813d0b1218146a08509029a0dac6e78d930afa071404282df069e21dc4b986cf014e30dc6d38a290e4e154c40687130b32017c3f588eb137a103c6aa8c8702d203ec2ab8e1f05ed04f60a6860114361d4402e82df0eea14e434186310c56192412084e514be226c20d841d12da287c4f0856b14a2050a099ce0f00ba32c41d3859b0862185c50d86051a8210a40a68a2506d6373c2638d93038a0b7c34a813d033e053402e82830572289443b8e0f19620e9c2cd84310c2e286c3028d41085214241b58dcf1b2615f461281c505be116470f8da7026623c450b86cf08f20dbc61b8a850f4e25b40ed848510be07740a385511052082c4d0824d10d5067e50f8c8503c215d44f082151342162410284b30f32)) (q (ReplayFast.packedGroup 6 0x7140bf89a100be06044628d41096628745238c250bda1294256855317720a542ad89d50a3a23b42cc835b005e296c4d480731c1e179c70f8260805f01746388c37174227fc2dd89b30006287c50d81df031a32c44d0805f118a350464286dd038a187450e8a470bda12942568d930aa605fc2598c250afa2ee414a855b0a3a27544768dcf0b320d6c475861314460d3c4ed802f00be28740c08073144500be4118957125635544d485490bce00bc3b08a3a805f0f0c1fd839d0a8a0b5401740738912289416d8411038a131c16f87650dfe246c54283670be2173c17f89fc80bf287402e8c71186e2e844ff85bb1366000c50f8a1b03be063465889a102fe321436e81c5148e17b42528501184a204451284c71b9e14243098a2305be0d3c6c9857d1b4e01cc11286b90b0e0f0c2d38bb91aaa0c3c14a87331302030c24389cd0b320d6c03f849100be199c32e81110a7e0a7c26687a280e7369c02e8c71186e2e844ff85bb1366000c50f8a1b03be063465889a102fe321436e81c5148e17b42528501184a20446e788eb0a12184c51182df069e364c512861d0afa276c04081df0006287c6d3805d18e230dc4ff85bb1366286c0c68cb1134205fc64286dd038a291c2f684a50a0220446e788eb0a12184c51182df069e364c4ed82090c5e14cc2d58d550e66121c04b8983130a296c707880d016a12440e28a25098e0b7c50d841105b61c3c27286ff1292246c3d384a708ee0d9c40980830136173c03987e7109e213426f844310da0e8c1f887c70c9a09f453d40b59c3e208c32b80b512ee25e46a080fb12ea27346d7859904da1eac4d18607135215c448340b58a1201746388c37174227fc2dd89b3134205fc64286dd0bda12942808733090e203432b8a23143619cc32685490eaa1d3c30387130b3209b43d58daf01862ee44bf40979b2601746388c3713fe16ec4d98003143e286c0ef818d196226840bf8c850dba17b425285011aaa1ccc24385ab0a6618bc30e8c251022373c47585090c26288c16f834f0afa276c33c842f17720a544c080c3139a16641ad8097126a26a427b80ad0a6a22bc4f789f500c60fc446c877708a2066c37f83fc812f17942f3833b005e10441ff870f1c1e19cc32f858912fa175c11d4081877a07ec6a080010f36154c5dc8487052a156c4ea89cd0b320d6c02f839d12b61044387848909ca25744af8aa7094e10bc04d8279039a0e243828a7e80ff000c50f861307861d8450d85a710221ae42b28225038a23ac51182df144a276c03f8957084e1fec0f8853912d2168427f89ef12ee05da03fc2df08220b6c2448a8480bf35040e284c705be0d3c61b849114b635544d48e0f0bca179c3f5865f04da25f470f81cf08221d9404086ff123638c423b83670bd6173c2eb84df00a6237406e402f9c3e24ac52280b4805b018404d809706ca0f7c4a040038006289200dc8eb143629b435f80a68007288c50e8877098e0c7c0e2807f07e2000c1328a3f02b6253c20d88b105d60aa4016400380fe0c844eb8811038a287414182b110ee286c4758003083610744b9851b0f4e204c02f862d023a29b43a2802f11ae19fc12685830fba1e6c1084003864223ac16f8ba11436077c18f8c71177205f415081c5143a0a0c1588c2501d626cc30b80fd027a0ccc03f878f1aaa30dc4eb8da710ee373c275857d027e0c84475850905be0d3c5d08a1b03be0c7c6388bb902fa0a840e28a1d05060ac461280eb1366185c07e813d066601fc3c78d5511b630dc4eb8da7098e373c275857d1c3e000445882af05520b143ee89610b2e062c28a819d13020cd44e68599019215f427581df063e31c45dc81c5143a0a0c15880fd14360b7c45882a9064223ac4eb82af058a1f744b08597033a04f403f8d55184a30dc5d0818b0a2a258c00b850902fa0a8407589b30c2e0ccc3c783f11b4e21dc6e78e1f0922296c1af8e0f003602e4001851302c1006e102858904560bbc406865701ca006c1a688b281cb14241a78d551b9e387c4c08335139a1664488897d039e0e3c0728dae819314741ad8355084e195c30a860f190e26ec064800314da14e428987b919620b2445d89a3135e051c50d818111921aec1c984ff0e9e21d20a3c51702a2383c3a18e310aba073a09fc7a7037224ac0a38a1b038a0a0c15888770f4e25a416f81b914be0c9409f861511060d544b2879d1436071414182b110ee1e9c4b482df14be0ae4263831f000618a45368539064a1f4409f84a910be1214541815d08ee097416c851314e607fa0a3c5830b12037c2a4818b033a145419a82ef0e2616641ad822711d606e44958a1b0c2207144b48a5f174230dc4eb8811184a0c7c63884eb0afa160c06f8549031606740a382270372275c13385091c3e195c47581b91256297c0ef8dcf038a185409f8589042e36bc5258e0f051d099e39b80c8828f1f744ab879b0c2a08444a18147122e2a0c4c98533081908464b6821103ed089e113811d12d904fe50d8969027d03264b189611436077c6e78e1f040a162410b8daf0f5626bc13388c51b2626a406442679436099c4f78a9484cf286c4dd895f12ba236c1c484ff0e9e16843e18533088103262f280c8849b257c4ae8a1b11b6236434088a70d761c1454a42179aaa03920cecc25186e2e841988a1b120e153c49d8cb081cb) (q (ReplayFast.packedGroup 6 0x288c6aa80c50ede30dc2dd884705a626cc155834b134203d20bac0830a3608241de89cb14a628720b8c1df0106146c104841d0706106c09486a704d6021418f8a2504e6101c47880790a1e002426383d703020f3c50d88a90f961f343e48a2308de12340b8807903be2894287818111521f341eb8a1b019a10740418383083604a424888f10012183c1fe8175011e02ba0bac1df083a020c1c1841b025201e45128a23091a1a9c237831f0a1e060445483cf04d6021413984c7131226e410783c882e30ef43ff89cb0afe083c46c89890a2e023c30183cd0e7a24ba057c3cd0dbe149a041c26b144a0c7c16a841b083a02142638083131202bc4dc80b70d62287c0fa82b081eb1454399823a815f28940ef822500f2195407a8a1c80f301e420e80af05f20bec2f040af82ea092c512831f05aa01e447880cd04d6288c06284c70106106c20e8085131224ac0de80af03921d742f4820102e1072650f81f5056105d6511807908361a9c28d8209025212442478175143e162c50e41bd863e03341358225144a0b544f180790836107404284c70106262447880670c6e143c1de84f70a62081410581bd0eba184c1008326837b289418f82d500f209ac2638083083610740428989143e07d41584175819a09ac03c841b083a02144788a250a1e131c3ae861313c217a40b883a9063e1fdc2c3808f0dea08844c44171939618dc0ba408588f6071c0de81cb143e272c35383830eba184c31b846102e2288a03cc085039607241c18078810b2894263808506de0dc42e382df144503360e28a25098e06a41b88a2514460b6c24482df08222a1205cc0b901990f2e2e883cb0f4503364bc862d019a14f43df83cb8c0625321d4c31f037a131c3f183a913120824100811687931ed43db8a1f1396184c27c89fa878b06f414182b08787287c4e583a8876f1c641fc43b58bee0b3a1d9c9cd0f590ea62e683bc842f28fc0088216874f26bc3328a2f03fd0e9611f84870dda154c1cd88d487470bac03a439d9a82152a1cbc7250b6e0a8c5db8a4718490e561ad8322871f08fc389822686af30dc612813d05d21cca19ac687032504ee32f88d3027607fa101c31f18e232c41498a15055101661ab805907ce0f920d1c1a318e20cd20d6cc710cf606b407d8a390185038e07185fd0405043e0878a1e8717321450f8c370f7a092434981e68713288c1b283de870b154c31e43539b4e0d4a1c0c1670c950dfe1598906821f1d7430980d10b0a043c2dc870b0a090de614484df07dd0dae38983639c1e166419583239c3e383c284832286bf209c4e643538c7622021a8cd931b4e121a1a5ca1f190e1fca1a4ca1f190e15f42bc84eb13850d1636e8324866b30941df81db14410b2e28c8a9d111100fe51282cb06ce00fc0fb404f944a022c126850303de13240274331986e15f40f34325938615f42bc4271984a0a8c392857d186e076c42885de817b01141388a2505ea022c1eb82cb0ebd01e603a85c680e71554512403f839601e405e8083098e01cc01f41379b2604da191c657141607fa13ac9cf026e2062021c1b704ea010a063c0c7002a149217ac011002e0bd2133c2650016253a0ffc26703fe18fa190c2750add06fe00581be852b017414a431d84ca29ba001c00311a1090e02e824282cb09940b24215836e08520abc00302ad06b60d6828e835f01740d7431780ba12aa188c26510490a16478828483a31ecc0e8400784ca001a182c01510590bfe02e87788343104400181a085df002c3f042e78016208216cc00b0a3d0b561b880030d150b1619a8a228187030c51142b980161432099c13313b10aae0bf878e855330940b4428f986e1ebc155426784ce0c42142c49108cd09e63d380ce8017002c02e427580160172136c05d18e20e9c1504267863a000c401407f800601fa0b1c163144d09863828a26849b276c5134077800601da11dc00305cd052e001814a826f000c09b42278006138a10fc003128d085e00184bc8423000c23541ff800619a20f8c39d144d07862028a2683a722d4513411d823a289a0e7c003096107364088a268353000c4f4418d8702289a0bbc00310150586001887a82bb1874513415b87e6289a0a3c003106d04fe1e18a26822f000c37541118f2a289a07ec3ed144d03e62118a2681cb107c51340dd91e6289a064c6b7144d02d635c8a26813b23ac5134099936a289a04bc9f5144d02264f78a26810b000c25740818d7a289a03fc085144d00be04584c704ca21c40608a78800728740178a23091e0b7c001876b01a6035c28d86d0800701fc50d8003031a287a03fca15005d01ce04e839680bf151433e402f805e289418f808b098e000c50f861311d607140ef8265104201cc50e80c1111a078403f805e80e72874512831f005e21cc301808b098e208413281c50006287c30988eb1446276c41188110c3a030444681e1078601cc084868309220dfc2a280f903f61e6c044805f0fba193c485821e80ff23ac4088a1f13b61ad404c854d043e27e40048a610e1a1c0c4da898312920e2454081d3115901ce50f86130af6080c2c2840080bf28940018a1f13b60f5c1828265038a032c51182df04ea1bc414484a70352045c08a8776805f364c0018a1f0afa30dc6428a1b00ba077c51185bb13fe0b7c2848c711b9e26cc36e818d1962) (ReplayFast.packedGroup 6 0xb840cb81b902fe1404284834f038a373c512860d00de172c56d8e1f0d9e292c61b8e0f043e260440280350c26012a037c0570006065c50d88c5001e003451182e1038a01bc50d81c512d22872037c86103ba069c2548a1d06362a943fc4057804e32c40ef831f18e2309415182a10b3626cc4d084110afa000c0078011006e17240508e1f080e383c0cb850914460d3c6e78d55055628745dc813712b225b44c08c37143e321414a403d92f207142fb8056806f076c4178a1c8007077c18f8c71184a0a8c15080270afa32c46e780030a12166c4d9817f134200dc0c88c371446076c1a78851046a140450e8bb9007a101c208851b1c1e387c0508d55144a21dc50f8c85043e0a544c0403d832a07140b08a24806f000c50d8979038a00dc2fb8056806f00dc001826b143614fc4628979038a26ec01e84110a36089437183bd09ee069c50e869d12d2113443080e7082900f6013859b063e31c461282a3054232c45118d550556000c16f834f007a00dc0138cb103be0c7c6388c2505460a842cd89b3134214240e2857d1b9e13943678a4b1c3e30dc70781db10a208d40508a250c1a087c03380351301015e29f83f912d2287201ec037000609ac50d853f12f219cc31886e3044a288c28d883105ad00de0138cb103be0c7c6388c2505460a84001859b1366268450d850912f207142be8dcf11e2172c70f8a231aaa0aac1a782df0d9e30dc0ed8851046a02845128077022e18340b08e0f032a06e410f8981100a184c1aa8799006a233c33f85fd120e12042bc8277190a081c12b40359742286c612857d19620c7c2a48bb911cd000e512802704ca071418f8267134a00d408b80a90006045c0e28411087e05840ca82d6800700dc1dd80030156101c0aa815909d100de0608a1c806b0c7c13281c5134a045c0fa87fd0196065420d8160804f289426387e3038a009c4628a1b05ea00d401882e70ae6045c0fe81f501da1e9c42e4035819a00f40e280271186289426389790c5a1f641e58009116e10b44e980350ce602e450f83c3010a0e1c10285850e1228b2013c03d12f218b451284c7004e184c50f8035079614fc0598a1a806b289418f80cd0c26287c6d384eb18e200f461282a3054205ec643826b0c1e131c05c86090b12288c16f8d550c2e142470f8d930cb6196439282910dba07ec508822506661e3c2f681df09d6373c4e185150e6608ec1088e0e804f2894263803d0172009c06f803500f2278c0e7837113c2287c10b8a1c806b00f450d85ad015d009e03c89e1143e0c7c4f182a513a62894263803d144625e4316800901060014013803500f20994013800513c2287c18f8a23144a00f43f189790c5a131c0f5806b0c0600dc167865114360cd450e4035943616b429f82cf0fe20f2c30186850d0e145c10d821d0a260d9402b8a25006a045a02bc08f13e6045c27d805700dd023e0ef85ad159e05bc2bf87c1107e0b32041ca25063e131c01e80b90fc618b405b4027944a0c7c263800513c2287c3f182770e8a01ac50d803707ae00c40134079944a0c7c263803d01721f8c31680790f3202dc01e8a25098e02e403c879901062ab405780b3144a131c01e80b912f2287c1e1810f0eba14dc30183b71425020e3cc803d0c5a09ac5128083055a023c3cc879d055a08ac18f803d0c5a289404283c30922288c16f87e312f2131c50e8897068e0d34181830706ca144c1c985f100d607b41b782770c062aa451f8a1a811f038c0ef8a2504d6023c45487b7078603d4066803d03be289418f84c704d618b4041808f11521edc1e187cd07ae1a1c511897911de17dc1fe83f912be09dc3a388a70afe205450e819314f903d60fd8225042e2872071ca1b0b5a1d1443040b7840a1efc0718a488167287451281d5042d02be4bc862d14361d1429f81531319023e13587e50e5e212a041c97903be131c1e587cd0a7e22a450d87cf0fca011c288830880f328940ef84c7007a02e43f189790c5a033413583550922021404180af0f9a14fc4548a1b0f9e16d43f283d7008e08b442585f701ee1c8c3288663011e01e2057ca25019a00f41aa80850106124426380b912f218b433983cb0b12198c32e808f00f300f43168a25078625e450e887700f2085c3ff83b51435023e0ef831f18e200f461282a305420cc44d98c37019a369c51182df1aaa185c2be85091c3e364c6e78ad7177204f44ef833310a21e3c0478a1d078609ac512831f18e20d2443b85e9042e0a5c3658a1a811f1454399823b11c2383a042c03d12f218b451284c7052214dc33083ca810703341aa8a25098e00f405c897904d60f0c04189f3019a0d544c1803d12f218b41358009016623bc42585f70fba019c38c895f022618cc328873b0faa229c4338140810707ec3ff8225143a01e446c80830a7e286c17a8a3e8107124451182df13e618b400484c707961a04228842108ce055c22e407983be288c16f8a25007a1f8c4bc862d019a131c283832f10ae1f34142867306260c640c7403d807a288c16f88be807b01e40ef8a250a1e11ec066826b0012387c6c988f1080e106c20e8e0f010a020c28d8383025200f4248892b02e205d430783fd14461a6c05b808f0116286c462816f0f9a02ba05bc31f0a12131c4c489b9016e1ac450f821b153a144c0ef831f1b4e0e0c3538c711b9e)))) (q (q (ReplayFast.packedGroup 6 0x289a0a1c00302c5050600181d08043000c010413f8006090200fc003003d04e60018260826f000c111413580060a02098c003049904b600181428253000c0d9411d8006075a08bc0030c31044e0018a328223000c260410f8006163a084c0030ac5041e00181f0820b000c0a28a268207000c0e940ad800602b451340fd80061b6a07cc0030da503de001811c81eb000c0e640f180060bca076c0030539039e0018848813f000c04f40e580060632071c003092903760018852819b000c5038a268197000c46540c98006230451340bd800621f205cc00302b902de0018502816b000c0ad40b3800604fa057c003022102ae00180fc8153000c07c409d8006039204cc00301b9025e0018298812b000c064408f80060f8a044c0030169021600182a68107000c04e407f8006026203cc003076101de001859280df000c2c840578006025a01ec003011100de00187b2806b000c040402f800621ba014c2df00ba135c15d8473036e00a44848321131e24641fc4011943609dc13182ad0c5e1882007cbb900ba31c401780031436003c2ee8bcb143a2f24096869500ba31c4008800f143a00d45118003051a286c2ee8bcb179204b434a8135026202741c682df091e018404a834704de0b043ee40358006287402e8c710b6e1b74643884912510046612859b0afa1b744288c8713be212461b81b7051a064430988cd020a041c0088a22805f321436e85b70b3603145114011800602741c682df1106093c19c400f8006287402e8c711742102c0da8c250dba321c64288491251003646a88cf0bf5000e50e800d142a00340c88a23001a07640018d4100220d3c0ef831f18e209b4420802f02f6187c50f84eb190e003c36e8a11006e373c00680351c1e203425683230b320d7c6aa80fa806b101c2fc402f83be0c7c638826d108214245d08a1b001a00440018d411b9e27843098a231aaa0d3c16f848f018a003c07d8c2513662ac430f830114ca11743128e1f11e2106c347882312b2383c5368a6b026e1fd42a484ad12de2842006c011000635040ef831f18e2373c61b8a0905a6003451185bb069e0b7c4d9861f177200bc01a803d143e321418b8d55096612b407d882706a20ecc2cc835b14960c8a01ec0031a820044511834f03be0c7c6388c3714120b4c2dd89b30c3e2ee401e8037095a00d46e78057005e288c16f8a4a80af383c40683230b320d7c6aa80fa807b0c7c1e2813c806f12cc2568352806b00bc51182df09c900be511802f0912104416f8a2502ae119a017ce1f1772077c18f8c71186e28240018d4105a616ec4d9861f14460b7c1a785090022373c0c3813d096612b451280771c1e274410f400d801a309401e400d8022000c6a08d5501f6288c0cf831f18e230dc1698bb90b6e26cc4ef800d0afa214435184ad069e209c1a884b505be09940e28cb1144a364c01a89a5022e369c054803708220b042448379005d00de0ef8dcf0022000c6a080fb095a209c4ba88ed0b320d6c50f875d0c5a387c02b8509021220042c4814a801b2ee400680031a8200440ef831f18e230dc16985b7136626842568a23069e355407d8827012612cc6e781c504ca12d428d8037144612d428d81c5058212241bc8177005e289201bca250a3a00dc7078173044d015e52d8322805f12d40608265038a0b7c18f808b07ae099c4d28161005e148411983d30361003651181df063e072c009800d18e230dc1698bb90b6e26cc4d080031a82004425680930966373c1a78353144a131c1b381a900fe383c6aa880d01f6209c4e68599064501361ad83a68097286c5d08569051d00fe6388a1f190e13ac1a240118afa2ee450e81df144a00fc50d80110526061c529850f006200243238a1f13960a1c4f08613144606bc44c8103087a1124478849101e223a444184350b4900462be803f17420c7c51284c7038a2ee450e8c71184a012c008803101ae034c0b482ff0d52045c0a38a23032209ec6428bcb1792138426d836705be123c09c81e2809715f401f8ba10b36309450d8a25038a2ee450e831f18e2012c0ef831f18e22ee40be82a10c2e000c6a0857d007e2e842cd89b30c3e309450d8d93143a373c4f08613009a06443b58a6d03b2288c6aa834f05be132c55886cf0c4a383c53588f10b12208c2a487f508162844013863d138e089a026c1df063e31c45dc817d0542185c0018d410afa00fc5d0859b1366187c6128a1b1b26289450e8dcf186e288c09e824305d20b7c2598c8511ba068403b8da7004e383c1c7404b943e321c13884eb050621dc10a87a90e021b741928191126e288c12e877504fe123c5588bcb179229ac09681390ad2152434a850b02921e644f18859084211a201fca251772287418f8c7104ca28543b68203018200d4045826707ae30dc2db8a1f190a1b7401e8c250566062c4e18ba3193a1c742ac8a6d03e60c7201eca2507ae030418f82f5038a1c5c05e803f0216062201bc31f011601340b0403590ee085a013ca231aaa0e72008c0311961003e2dd80c50b35000e013800305262872001c027000600d40cb8011001e071443c40358006286c0cb803d0006286c0cb853f12f2071401a85fd07f225a450e4035804e32c40ef831f18e2309415182a10b3626cc4d0857d0006003c0088a1b006e172413589bb1aaa145402b800d1446) (q (ReplayFast.packedGroup 6 0x145409b84a11c1d012e0048cb1004230940ac8a1b1aaa025c0418147008601bc0c88a1d050e096413b804b1a8203ec02e8c7104da0efc4d989a10a2a288c1a78d93003e05fc280802d1b9e04dc707891500b2010c02e8c7104da00246588021184a0efc0bf8159136626842808d9314363554511834f012e020c0a3806f03222874143825904ee012c6a080fb1b9e007c28a802d026e383c492891d122a05ac0b683fd0cc60a7a02cc9bb0f361f72025ca1b0b4e16ac135853f12f20ef407983808087010c16f8a2280872874004876b01a6035c50d87d3007a015c0c8804b0e2a2a4c4b48e0f1446123c0308461008600b40418147143635040cd87f104de18e2025c191143a0c147078a23091e1b3c230807d0086066c44b4043869e0174638826d001232c40108c25077e05fc0ac89b3134214040168e1f1b9e14246aa811c8043002450e828700b6008453882e300e900860048a1d012e0a6c5234009812e020c0a3805d1436039c2d68037019600840408a25143e0f1c0e38a23099200242478043037e0ae43c183890fd9010e00480371446039c50f8da71aaa0d3c02e8c7104da21040408d4102f6187c3128d93001e13ac508802706a2286c1e38c870106051c065802d1b9e2ee42848ba1184a29b400d80d101be15242c483e90e26270c2cc80fb06b6222409a403588e6247403240098012008403f8083012e00dc0878147019600d407e8a1b0b5a00b438d872d00961f743cc879b03f6010c13180110c4214cc0cc842c8087051c016808300961f743cc879d01961c6c5d085bb186e02046a08d5500ba09b4073817b001e287c2758a1111f2288c1a78c711082187c31281c7143616b41e38d93144a387c6e78bb9143a1424075805d01ce287c5128083028e032c0e3802109920af4016804b0fba1e642be80811a823554136817b001e13ac50888f914460d3c63888410c3e189450d8d931c3e373c5dc8a1d0a120d1c1b280430b2e0dcc138814500b103ae44b8831091a12142a487af007e03ec13a8e0f12021ca41e783d50aed03162a486e1130624aa02cce0f0251012e0048ba10b7630dc0408d411aaa017413680e702f6003c50f84eb142223e4511834f18e2210430f8625004201fc50d8d93005a387c6e78bb90a12258c27889150f5e383c01f80fb04e900b6511802d1a82020404b8a1d05be1224025815703220a1c14d824e8097122416f802d1a820204658804b1436231413580970106051c02c8613017226ec07580c5005a35040408097143609ac658804b00b2287405c89bb01d6122416f88c50876225c18580550efe089431881fb09ee14d4457806307e210da062c46705ae2a9c0cd87a7044a07ec27b8535115e018c52b4059805a35040408cb100ba287c2758c71190e016450e8187030a060c00a846280b317b448381b7143a09b442080c51366003c508833307fe383c244834f05be373c2848501098a01646aa898080b3056c0748599101a04440a18a1d143e139c0db828309120b7c23684770336225c221844706ea084c02c820e8287119c21d8439112e0d341ba40eb89120b7c50e84130586119c0cd88968103025c0418147143600dc07e80cb006a16ba016c097143a01746388083028e286c0408cb101ce00dc07e80cb006a00842d78a25143e288c6aa82c10992010c016814b010232c401b802d14460ffc7078dcf00ba31c41368841018a26cc30f8d55069e18940418147019600d407e8a1b012e16bc6c9800f01ce287c2758a11004e0d4440688f9143a0b0451280210992010c2be8bb90a1225d40ad85990fd607fc4be865f08fe252c0a288dd138100b65118489143a039c50f8283078e020c0a380cb032211740738a1f143a288c0e3848b012e051c21c820d028600b2040c05d18e209b406289b31b9e2104214804b0102355407d8a23069e18944d088f902b603a42e040c5977216dc07580c5184903a64138350810335545dc8a1d001e0174638826d010203a402e8c7104da031461283bf136626846c9815901f6154c1d940e98b76288c4d989a111f2056c07d87df035d02066c98dcf0b32287450d8081119e0e6c2758a9d0ad2287c0738153091606443b582d7067e03a20a9cc851b9e2ee402e8509174230dc51187af07fe06b470787eb03fe25f432f87ab1b4e36ba040cdcf0b320174638826d108210a45dc8a1d001e142450d88d501f6054c6438c8501ce15f40db8283010228740738283036e055461b4081845226cc4d084b30aa6020407381548103288c1a783ff12ea383c3f581ff12fa197c23f894b1252051446e8da70101054e6e78599143a057461b848b02a6096c61b80c5184a003c46a80fb1b9e2ee450e805d18e214245d08a1b14460d3c6d389751b5e04d423f87ab129623743ac415d9446373c2cc857d001e235407d805d18e22ee450e8ba114360d3c4ba815d08fe252c48385790f5e23743d58da71b5d0576284833b03fe25f432f83ff1c1d012e5dc8a1d001e017446a8159119e0e6c61280c50095056e1a788270765056600788d512420bfa0abc48b143a054a021c2df08f6010a0aac1910916287451182df049d054e01b8a230ed60b7c06b80d30322246c0d240c5818a288a0a5c27101f505260018298828f000c1c6404f8006013a040c00311ed006e00180810036289a0a2c003033a) (ReplayFast.packedGroup 6 0xc0cb80be801b000c1328031036e00642f14009800600dc5204003944a28740018a2307d6002424480db05ca0f0420b89e706da1e9c48d82d7087614aa004c00305ca28740418147001202ec00787dc8013288c0088c2501ea000c004834f1aaa387c1728bb900ba31c413688410106051c2848a1b186e16ec4d981db001a04f453680e301ee18b4199878f144a364c1e08da701ce050401f80a70a2a030c39980d106a636bc2c48117006a383a006c05d18e209b42dd89b3186e288c0088a1d0006036c00483eb069e35541728bb919620aac4d082a90a2a260416280e9144a0f041dc8da707660db41b487a701aa112c50f828b0172184c059800d003602c41358107135213741ac839480371a0c50f8613016602e4081805f03f500360418147143e184c41180b31446004405c8c8500060b9450e83eb01b60f041dc836906da0ecc6d38c2501ea15f41a78d55177201746388ba10fea006c3cd800d03f60b24104835915260e5200dca1f0c26020c0a387dd020a1a52008c0d9000500260018bb900ba2e8450d800912c2258c2a4857d001e30dc008857d00062ee402e8c710106051c06c80cb028a1c7400d40119962239c06c8c24801f288c50e80f50006036c4af83eb05ca020c0a38a1b10c602ec08c80e3013601fc4858913015621343a2862d14a6229c32840098106051c3ee8003143a0b9405d8c370f32288c5dc8083028e01745d08a1b0afa003c41888830a92184c50f8c870011003e2be8003143a0b9405d87990f3a288c1f58bb900ba31c450d802506860d1c11e859701b20512006c7990f3a288c00182e5143a020c00f8a1a8013294c35940039772287402e8c710106051c5d08a1b005a0024658857d004230dc51182df0052309400887dd0f3a1e64001801f02f1000e004802d19620174638826d004216ec4d989a1001a0284511834f000635046aa80fb104e05fc28080e91c3e373c4d4800e803f165c2a483471062225a008c0090afa00b4658805d18e209b45d080210b7626cc4d0800d186e00a461280a114460d3c0018d411aaa03ec413817f0a0203a400f803d00ae387c6e78bb91436258c27888e71352003a001cd55001a0024658805d18e209b45d080210b7626cc4d0851514460d3c0bf85010afa00a46128c37177200b40a3808300ce286c29f8979002218c4339854911ce260407482c51c3e373c001800d001232c402e8c7104da2e8401085bb1366268428a8a23069e05fc280857d0052309461b8bb9005a051c0418067143614fc4bc80110c6219cc2a488e7130203a41628e1f1b9e14240e381b700f2287c6428d93001e09d41648e0f0fea249429e40038006287c64384eb0592003a001ca1b005214fc4bc8673005a051c0418067118a09ac04b80b91376193413b8003143600a429f802d028e020c0338979118a09ac05c89bb0c9a1d3c309801f007a015c51182df012e1edc29a88af00c60fc446c84510671000e0fd804300060782021c09d016a046c187858300f20324301853c802300340048cb100ba31c413680210b7626cc4d0851504d600a4612817f0a02288c1a78c370afa00b470f8dcf1772142400881b7143e32146c9829500862604182804a808706dc50f8613038e039453a81c1143a1c544098253041202cc0fd4011805225e450d853f005a051c0418067118a09ac00f803d00ae002450e885f12d20fe42fb85fd13761fc443085a309fe00442c1812f048e176c2ec8079010a04e2014c01f1446002450e8187030a0e8c501401f80ba31c41368009196200842dd817f13662684006850114460d3c0168dcf003e364c014891d1c1e355428a813701f625e46a040299b26007c02e8c7104da002465880210b7605fc4d989a1001a1404511834f005a387c6e78083028e1424014879b04d61f746a08d55122a12b407d804a8053286c01485ab0fa6364c00480970536020c0a3806f00ba31c41368cb1004216ec0bf89b3134200342808a23069e00b470f8dcf143a26ec07980f902ce287c6438d5509d60a0c399825506a2098c40385ed1a82241c021404b9c1e09d2021c94b001d00a66aa804b1a82010c6c98a25003e0174638826d001232c45d080210b7605fc4d989a1001a1404511834f05be00b470f80971b9e2ee450e8083028e142450d87330a2a0d4407d897504ea23b4707859908e62454492835b0fba044c3cc804d0fda00a44c78a1f190a0cb42cb81f8809b20f4499404b8086007c03f8083012e043c0108c37001215f4658802d1772017463881471742286c09f857f00ce201446d80c50f5d010e6c9801f00ba31c41368009196200842dd817f13662684006850114460d3c0168e1f012e373c0418147066e0d446aa80c3001e23b44d483630b3215fc48a835b0fba044c41e8932801f364c061898111da11fc4f6804c801b008461b80090afa32c45dc8a1d001e0174638800c804335545dc8ba10042309402589611436258c2a4827f0086007c48a8e0f14460d3c6c9805d18e209b40048cb1077e05fc0ac89b3134214042be802d1b9e145409b80fb1302350409f88048097012c50e8a2300c2123c04b804304b600246588021184a05640168083028e355402c80fb1a8215fc0dd87dc80b33554511834f1b26002402e8c7104da32c40108c25077e05fc0ac89b3134214040c8802d1b9e))) (q (ReplayFast.packedGroup 6 0x35543998749096a0b744768dcf0656166409d847f17720dfc4d440079446000c5128d93000a0994005808b00d607040e1806d1c5a007470780090036025c14d801500e2001c008823703d2053c011860304be00f465880c1143e04c417880210c26020c25a82dd0e2a373c53b82af003e02341c88d4112f2119c25483ab0ea6220c29e864f0d2a229c451401f801600141cd8c8518e230dc1698249134215f461282a303ce1b7446a84ad1c3e182c1998501003d008e00183d68043122402a841308cd001e0018231000d00561ed80028023288c0018015032e0014132800b144a022c03581c303820bc4010848900210086001800b000a00540c38265144a022c03581c30f4e18c40128047012e0a6c0e38a1f0262020c03b80850042000c0418a1f0c2600f402b8131045e04ac1e8842d075e1e8c3a7864102710086010808d0fdd0056001800504ca002c512808b00d6002400d81c30382071c0608a1f04a600540958a2305e20f9c23084910c26009c05440158012005451880231445009e09083fa804b000c002826500162894045806b0012070c0e080c1029a009400182650016289404580c1029a001403581c30f4e008404687ee804b00545188a2300470bc42428460803f04a400f890680431e9c01082eb14450086233881d14450076001800b000a0994512808b00d601b40a882390386071c0608a1f015e094c3d3854708e5006e00180c103220a1c2254019801631c464285ec802f000c13281c1032a0942000c001143e184c081400f80060e8c01c400d800628941768122800b000c0058c710032011461282a30542003400b80091962006c09687250556321400780050716268450f82c10c2630dc0118e1f1aaa288c4bc831506360bf41868041008e373c51283d70116364c0608da70dda09ac012823f02061ccc33987130b3200a41ad83a709ae1e8416580730122260444b8bb9091a12141598a008037000c00782c101063554511800b18e200640228c2505460a84006831505fa0c340208017001232c46e78a2507ae022c6c980c10eda025c132857d143e04c414d80b704aa132414383911b4e1c9404886ed004e184c155889717462ee4441823f06ae24543898362801f000c00c8045184a0a8c006831506360bf41868041001e005c6e78a2507ae002c04580c1012e099450f813106fa148411e80ff003a000c0048cb1190a04cc0058c71054209244d082c70f1e364c1d68da7047e355451283d7011604b401187250dba23543998713005219d43d083d900420e84019871500f6006a00ec29b02120074027402994460d8c16884890876225a00dc0030182288c44b811f091a12141ae40198006006c1328a2507ae022c060810102160434093808700320b8c1a040198006005c51283d70016022c13280c1010e148400781010036049c376800919620a1c0028c71186e0b4c5dc817d071626842db817f056a373c6c98715148e369c1548501047e288c6aa82c105be1ccc00c836a804f025c50f8131021202b404a80890779007605680990139006e0018a2507ae099404580c1010e1484007800904aa07040e187150706112c0018a2507ae288c1b2869b057e114c44b4019800628941eb808b09ae11cc0158328801f003c5114017800628941eb808b0182099400480170ada00ec0d580e0802f000c004801705ca289406081e512a9005e0018013002e070413c400d8006289400682e507ae022c06080090032000c006800905ca28941eb80c1056a0d8400d8197032a07944aa401b8006289415a826907ae022c0608265019e005422581c104fa0e7c1cc839106ee133c01d814d146100661be831100760064512819505ba288a00cc0cf038207944aa401580060304144844a801b000c6e78c85001631c400c86dd0036003451283d704ca022c0608521002a00746a08093001232c4169849d134212cc6c98da70dda0e9401382c10e260d8a012c0091962068a00ac003144a0f5c15b8a22801b000c6a08093001232c4642800b18e2006436e801b05a612744d084b31b260eb42ac88d50aa60e140068003144a0f5c06081251b9e005470782bb0f4200840198245023e288a00ac80d075a364c6d387130b3204ec3d587491b5d00360018d41012600246588c85001631c400c86dd00360b4c24e89a10966364c1d6855911aa0e142a98a2507ae059401d80c11b9e009413e8289001a0eb46c9802900060b8c51282af002a0f5c0458471120203bc23987a107b2028c51880a508c900a6707880d1b4e1c4c2cc813b0f561d246d7400d8e2a008400640258012112a011c003144a099417b4021800628941eb800b04ca135c15d80490f4100366e78e0f101a0eb46c9800c803f2ee4159400d9b9e369c38987490019006e001800910d230da00cc003001200644348c3680332ee434b400d8b3236bc0064009801203b2006c7ab027500260018097005e28740478a1f006e020c06e84c91086289400483d700460032008c84508cd002600183d7012e000c5208009038e03b2004c0031482002404f8a250116288c008801906ca0b7c07884c90722099400682ef05b201cc0488219112e1234242820f0a52014200cc0031482020c004821d01da071c0178a250292051c13281ee8023000c5208009012e0c7c0788a250992210c15a800c801f) (q (ReplayFast.packedGroup 4 0x288c1a784b51aaa00042648009196232140058c71000a0e6c30580c1012e287c098801b186e0b4c12489a106661e3c5128d9309ae383c00a80030002002c51284d5099e135c0458d93190a31c4002839b0c16002400d8c3705a6092465889a106661e3c51182df096a3554060826509122ee42db86dd11aa1ccc1a88007000632140058c71000a0e6c3058009003630dc169824919622684199878f1aaa364c5dc85b70dba23543998351144612240008a2509ae383c16f84b5012e07040e1829b0e2a003c01082c3112e0c2c008400784aa01a413e82890efa225c6d382c3000e004c006800304fa133c26a8a2305121df416f84b50a520f4c1f3837b067a0454063400d88ce10cc24d8a31001a373c02987130051005604180bd00ee150c0e38017001a0e5c6e786dd11aa145409b89810032241a003c84503ee07040ca815e8003000c0048cb1190a002c63880050736182c04b82650afa28946c9808b00d607040e1801d1c1e006c14d8c3705a609244d08333000e288c0078c250546079c36e88d50a02355439983510022000c002826500162894045806b0386070417881c70182287c25a83d706260c2c38a8393000201ec44b849108a6122412980cc8023000c0058005073632146388c3705a609244d0857d184a0a8c0f386dd11aa) (ReplayFast.packedGroup 0 0xc000800914822872000ca1d0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4a0089040000000a0004000000004000800004020000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4a0089040000000a0004000000004000800004020000820000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4a0089040000000a0004000000004000800004020000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 77, 86, 107, 122, 158, 173, 175, 206, 212, 215, 219, 229, 231, 234] 0x4a0089040000000a0004000000004000800004020000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j8.mp hpred)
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 106 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
