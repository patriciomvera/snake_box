import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ca354648c5)) (.fork (leaf 0xde1ac3384f) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ea3646a855)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1ea2e45a835) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1de33c6584f)) (.fork (leaf 0x2022043c841) (leaf 0x120810))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023c4768d1)) (.fork (leaf 0x15e2ac5382f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1422744a81d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1f62ec5983b) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1b633c6588b)) (.fork (leaf 0xfa1d439855) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1762b45588b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1c23646b899)) (.fork (leaf 0x1b22e44c889) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x6a054)) (.fork (leaf 0x1822e45b8a9) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x15a2744680d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1622b448831) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1be35c6789f)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x2023fc4087f)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a232463889)) (.fork (leaf 0x1e61d439853) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1ee39c718a7)) (.fork (leaf 0x15229c52889) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1ae34c63897)) (.fork (leaf 0x1ae27c4c897) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x17e2dc4b837) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1a233c66891)) (.fork (leaf 0x11e23445883) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f63cc59873)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1ba3546685d)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17a2ec5689d) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1021e43b859) (leaf 0x11e80c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1f63746d8cb)) (.fork (leaf 0x1b627c4d88b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x15222414809)) (.fork (leaf 0x17e2f45d83b) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1e635c69853)) (.fork (leaf 0x16224447889) (leaf 0x12681c))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1e62dc59893) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1e6394718a3)) (.fork (leaf 0x1822844e899) (leaf 0x110619430))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x1f636c5d89b)) (.fork (leaf 0x18e31461883) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 97 [98, 99, 65] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ce33c648c7)) (.fork (leaf 0x10416f) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1aa2744c895) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1722dc53897) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x18624c41803) (leaf 0x121892))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1de2fc5782f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ba36c6689d)) (.fork (leaf 0x17a2744a81d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xda1ac1682b)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1da3446688d)) (.fork (leaf 0xf21dc33837) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1d239c54869)) (.fork (leaf 0x17a2c4568a5) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b235464859)) (.fork (leaf 0x1b62744d893) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1e6354698c3)) (.fork (leaf 0x19e2bc4888f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1762d459833) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x2023846c8a1)) (.fork (leaf 0x1c22844f89d) (leaf 0x10de14266))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x1ba3544e895)) (.fork (leaf 0x17e2bc4f83f) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 95 [87, 79, 31] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1d236464889)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ce31c53867)) (.fork (leaf 0x1d22c454889) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1422644b889) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x20238460881)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e234467851)) (.fork (leaf 0x19a2444688b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1622bc54831) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1c237c6789f)) (.fork (leaf 0x1be2fc5089f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xba16c2a853)) (.fork (leaf 0x17a2b44e83d) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1a233c6384f)) (.fork (leaf 0x1021fc3783f) (leaf 0x11f80e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1de2c4578a7) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1ba2744d895) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xea1541a815)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ea35469895)) (.fork (leaf 0x340580a012223846010) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1722d459835) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1c629c51883) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x17a2ec568ab)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 94 [86, 78, 30] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x19e324638c3)) (.fork (leaf 0xde1ac2782f) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x16a2744a893) (leaf 0x128820))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x16a2944a835) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1be33c4784f)) (.fork (leaf 0x12622c41803) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1de2bc5582f) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x17a2844e81d) (leaf 0x130830))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x15a29416825)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ba3346584d)) (.fork (leaf 0xf21d42a835) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1d239c72869)) (.fork (leaf 0x17a2b4558a5) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f23646b899)) (.fork (leaf 0x17627c4e89b) (leaf 0x12c828))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x2102202402803004)) (.fork (leaf 0x1f22e45b899) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1ae35469853)) (.fork (leaf 0x15e2444788b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1fe37c6789f)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b232462889)) (.fork (leaf 0xe618c29833) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1622a452889) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2023f460881)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1a233c64851)) (.fork (leaf 0x19626c45883) (leaf 0xd259d338))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1e22c4578ad) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ba3344e85d)) (.fork (leaf 0x14227c4d897) (leaf 0x106605262))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1822f45689d) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1be344678cb)) (.fork (leaf 0x1021f43a86d) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1da3345686d)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x1b62ec4d893) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xda1341680d)) (.fork (leaf 0x1f62f45d83b) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ba354698c5)) (.fork (leaf 0x1a224446889) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3643c85d0b61682cc51032) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1da394718c5)) (.fork (leaf 0x14e29451883) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1c631c61883) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 94 [96, 86, 78] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 89 [90, 91, 93, 81, 121, 25] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 97 [99, 113, 65] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1d239c63867)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1be3646b897)) (.fork (leaf 0x13e2644b893) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16e2cc4b837) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x19224444809) (leaf 0xced96242))) (.fork (.fork (leaf 0x10c145) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1c23746a89d)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822f45d89d) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1da3344684d)) (.fork (leaf 0x1ee1dc39837) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1da2c45682d) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1762744d81b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x14620c11803)) (.fork (leaf 0x3703e0600b916c2d04c038) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b635c69893)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1762dc59893) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ce394718c3)) (.fork (leaf 0x14227c4c821) (leaf 0x134838))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x2023045e8a1) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 92 [91, 90, 96, 76, 124, 28] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 96 [94, 80, 128] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x19e3346588b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1762bc568ab) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1722644a889) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x87)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1a233464851)) (.fork (leaf 0x15a2744888d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1822c4568a9) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x13e25c4781f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0xee1cc33863)) (.fork (leaf 0x1822fc5b8af) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x19e32c6384f)) (.fork (leaf 0x2022043f861) (leaf 0xc758723e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1de2c45788f) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1f636c6589b)) (.fork (leaf 0x1ba2744d81d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xba16c0e81b)) (.fork (leaf 0x1762cc5589b) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ba3646a855)) (.fork (leaf 0x16625c49883) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xc214426849) (leaf 0x2023e47a8e9)) (.fork (leaf 0x16a2cc52835) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea394628a5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x11462126a))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x1ea3cc5a8b3)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 95 [96, 91, 87] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ca33462845)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1aa3144a855)) (.fork (leaf 0x16a2644a893) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x17a2d452835) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x19e31c4784f)) (.fork (leaf 0x20220438841) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023c4748d1)) (.fork (leaf 0x17e2bc5582f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1c23746d89d)) (.fork (leaf 0x1422744681d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x14227c1081f)) (.fork (leaf 0x1f62ec5583b) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1a23346584d)) (.fork (leaf 0xea1cc2a835) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1d239c728c9)) (.fork (leaf 0x1762bc5588b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f23646b8c9)) (.fork (leaf 0x13e2744d893) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x104159) (leaf 0x7506a)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x19a2b44680d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x16e2d4598a3) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1fe2fc5d8af) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(filled h 52 (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 95 [93, 87, 127] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1d232463889)) (.fork (leaf 0x1e61dc39863) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ce38c63867)) (.fork (leaf 0x1722a453889) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1ee35c63897)) (.fork (leaf 0x16e27c4b893) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16e29c4b837) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c2344678c9)) (.fork (leaf 0x19623445883) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1e638c59873)) (.fork (leaf 0x1822c4578ad) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ba3544e85d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1722d41c835)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1da3946686d)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1f63746d85b)) (.fork (leaf 0x17627c4d81b) (leaf 0x12e82c))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xba1340e80d)) (.fork (leaf 0x17a2ec5983b) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1e636c69893)) (.fork (leaf 0x14224446889) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1e62ec598a3) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1e639c718a3)) (.fork (leaf 0x1822844e891) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1da394568a5)) (.fork (leaf 0x1a631461883) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 97 [98, 105, 65] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1021c437851) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ee3a473867)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1b235c69897)) (.fork (leaf 0x1aa2d44e895) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023f47d8dd)) (.fork (leaf 0x17e2dc59897) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x13224444809) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x103145) (leaf 0x1f63dc79873)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1fa3746d89d)) (.fork (leaf 0x17a2744681d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xde1ac1782b)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a23344684d)) (.fork (leaf 0xfe1dc39837) (leaf 0x11d88a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1d239464869)) (.fork (leaf 0x17a2c45682d) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b23544c859)) (.fork (leaf 0x1b62744d88b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x11620c05803)) (.fork (leaf 0x1f22e45a899) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1b635c698c3)) (.fork (leaf 0x19e27c4788b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1e62d459893) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1822844f899) (leaf 0x10e615266))) (.fork (.fork (leaf 0xde1b435863) (leaf 0x17e2dc4f897)) (.fork (leaf 0x2023045e8b9) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 96 [94, 92, 128] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x19e334658c3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1b22644b889) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x85)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1c2344668c9)) (.fork (leaf 0x19a2744688b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xda17426845) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1e22c457891) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x17e27c4d897) (leaf 0x10960b414))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x20238440861)) (.fork (leaf 0x1822fc5d8af) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1be3446784f)) (.fork (leaf 0x2022043f87d) (leaf 0xc658523e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1de39c678af)) (.fork (leaf 0x17e2c45788f) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1f636c6985b)) (.fork (leaf 0x13a26c4681d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x13e25c0f817)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x16625449883) (leaf 0x12781e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ee35c5b877)) (.fork (leaf 0x17a2d459835) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1c62cc51883) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x1722dc5a8b3)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 95 [96, 93, 87] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ce324638c3)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1de3a4738a7)) (.fork (leaf 0x15e2a4538a3) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1aa2d44a893) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1722dc59897) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x18622c41803) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1f63d479873)) (.fork (leaf 0x17e2bc5382f) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1ba2744a88d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xee19c1b827)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1a23346284d)) (.fork (leaf 0xf21dc39867) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1da2f4568ab) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b235c4c859)) (.fork (leaf 0x13e2744d81b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x2402803004003004)) (.fork (leaf 0x1822e45a8a9) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x15e27c4888f) (leaf 0x12589a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1762d459893) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x2023846f8d9)) (.fork (leaf 0x14227c4e891) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x1de33c5788f)) (.fork (leaf 0x17e2dc4f83f) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 91 [92, 89, 75] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 95 [91, 79, 31] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1b234464889)) (.fork (leaf 0x1e61cc31833) (leaf 0x11a804))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1d22a452889) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1ae27c4b817) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x2023e460881)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1c234467851)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x123816))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1822c4578a9) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x17e2844f897) (leaf 0x107607262))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xba15426845)) (.fork (leaf 0x1fa2f45a89d) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1a233c6588f)) (.fork (leaf 0x1021fc3b85f) (leaf 0xc4581300))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e23bc738af)) (.fork (leaf 0x17e2c4578a7) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1f637c6d89b)) (.fork (leaf 0x1422744d895) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xba1540e815)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ba35469855)) (.fork (leaf 0x1a228448889) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1722d4598a5) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x15629c51883) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1c632c61883) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 94 [90, 78, 126] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 97 [101, 113, 65] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ae33c63847)) (.fork (leaf 0x1e61d439863) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1de39c718c7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ee3646b897)) (.fork (leaf 0x1ae2644b893) (leaf 0x129822))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1c2344678cd)) (.fork (leaf 0x19226444809) (leaf 0x122814))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f63cc71873)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x7a0ec1a833)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1ee1dc33837) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x17a2b44682d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1b627c4d893) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x12222408809)) (.fork (leaf 0x17e2f45d8b3) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e635c698c3)) (.fork (leaf 0x12223c46889) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1762dc59833) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ce39471863)) (.fork (leaf 0x1c22844f891) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x202304588a1) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 93 [94, 95, 89] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 96 [88, 80, 128] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b63346588b)) (.fork (leaf 0xf21d439855) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x15e2b45582b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b235c6a859)) (.fork (leaf 0x1722844c889) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x5d03a)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e234466891)) (.fork (leaf 0x19a2b44888d) (leaf 0x124818))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1822c456891) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x2023e440879)) (.fork (leaf 0x1822fc5789f) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1be33c6584f)) (.fork (leaf 0x2022043e879) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023c4778e9)) (.fork (leaf 0x17e2bc558a7) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1b632c4d85b)) (.fork (leaf 0x17a2844e895) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1762cc5583b) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b235462855)) (.fork (leaf 0x16626c49883) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1ea2d459835) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16a2b4528a3) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x1ee3cc5b8b3)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 95 [96, 87, 79] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ca354668c5)) (.fork (leaf 0xde1ac3382f) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x16a2b4548a5) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b23544a855)) (.fork (leaf 0x13a2644a893) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x17a2d452895) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x19e32c4784f)) (.fork (leaf 0x20220438861) (leaf 0x120890))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023c4768b1)) (.fork (leaf 0x1de2fc578ab) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1ba2844e88d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1422741081d)) (.fork (leaf 0x1762ac4d83b) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1da344668cb)) (.fork (leaf 0xfa1d439835) (leaf 0xb956b236))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1762bc558a3) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c23646b859)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xf15db256))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x72064)) (.fork (leaf 0x1822e45b899) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ae354698c3)) (.fork (leaf 0x19a2744680d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1be35c6785f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x133836))) (.fork (.fork (leaf 0xde19c23827) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17e2ec5789f) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 95 [93, 87, 79] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1b232463889)) (.fork (leaf 0xee1cc31853) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ee39c71867)) (.fork (leaf 0x1622a453889) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1ee35c69897)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1a233c66851)) (.fork (leaf 0x13623445883) (leaf 0xd159b244))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1e638c698b3)) (.fork (leaf 0x1622bc568a9) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x105603262))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xee1cc1b833)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1021e43b839) (leaf 0x11e88c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1da394668ad)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x19222424809)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1e636c698c3)) (.fork (leaf 0x1a224447889) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1e62dc59833) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1e639c718c3)) (.fork (leaf 0x1c22844e899) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x17a2d4568a5)) (.fork (leaf 0x19631461883) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 97 [98, 101, 65] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ce35c648c7)) (.fork (leaf 0x10a16f) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1aa2d44c895) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1ee2e45b897) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x18628c41803) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1de2bc4782f) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1ba2744a81d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x7e0ec1782b)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1da3446684d)) (.fork (leaf 0xfe1dc39867) (leaf 0x11d80a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1622b45288d) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f23646a899)) (.fork (leaf 0x1762744d88b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722d454839) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1e635469893)) (.fork (leaf 0x15e27c4788b) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1e62d4598a3) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x202384688a1)) (.fork (leaf 0x14227c4e821) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x1ea3545a895)) (.fork (leaf 0x2023045f8a1) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 96 [95, 80, 128] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1d22e454889) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1722644b889) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x5)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1a233c48851)) (.fork (leaf 0x15a2744688b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1822c457891) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13e26c4b88f) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1be3446788f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11f88e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1622bc5382f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1b634c6585b)) (.fork (leaf 0x13a26c4a81d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e2ec5583b) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1aa34c4a855)) (.fork (leaf 0x12e25449883) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x17a2d4598a5) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1662ac51883) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x17e2ec578ab)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ae324638c3)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1ca2b452825) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1aa2744a893) (leaf 0x1288a0))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1de33c4784f)) (.fork (leaf 0x14622c41803) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ee3d479873)) (.fork (leaf 0x17e2bc5388f) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1308b0))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x7e0dc17827)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1da3346584d)) (.fork (leaf 0xfa1d42a835) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x15a2ac5288d) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f23646b859)) (.fork (leaf 0x1b627c4e89b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x610a212422843084)) (.fork (leaf 0x1722dc4c839) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1b6354698c3)) (.fork (leaf 0x19e2444788b) (leaf 0x12581a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1762d4598a3) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1be33c4f85f)) (.fork (leaf 0x14227c4e899) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17e2dc5789f) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 95 [91, 87, 79] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1d232462889)) (.fork (leaf 0x1e61cc31853) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1de39c63867)) (.fork (leaf 0x1722a452889) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x12a824))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x2023e470881)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1c234467891)) (.fork (leaf 0x1962ac45883) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1622bc56831) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x14227c4b88f) (leaf 0x106e06262))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x20230440841)) (.fork (leaf 0x17a2d45689d) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1de344678cb)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1be36c6585b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x7a0d40e815)) (.fork (leaf 0x17e2ec598ab) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x16228448889) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x10f1b3) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ca38c628a5)) (.fork (leaf 0x16629451883) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x1de39c578a7)) (.fork (leaf 0x1a632c61883) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 97 [101, 105, 65] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ce35c678c7)) (.fork (leaf 0xea1cc31853) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1d239c53867)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b235c63897)) (.fork (leaf 0x16e2644b893) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x17e2dc53897) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1a233c668c9)) (.fork (leaf 0x15226444809) (leaf 0xcf597242))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f63cc718b3)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1c23746689d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x720dc1a833)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfe1dc33837) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x17a2b45282d) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f637c6e8db)) (.fork (leaf 0x17627c4d893) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x18620c21803)) (.fork (leaf 0x1101b9) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1b635c69853)) (.fork (leaf 0x19e2bc4780f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ce394718a3)) (.fork (leaf 0x1822844f891) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x14227c4e89b)) (.fork (leaf 0x2023045c8a1) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(bitC h 27 1 1 (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 96 [92, 80, 128] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b6334658c3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11b806))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x15e2b45588b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b235c6a899)) (.fork (leaf 0x1b22644a889) (leaf 0x12b826))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x5b036)) (.fork (leaf 0x1722dc5a899) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1c234466891)) (.fork (leaf 0x19a2744888d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1e22c4568a9) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1be36c6789f)) (.fork (leaf 0x1be27c4781f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x2023c440871)) (.fork (leaf 0x1822fc5b89f) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1be33c6588f)) (.fork (leaf 0x2022043f841) (leaf 0xc758730c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1de33c5786f)) (.fork (leaf 0x1622bc4782f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1f636c6585b)) (.fork (leaf 0x1422744a88d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1f62ec598ab) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1b235462895)) (.fork (leaf 0x1a625c49883) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2023e47a8d9)) (.fork (leaf 0x16a2cc4a835) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x114621440))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x17e2ec5b8b3)) (leaf 0x1ca31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 95 [96, 91, 79] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ca35462845)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1aa2644a893) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1fe3ec798db)) (.fork (leaf 0x17a2d44a835) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1de37c6784f)) (.fork (leaf 0x20220430841) (leaf 0xca58d240))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1de2bc5588f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x10615d) (leaf 0x7a0d416825)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x19a32c6288d)) (.fork (leaf 0x1ea1d439835) (leaf 0xba56d236))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1d239c728a9)) (.fork (leaf 0x1762bc5582b) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b235c64859)) (.fork (leaf 0x13e2744d88b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x79072)) (.fork (leaf 0x1722dc54839) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1ae35469893)) (.fork (leaf 0x13e2444788b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16e2d459893) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1be35c4f85f)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x1da3345688d)) (.fork (leaf 0x17e2ec5783f) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 95 [93, 87, 31] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1a232462889)) (.fork (leaf 0x1e61dc39853) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ce38c53867)) (.fork (leaf 0x1d22a453889) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1ae27c4b893) (leaf 0xeadce252))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x2023fc60881)) (.fork (leaf 0x1ee2dc53837) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e2344678c9)) (.fork (leaf 0x19623c45883) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1e634c59873)) (.fork (leaf 0x1622bc56891) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fa3746689d)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x105e04406))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822f45a89d) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x104a07) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1da3945686d)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1be36c6985b)) (.fork (leaf 0x1b627c4d81b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x13a2340e80d)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1e634c49853)) (.fork (leaf 0x16224446889) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1e62ec59893) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1c22844e891) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x19631c61883) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 94 [96, 90, 78] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 105 [121, 73, 41] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 97 [99, 101, 65] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ce33c638c3)) (.fork (leaf 0xee1d439863) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1d239c638a7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1aa2744a815) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023f47d8bd)) (.fork (leaf 0x16e2cc53897) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x15224444809) (leaf 0xce595242))) (.fork (.fork (leaf 0x105145) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1ba2744681d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x10915f) (leaf 0x1622b41882d)) (.fork (leaf 0x1822f45d8ad) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x19a3144684d)) (.fork (leaf 0xee1cc33837) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1d239454869)) (.fork (leaf 0x1da2c45688d) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x12620c09803)) (.fork (leaf 0x1722d44c839) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x19e2bc4788b) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1ea3545a875)) (.fork (leaf 0x1762dc598a3) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e639c728e3)) (.fork (leaf 0x1c22844f899) (leaf 0x10e615428))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x1be35c4f897)) (.fork (leaf 0x2023045e8b1) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 96 [94, 88, 128] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b633c668cb)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xb6565234))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x15e2b4558a3) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1422644a889) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x7)) (.fork (leaf 0x1822e45b8b5) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1e2344668c9)) (.fork (leaf 0x19a2b44688b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1622bc48831) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1be36c6b89f)) (.fork (leaf 0x17e27c4b88f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xde1ac33863)) (.fork (leaf 0x1822fc5d89f) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1de3446788f)) (.fork (leaf 0x2022043f879) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1de39c6786f)) (.fork (leaf 0x1de2fc588af) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1b634c4d85b)) (.fork (leaf 0x17a2744d81d) (leaf 0x12f82e))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1a625449883) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023e47b8f5)) (.fork (leaf 0x16a2cc52895) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1da394628a5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x10616d) (leaf 0x17a2ec5a8b3)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(bitC h 53 0 2 (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ae33c648c7)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1de3a473867)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x16a2744c895) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x110a1f)) (.fork (leaf 0x1ee2e45b8b3) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x14624c41803) (leaf 0x121812))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1ea3cc69873)) (.fork (leaf 0x17e2bc4782f) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x13a2544681d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ba3446684d)) (.fork (leaf 0xf21dc39837) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1d239c64869)) (.fork (leaf 0x1da2b45588d) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c23646a899)) (.fork (leaf 0x1762744d893) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x640a813024043084)) (.fork (leaf 0x1822e45a899) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1b635469893)) (.fork (leaf 0x19e27c4888f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x2023846c8d1)) (.fork (leaf 0x1822844f89d) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x17a2d44e895)) (.fork (leaf 0x1fe2fc5789f) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 91 [92, 89, 123] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 95 [87, 79, 127] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1d234464889)) (.fork (leaf 0x1e61cc29833) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee39c53867)) (.fork (leaf 0x1722c454889) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x13225c4a889) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x2023c460881)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e234467891)) (.fork (leaf 0x15a2444688b) (leaf 0x123896))) (.fork (.fork (leaf 0xba14426845) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1e22c4578a9) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1c237c6b89f)) (.fork (leaf 0x14227c4b81f) (leaf 0x1328b4))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1a233c2884f)) (.fork (leaf 0x1fa2f45689d) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a233c6584f)) (.fork (leaf 0x1021fc3785f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e23bc678af)) (.fork (leaf 0x1622bc5388f) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1f637c6d85b)) (.fork (leaf 0x17a2744d895) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2ec5983b) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1aa34c62895)) (.fork (leaf 0x1a22c448889) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1da3a4728c5)) (.fork (leaf 0x16629c51883) (leaf 0x13583a))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x1622bc568ab)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 94 [86, 78, 126] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x19231c62889)) (.fork (leaf 0xea1cc29833) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1de39c71867)) (.fork (leaf 0x1ce2bc53827) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1be35c698c7)) (.fork (leaf 0x16e27c4c897) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x2023fc7d8df)) (.fork (leaf 0x17e2dc53837) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e2344678cd)) (.fork (leaf 0x1922a444809) (leaf 0x122894))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f63cc69873)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ba3546689d)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x131832))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xea1cc1a833)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x106a0b) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1ba36c6985b)) (.fork (leaf 0x17627c4d88b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1322240c809)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1e635c69893)) (.fork (leaf 0x14224447889) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1e62dc598a3) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e6394718c3)) (.fork (leaf 0x14227c48821) (leaf 0x110619268))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3045f0bc1702c050040) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 96 [95, 94, 92, 88, 80, 32] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b633c658c3)) (.fork (leaf 0xf21d439835) (leaf 0xb8569236))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1762b4558a3) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1b22844c889) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x6604c)) (.fork (leaf 0x1722dc5a839) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1a233448851)) (.fork (leaf 0x19a2b44e88d) (leaf 0x124898))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1e22c456891) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x2023f44087d)) (.fork (leaf 0x17e2ec5b8af) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1de33c6588f)) (.fork (leaf 0x2022043c861) (leaf 0xc8589310))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2023c4778d1)) (.fork (leaf 0x15e2ac5388f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1ba2844e895) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1762cc4d83b) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea3646a895)) (.fork (leaf 0x1a626c49883) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xc214426811) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1722d452835) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x114e22442))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x1f63cc5d8b3)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 95 [93, 91, 87] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20644934413925e302c49644118c6e0eca207c009160e29c45708b2488172d1c5588c1915590fde4f189e504a10fd6450889b04b50f4e187830b124e0f3e5728b46837b06f412889db16850f2e1d283c988ae10c21e3c9ab136a2d4a1e1c45915ea2cea1dfc36f06aa0c5618a831704910ed604181ee876718644f285f682031a7c5f5869881ff03fc080825887472cec0fc8b8d03e90e8616a839f861a0c24124431186260c44124439d85de0bd412c439b9fba3fb215ac2b51c790e6615a8e3a872f0ad471c4395856a38da1c3c2b51c690a361468d54870b0a346a94381851a35421bac28d1a9d0dce1468d4c852b0a546a34371852a35121adc2951a850d3e14a8d4086930a5469f4299853234a21a2c2991a4d0d0e14c8d24864b0a6469143238532348218fc00b1a310c6e1568cc686070ab466242ff855a330a17cc2ad19810bae14b8ca4854b0a9464a42e5854a324a153c2a7190d0abe1538c84852731dc157829318d10b6e1578c6482432ccc09040459666011216bcae5103628ca16ac36706a90b4634f8bcd0d390b0e2b18b0d0f290b06309869c857f1a8c3018666857b176c2ee8b5285732d0c3ff8a4514010ade3ff8a4510650ad671880011c650ace0378066804f2cfc1638027059d0aa63338bc30cc90a8e64e8c9f00f701ec5a042999a3a09cc68f42959a76187c69e42919a562e24696428f9aae18f46ac428d9a9209dc6a540dd9a1634245c18ce081b7037467a400b8016341467a828300160aac1568d0501b632dc6638cd900160ab414b8d0501b6341c6768cef19c2335466282b319690a0e6658b811999036e67a8cad16ea32ba005c2b501b60ab466482ab19760aa465582a519360a3c1468291052a0a64141800b1fd63fa4615400b801630e2141c283188d0a6614c8c50852b0a5462f4291852231ba146c28d18fd0a3e1518c8c81b70ab41558297054a0a9c66e8cdf199a331c65b8cb9195e329c64a8c87056e0a4c1478c6718d2318c62b80db18a90ade63b85b318e50ad615682ab052e33c46798ce1056233646638cb90567329464e8b6f193d0ac66708ccb16f63332157c2af18a6097462a42af851e315a156ccbd04ea32fa155c297055232a214bc2ab055a0a5c149828f18f231ec6398c6718d2318c62b80d718a90ab61538c8885570a9464b42a985520a9c1518c8a85530a9464c42a79902000c64142a5991e09bc64842a3851a0a5c63e428d85220a346364291852a0a4462e429585320a54627429985320a8c7f48fe718510a8e0058c3685330a0c6224297851a0a4c635428d85220a3462d4291852a0a446264295852a0a5c7f38fe5184d0a5e0058c34852b0a0c6214293851a0a3c62c428d85220a34625429185220a4c7f28fe318490a4e0058c3285230a0c620428f851a312414782911fc23f7c6104291801630ba147c28318790a36146828f1fc63f84611428f801630c2146cc3f05072cdc61d400b966630b2004c0091782002a13fc009177e002a13ec009177a002a13dc0091776002a13cc009176a002a003c0091756002a002c00516c6001a13bc00516c2001a13ac00516be001a001c00516ba001a000c00116b6000a139c00116b2000a137c00116ae000a12ec00116aa000a12dcb39166a2d3a12ccb3716662d32128cb3516722d2a124cb33166e2d22123c00b165a0022110c00b1656002210dc00b164e002210bcb1f0015084658a800a841b2bf400541f195f6002a0f5caf9001507a657b800a83cf274400541e5939a002a0f1c831000d077e417800683a720b400341d19056001a0e7c829000d07364138006838b209400341c39046001a0e0c821000d06fe40f8006837b1fbc00141b98fd6000a0dac7e7000506be3f2800283331f8c001418d8fc2000a0c5c7dd0015061e3ed800a830b18cc00341818c62001a0bfc62f000d05ee315800682ef18a400341758c4e001a0b9c625000d05c6311800682df1884003416d8be2000a0b5c5ef000505862f5800282b317a400141498a82001a0a1c53f000d04fe29d8006827b14dc003413b8a6a001a09cc533000d04de2988006826314bc003412789fe000a092c4f90005046e27b8002822f13d4001411589e6000a089c4ef000d04462768006821f13ac003410d89d2001a085c4e7000d04262728006820f138c00340fd89c2001a07cc4df000d03de26e800681e712ac00140ed8952000a073c4a70005036e251800281af128400140d5800e127c00240d3800e127400240d1800e126c00240cf800e126400240cd800e125c00240cb800e125400240c98006124c00040c78006124400040c58006123c00040c38006123400040c18006122c00040bf8006122400040bd88da002205ac4610011024e1ce800881230ab4002408f85560012046c2a90009022e153800481130a94002408785460012042c27d000101fe09d800480f304e40024069826e0012032c1150001018e049800480c30244002405f811e001202ec08b0009016e044800480b3021c0024057810a0012021c065000100e60318000804f01740024025804a0002011c023000100860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x654033462781420294124462587620ebc124462387d20fb45a84621917222fc12d460b8b8204dc2de45f9845208cc5d487948beb27f45a145999262166449345f383fa07da2f8c1ef03ea01e42f6c1ff04b117962f285e716a5177e5238a431482291412d85e10bc62d4a2dccf6714923da20c5c18b03ce2d4a2d5c1d716d6076a2bec3dd1689150635f86bd16a511a647284688a4b20ec12844939676132c30e8ae707ee28ca118c541147905ee30c825080631a745e4869a805f2acc49881f1127e2d4a016c94d128e096a015c74916a5009624c8aa8804700b40178b3f005600c4012802302f614945a38493092e121c1188605168508c659f848b046216045a04525804605ec015802f167e122c01680310006097400685df16761f2c23b84d909d62d0c3ff87f709462d042c089bb0a9616ac12d85b90c0a094424385250bda15f42e445ab8b9616ac2d145ef87ea217a2f6c5450a4a140423688e706a5150e4de85428bd7363c6d245e99bb2080c6ed45df805600c4011817b005e2cfc2458025005a16bc23b84871682160411886051685177631b84168bb7173c2e885408bb326ec4c045b18c3616c229fcbcb0b8d120e57288dd103211c64988bd7125505ee016802f00620094011825d02f62cfc5a38493092e121c24189c30a7e13642ea838f0a22149c2388b428baf2d141d284010a5d046e293811b0825058608b816104a1175640d8a7508f516ee5a283a50943100c2974231967e20dc2a5885f0b3e172c1fa417b894208c459d802f167e00b4018802500461f2c295817a89972cec3e585250dc2132a2dcc6a30c6e17e4332458d903629d451f4461903209420bdcb3b15d21844394872b08c21b8c0bd82290f6211dc24344a18462097400189c716761f2c29584a089c3140c23644a19676163427084a08b632b9c1fb85ad946e302451d458d96762ba4211892d124e096c40a814909461cba2bfc63f0ae317fc2fb45438f9e150a29ac8b50b1914be1ed8b448a272b941fb8a3689df04c409e85c288f33e5c13d8f988463008c012802d0b5e00bc018825d04622cfc0018479167e11dc31c84870a26198c35286a9167e13644e387c30a9216ac12d880f09de29e4297899b134e142c2428b5311c216b223cc477090e11e43028b4288f3271c26c85350a5e15c42bf853904c209942e04231804a008c23c85b10f62169c11845b1805a00bc59f80310006097423b84870b62098413285110a42149c5a186050bfe096c1fa82510ffe20d443045b1804a008c23c85388b5f1e843d882310b4d14d64e381310a6a03ec29c45ad928a24c2277c4d9138e1f0c2a485ab04b6203c277847b022a0e3c26f45ab826204f42e445a7974208a2277c25b07ea203c44c8835168617fc1284479805a00bc59f802b0062000c01187a10c72271c24f84790f8615244cd89a70b4a2d042e785cb061e11dc289866304b61aa44078485126225145a98009161213ba2ccc13b08f9165612f849a8b1b17444ea450790362b9428344978f42125a2c4c9b7082516165568bff156516061ab8bb106a515de7628eda8aeb3cb413c8f2e8ae73ee42b9456f976610da299c733167514c62b7857d0a6614c2273c4e71f8515ce2738fc08ad7290c5208b528ab3152c2cf441f8c6e186420f4543960e2c922a0cae115b22d4a29fc7cb0f861f4424d8b3a8a7b14cc2e1453b8cde19fc331453984562e741134537967e06fc0e0885a8a6b137c28887cb0fa22cec0c882268a672f242e245318ade15f42e1452f89d62cfc12d87ff1685145e5848ae10f922c9228ac8051685144e33181770cc1120651a8c1f147104fe09f848104b5128659d84a10dbe1082276cae509d914464e584d90951132e2658b3a8a1b1514280450b935226441aa447988f2127c4d483548a0f12644934481967e12040e9885a89ff140c12844fd8d9617da27dc4450869131e57784c689f32b942098423027e096a240c13f090113de35286a916a513d653d83da89e7225c5e6889489df29e459244ed9036249a275cb3f10ba303442d44e992922d4a273cfbd04fa3efa272c61d1465138e3e584ca89432cec24c8ae90941138630b849889bf136425344dd8dce1b9412844cb95ce131e30e87288933237c24c44c38d521a8c242842304b512be59f889f14ba217a255cb3b11ae108457484230e5e05cc12d44a98b7a2f6c2df44a78f8615242de44a58292096a251c6e10dbe0942250c729124e1b8436f881504a1127e3d085490b3912762a8859c824f049c128449b8356089a241c9910905126646e8250892f1ec424ac19f0451124e5318b4289231a545f78696891f227444f8b52891b16745ed859a891726a44c8835684631ec411844898286096a243c66117de197a230c4611675121656d8ae316a5120e4d48b4106160d52240c1cf04b511fe4978c17125111f60f1825a88f7223c606888c88f31e84217447794c62d0a23acbe508e32cfc2ff8251106a1fdc42e446f87ee0b5a236c8e50dc21544280446991c60942233c6db168d119613e846488c7182c5a144618db6108222ec2d7168d10be4c885570b3910b612d83f5101e2252214c4bd0d4e19a2213c94104b5108e49381c31259108659d8ae90e51107e13986d30bfa17da20dcb3b025207e220cc23d033e08b220bc6190d2908c60c88230882b) (ReplayFast.packedGroup 6 0x35e41a4c28f1acd0c8e68782ae851f1bdc1478373069234bc6868322851f0a3c6ad46f799ee1bbe6678ce28547318c151439b98c20a8a18dc39b06361bbc7e9431b86363f6a1cdc39b0dee1bbc7e846f786363f6223cc4791f2a1bdc7c5447988f23e7a375c6eb1f261bdc7c446eb88f23e72368c6d11f221bdc7c346d188f23e6a1ccc3990dfe3caa1ccc5751e6d0e5e1cb86ff1e510e5e2ba8f34872b0e5437f8f24872b15d4798438187020e543768e5a872b1c0c73443819cd639d21bac37507021bb472c43818e06399a1bace6b1ce50d6e1ad83750dda395a1bac7031cc90d6e7358e70869f0d3c1ad86ed1ca90d6e3818e62869f39ac73742b5856a0d3c3858e20869f001c717432587320c943858e1e864b001c71642f9872e0be43858e1c85f3001c71542e5872a0b943858e1a85cb001c71442db85b60e0404f8d3306b50b6e1478d5e855f0abc1ba834f064a34c2157c28f1ab90a8e17c86eb05460b9415782db0e091b064ee8b428d733e3453b8f8e8c67278430086d30bed00be0178b4688b3116432445f18be22cea314c26f010618a208cc27302a204bc08c4631800220fc40b87f08367052c0d945f38d461b022f2c6a70da1025e13780970106019a08fc1fd023e18cc31845df8166069c130815b046515c612e86b88a8709cc2b84129967604a42f945179482290c2f285de801300242a1446d84de11b2235c0090a2d0ade00282b6876709cc1d9441184e610421e5c3cb168d0f6e1ed8b4486db08a45c9822c84ff0db413f83eb08d51e3e3e7800914f22724592441f93ca107a04ac275012910de21b8b46886310c45a3443988722d1a398c73116751cb63968b3a8e5f1cbc59d472b8e562cea194c32916811e3600087f084f709ec543478b93fe2d0a13ec27d15fd1e2600288328f0709fc235440f9372103a140c001050113c600184f08ef7219459f477990c62cfa3bac27302310c9e1938b4086570cac5a0432d865a2d02198c33116810cbe1978b408c6b09dc31a477184de019a163c2c7167d1db612e802887c30f845a243dd87ba2d121efc3df168917de13985f683e707cc59d41f583ea2cea0fbc1f716750b3e1678b3e859b0b3459f42c985922cfa1f1c3e316891d965008b428ec7280c5a1475f90b62cfa3aeca0516851d6e42e8b3e8eb309fc58c475590c22cfa3a8caad168d1d365588b468e430024592450195522d1a262c9fb168511ce5598b4688672abc5a343d195562d1a1e6c433168d0d0e137850085ff002423942a7879a0f445a842839686298c22385f4808301042628b3e813f0d0c04f8d131a12174c685409f8e420bfc67a828305fe33d4390809f054e339c66782f90dd60a8c17282af0e0a0b6c6308b6718c50a0e6708ce505060a9a04fcccb013e33323a4c1910e7b098411947379de600b477a4733816202b412447299b121aac6c54727801211ca256c25d1072135c25642c18d460b02382c70518e90bfe17f8cfc8de71bcc7d947258de63ec2390c2ff19fd0a8e1518ca08dd71bac658471d90be2cfa38dc0b7033a1ba238acea105ee3a8a374c26f061a1ba2387cdd90e7e376a35bca6310c9023659f82c7011a0b220c7c6b7031e096c00282588e17385c1328e148e13379c6f48dd91bb637345d38dc48e0f3a844518ea28b531ca459d42cb85962cfa2b6cb3f059e2d9416544e3968a0ea41e4c40307b50e460598232863f2afc55d8b5286070f245a342eb86c20e241ae42b1829608ec11742ad967614ac210426584ca1f3459d41b3848208a20d8c1b303620922155c38f07220a6629585bc852f187434a4295829608a2148c33b16810a3612e84ac81b7138c59d400b85221c1c1468295054a34e414c830305d6002c14b82ab055a34646848d1b19960ac406d8ccd1a1615b464f40db994a32e406d8ccd1a1616a465740db998e32d46628cdb19da036c68042eb85d6335418f80dd19d10c0e18f80dd060633b4681800b1a351c1e1478d62852335d46b9870705223592383c2a51a6a0dc41c28345851e3582152c3450e0e0bfc68182a5060633ba383cd1705fe33f467a8d151a162e1468442ff854a33ac67482b1054f0a4c66842a585260bac66b429385fe1c1c38482a5054e1c1414947098546328a383c6eb19651c1663884db18e5001e71180071c491c0e72e80051cbd1bfe79089c71e451bde5a18f8314ce3e12379cb431f5e111c7d646ef9f9a09fc7e7431b9faa00247eb430385d6336c18d86eb055632da175c3030dde0a8c17546ef8dd632d2376ce4f103a39420f7c1ef16751bae656852d195d1ba603880668dc72cfc25f899109d51b7612d827504b11b4625c86688d83184c34d46bd914a1af235fc50f0e151af6455825a8d772d0c0ef81cd13fd1ae62a384b309591ad630f852d0e4a07ba359c5450a8e0942182c30511462cfa356c6990d16044c12d468f8276050c2df468b8d2a05c434c467f860e0bf412c41f983f22cea33dcb4508020f8a33cc447168510d621a8b468cef158c33ac7c30b79111e5628447168d19762e0860b0caf173412d465381660e3c1ab464f83260654124464d81660d5a325c3e707d62d42324c81b1261191e5a283ef028e0f72319cb7103b518c60fe811f03b918be07f825900760362316c1a702b60984113462b889208040ec42fb967e0f9c17d82ce8c53))) (q (ReplayFast.packedGroup 6 0x170c07c85bc926f01ec19748858b9a12ec4428935979e167a492c5cf0ba22d4a491c25b099e197248ec5cb0a3e170a025c02300961db248dc81b147d24660aa891784ce14e2489ca65168524465318609090d1d6e38e81cd0eb5243e14f828086ff2d044d4837f167d243601b876c921714ac25449098d46184c34b49078482052c1154755967e0fd43aa825a920b1a8c30882d08ef72cfc1fa825b0ffe1dea033c08300cd0afe3518603057e2f1c33448d184be2342481c6a304b5233649388cd126204ec12d42af95d20a4e295892681bb0a4c06e82ae92033a0474a41839b12060c6c548f191e22cea47fc52704a123f61a2831a81fb0a5c30e80fc91f736bc6db469d9676184434e817f0a651d2e59d86110e6205fc34e41a99bb21d2c6ed41738e5e05cc2d441a7834e06a412448f98336067412448f79122301c44948f5899e2242479ce3f0a2a3902478c523125a052439748ef926204ec4934245848a08e45a848ed95d214ac15681730e5d03f607e869c90af2cec39c885691d717dc12848e99dd63bfa473ce3f05163902469c26711a3055411348cf88020f8a150c2a105012336407893103a6225a24dc2610935232e1b583548eab1ffc3aa410b8cc2042c33348c997c6198a463cf5f1edd0a461488258918b1bfc37584e70f8e0d142b9831a9187182432f48c18e76096a134c26916a122fe31b863b04a122e66db8dcc900320045a248b5968a100c43948b189b21752244c52b125a108c24485c2915b270429584d90b79229659f84bb0e3a21a40888bcf0b45228e2848342913702a41b58358912b089c5c7822c896312c414648899676184439c8730830b06140ba8730910f171c5eb85c0910b12ec2e685a29107172c29085c291032d1c0cf887d888a0f32437c86f168921e659f84bf14c61d6a43bc527068521d61fd83e490e72d140aa852e90df0554204852e90db08e4129822c90d72cec30e852b15de16a2428c7a110a121a6088810d0b3d219e2e5850f0b41208e5a18803104521965a1860914ce1d8a431ca7707bd0a2e1458b4090c326144ca856a90bf29dc204888c8ff71fec318410996861d8c4018109021e197a42ecb3f07de00fc163485b83e62e2c0fa48578c2a1cc242ac79b10a318e43ca474594ee0f7a250c14509411d061fa87450e81212625a828c9087191432182509067051c124483196862d4c2b58a5b0ec920263f988090f1920be53786a90d3120b630585c10222200a415c25f04651ab6446889103821ab2414c6410c7e0942413c4b70519150e31f8542904b096c1fa8811112d208e5a1875d0ec61ffc303825a90431d8c0e885f4903f27644ed8250900f1fdc3c64805847a02a40c8823290072914523825a888f111422383d090030f745ca83e28ffb0a1c14047f9968e11140d284348feb2d04222807106510eb63e08b3a825f04bc3ba43ab875a0eac1244447888e2d0a3dac9d716851ece01a81570ed91eb64ef89e104a11d06247874107e91e9e4ef88150f191e963d2837f16811e964c98b3e85ef0bdc59f47a39e923d621cacf3d1e320e523cccef71e111e5e7678ee88f273b3c77147919d4e3af2385c0071d211c1673e8e908e0739f474b4387870e1c0a37bcddf1be91bce6ef8dfa8ddf0c1c6e446ed9b66372236ecdb31b9d0bf617e8da484f309e46c046b19ad236022d8c2791af515fe6b48d7a8a6b14d43da8ef88a6b14d43d98ee48a6b14d43d68ed08a6b0d3c3d38ebe869f0b943d28ea885cb001c3858e92800f14d4172834f000e391a29ac6ed1cfd0b9628d82e50f46383228dc4c30f3237da261c3730f2e37821b9c3070f26372a183c3070f2236d21a4c6a50d4e130a183c2fd0e0a369a17ec2b306e63642159c279069235f2147c26f00260c44159427986460a3c6b5402984ba014c01440a1933609e429a406784de028403781a900cd063e18388a911660bf436e41898d6206240c744fd8c86276c13986190c0213f2286c8df0a1209bc36a85270a19138606280c10b61117e137851b09c10dc613989e10dca15fa091c45f02450a4e1498370855f0a4c67c82af0dee3442191c29306461bbc67d447988f21bca3e6c4790f991bfe37f87cc8fe33d947b947ef9ec63dca3f6cf431ea91fae7a18f528fd33c441cc47e79dde3c123f2ceef1e051f8e7628edc8fc33a7475947df9d3e3aca3eece9f1d691f6e1c08e88856b380415a47d99c060ad23ebcdd71bd51f566eb8dec8fa736b46df400b801636721c2c00b1b350dc667c832285270dc41498cd286e3333c673431b9f8a0c6a1a2cfc51f95027e04f8d8485b7027c6c1400b813e002c6c342a585b635b204fc7d3068a0e141b8809f054a34da3e9c2db1ae11f4616d8d6e86373f2418d44e79f76139a379cfab0de51f367d486f28e4b3e9c39247c79f4a1c9223ccf8108f11bfe7bf84788dd73dec37546d19ef21b421cccf1f07310e5e78e83968aeb3c6c2ba86ff1e4d15d62ba8f328f6b3b843d9cecd0f5b3aec3d3cea50f4b3a3c385c6ed1cf50e06726838086eb392c1ba435b9c920d6a381ce45069d1bb6003870b0e06390c3768e528e071c0c730470b9cd639b215ace1305690c96708832485f3383c17c43879c160b92003c7a3070e001c704870b1c31001e0038e268f4737cc3cccddd0f2f371c3c9cdb10f23368c382cd8d06e7) (q (ReplayFast.packedGroup 6 0x29d42ee47ed968e0f445fe84728fd7044408385c48fd31fa43f6439987321fb21adc3990fd50be617c835a85b70b6c6cb49e7813e36623f6c9e70fd90e064f38f5086eb0dd447383811d152c561ba8e8695830dd474243979e1e0e5a55cc0b715812a4e0668ab8901b20345494a01968e06845004b13847a23e411649a5934a2d0a588c23d015205544154acd875e2b322b0c63b0ac1271e06689c69327264c5a248ed91da2cea3fdc9d90ff512862508b448f4f23743d346b78d6e2cfa147c00d051d15c626985709407236450148f7915219fc45988f693bf238c4ef4a55896e2952587c1a10c7a1df411346b18fa21ac2236c52908d9261e4c38b3a95ff187c30e81f904c22cea57ec45716752bee572847295f32ba42194af787be0fec5a84af5874e0ea41244af381561dc2576c7bf10861e5256fcb470c4a0f3256ec0b906a92b5e25d877895ab18941404ad38aae2b3e3df86db10a12b365a386c115972b942054ac98972096a487c3a7121d2b1e78683968d2b136434a43ab81720eaa55ccab91685015602a876c87e70fcc3c14ac5847e08d45a84ac18172092255fc4bf09820b1a55dc0a901b12ae640186070f152ace30085f6956329144098a36955f1a9c34d4aad84ca2252555c38f06bd2aa605b877093d302ac057824890b71fa43f5434186822d0202bc05700b207622bacefb00c727a4785857480c3216c59d405f80be018c0ec405d80ba01840ec4aa5803e006459d82610be12a6e2d08bc30b45240e353890295331b6436b82508303060412d43419de60d0477a43059d420c147514a93903e1fcc3c643019d463a841808a878e0e2cfa542cea1175e3a8a3ccc7990729149641e8524912326ec26c88908e5f26ec2de472d8e5e2fa43964a838d8e14a44514a818aa214243638a6e94ff2cec6e1870f1b9a378a4cec4bf133917b60fe85ec94fb0c2c222843a94f72d0c30285f482e72cec49c81730911131e2638b3a88432cec29486e1084129e646a88d904a129be46c8a698a520d0a532cb4315862692313c15d001a00d431347099bd21c246e18dcc94bf275c4018a3a94bb064431546278492189c3b64a5989ae18ec52bc4b30519295631d84ac94a3264425f859e8f4b1e944c882cc8ae318ec2b847539bb21d4c6ed42c9967e0b2c5d682c8894b05cc39784a51255283e1fb8a0e949f279c7a7479f8f3e297c3ac4a4d975a0cb2525c93d09e529262968926945f118c2624a2d9366249a28aca7708022b9451e428b8516145459f4a298f8216a2512ca251685289e51e8beb146d28963c58be50eb9288e40c878c944326cc2ea49df93be287250fcb3b03ee2dcc0f94a1d9076201a01dc03b0591285653a82d68c9326cc3244a1384ca1cc2508c9d7141f2b9455a4a0d865a0cc403882870491049e03a832c81db03b40dc812694133a347558ead0e0e39e43824a0586d60c3c1aa4a038aba21da500cae70a01241e05489068caf172c32b407f83aa01fc0ec49ff967e0a2416749fd89b217024fdc103020a2d4242ac7c310a927de53383de93db099413085c28ff315342d041a3968e068c1d887f90c49068e5a38445086e10e40d183108ff30c443fc4827873e232a320c55f0c8213544134971888a0ca247bc27704b523ce4cd89a716a52316537889f11ed1ae635c88c48fd325c43f4439591e625c41ca46d18d721b422bac9710ae91f461cd87d0870f239c1c340078736239c15180071d2d0d6e473835a89870e6c15184c31bf50dd647383748fb7239c3ed42db87360b6a152c39b054909e6151839b04f1027e1cd809e85cb0e6c47382a305c91c2e151839b11ce1c2a377c39b05461bba1b9c39b05460dca1a7c2a30736239c1a78ebc8b630a8c1cd85b08a370e6c151851a93d70a8c1cd84c31be90bf61cd82a305f90ace1cd82a305650c8e1cd82a3064503761cd82a301b90c1e1cd82a3060e373a3e9c00b0fa51bfe35c86fe88f31ae423c47cd8d721f32375c6b90dd51fb647987ec8fd723cc3f5439792e20e5a1ccc9711e260e624f4c8f31e7d279e4798f408a9f153c2a9825093bb269c3ac427188b60ffc1c9827105fd054e0998774829f053c0a9824893ab056c0ae824893a71b3c3648b3b04be08ba4e8c5e91bcd271e06784cd0cb91d5e2f284b90d4e271a3a9c7570ea6096a4e7c25b1006204451c49cd94ee14ba4e5c669138f2f9433149bf9d42063c75149bd89b229d444642159bb208546ed49b9968e1b6c574850086db08f41b649b59a16174c68449ad9996153466649ab9006275c2d649a988c618240ee49a593ae200c3b149a384b6202c2cc49a182aa097c117499f896626763d5866092ab3d9c4aa8f689333098404d822c932f0a8c1cd82b30e5217aa4c9c3ef029626361ee8bb707bd0bc617882f316a1262e4d9898093131c5474a8e771d01261e3958bf50b51260e2d6881b0ad629c45194969906a20e41284385938626cc2c0400b87360e144c18d77030625a4005498385b6002a0c1c1831ac923ce79c86c11e750e6e69584631a590a8e15184c10735239e47388f3167d25c678b837f1e2925a6152809e92cf052c20083e48ac31584269882692bb02a4465404d809a008c3b6495594ae295412d4953901a1e324a8c36b06bd253e2ae856104a1251e0e781bf126124f60e981c1126124ee019876c9273) (ReplayFast.packedGroup 6 0x30962d88c249893094c1194c479026291451e4c45817223e2392c191134114d623c87250a69309639485ea938b27143904c239106096a34cc0cf01a61a625ebc91d12452f2e06680d10d311f1e5a180cd01a2181c4d241c5838a1f1a5e2c7c310b9171e06980d10cae171c5e5891c93cf195c4e384cd135b2f5c2e34699900628f42d688110c2a096a08ec11d0ee9043e07c810f0d3121f630a85ac80932d1c185887c806f1cfc01b85a08047008c02448fd846e094c11748e78e161e423e3c8931796225a3d1c4d510911c4e454825a8e23229c12d45738e261c44519453589ce15cc47e439b9eae3d6c3d143958f8e15ca151cbc5135a308c4f3839511ce0a8c1cd85351e11265e61189ad132d1ae661286b88f232f143c84007984626b44f38006898726b461184c28fc72f143f14577978a15da13cc9ad04f11c2e4d68c230e151bbe4d68c230ddd0dce4d68c2306e516c64d685b08a3726b4611851a93d726b461189ea85fb26b461182fc856726b415940dd935a03722f5cc230bd50c1e61189ad060d1f4e61187d28017308c0058dad1b81139e61284e68ae730942b94c43978a3b02620cc231b5530fe6118da8987b2f14761453f8a7e170a61dc9c109aa2232541c54f15052e8e40d8a3c809301243b64439968e10e45d183cc96ff0d545bf835c98730e3c05983529183184c5238a3a81631ce4460403786fe0b1a014c037016200a261bc73306a521762a489c11106248a1a7cb3f06de2172172cc23178a26b41728791184e0d3a61ac5e91b8530ce4108902986337946d786ec974f2e9c617c077168130b65f188548de71bcc17c4c2b886630745b34c29937627f2356c60b0d59309e5428e8c984b3ed45788fb6978b3adc5a0830f1d711c266e987088e7f16845e285a4840f1cfc1038b3a9847367c0d08da093a32cec6e28dd113a12a963608aa49843034c0678813144e200c5a1403d807a0bd41644c1f949e3d7a60dc83f1082094260ac0d3019e200c5a14c13924a1ea45284833829a20ca606c11f1819304637b838694b315544208a58981b17b412c807503b9302e5a18a45144930264088892838307040ef8a26840b37641028dda912b09840598894980b09840a58241013608ca600c1c303c6289a29bc537144d11c64098a2703c611c25ffc38f013a0d5a5fec3f107bd2fee1288a790f192fde4c8837f06b92fd605988d097e726b467a89b505652fc62f681f8864726b41914bed9b72373433341bf837e07445134beb89b2270444c4be595823a625f1c6cb0d9a0942105c39d04160bc2191c9b50645158641e856097bb14ac4994bdb82962f4e1f783de97a3055441544f3831e13ca5e7c2650ede14e25d9c4a309ba2ecc59d4a3b9472302c51d436587120d941ab486b96761f2c4354bcd8476067c14a4bc789ae1554424467f9d4219fc7514bc385f2378c6fc4bc19d4223dc7514bbd977a14025dfc191045d0be64f382f8870f279c1c3432593ce0c923ecc9e70fb10ad64f382b485cb279c172470b93ce1c2a1a7c9e7069d2ef65fc847297772adc4924bb78a9626444c04bb58cf211ca5d9c25f044d2ec605880510ed92ebe059854d11591ab64dd86ac888311043c140438c2e18ca01cc039008607ba5d6c23b10552eae5a38b0d11ae14025d4c5490f3a1e5247dcde70e121c3c47d4a138456169c5094ba78cf22b0c0ea4ba589a6154a557c4d1155d28d61e1845714692dde5a283ef02960f723a5c9a116ee234234ecb3b0d3a2f643a54ba189b21f0c34548b39d4222cc75146678bd2378a0c0c10b0302199a456c7cb11592e7e22187829737210426b888c87e30fc44898b3e973328cc60d8a34972b1344459888e97271f2c30e87348f473dac7b685b91e8e1e8a5c7cb45119e2e442eb4b8d84ca10825c5c61908dd2e2626886a70d312e1635286a9078d2e0e002825a97032c34367885496f72cec13081f500f207ba5bcc1db03ae1ec403d859c954b18f42be459b9536166c2b38aa496eb149c2de4b73961a13745084b718f6209941174aa58f6208b250fc0c1018a18dc2ff861716c502060408aa483f708040fd8b50825b2cec0fe812d143d2dbe36986d504a12db630187390d4618d25b5c2650f7e10625b3cb4711c214024f3ce070f62381204fc9e7013e2d946bf409f813e365a5b2cd891b162e646bb45538aa621225b1c7ad11d52d8618588ca96bf08ec059814b0e912d7633c832c875b29dc2974193815216020a9c1930752054a197c52b02e5022e13282330a7206441d64087810e022c197429d853a0a02258c83d09612d6e5a3831110f9233e1d288ce96b32d0c3c58c030ec5156e2ad855f04a12d5e4e189b306b92d564bd835480bb09642f6807500af017402f805701292d3e0aa8232969b02a412085a69697099426c86988b4f169c115482b832220aa5a4c5490f292cf646e84149283238416a44e9928213a259cc6a30c0a199a59bc9b713860d5a59ac07703a92cce1b38b3e966308f40548228965f0d9c1ae4b2d8972167a595c3a707522ae2594c9c112152c9e0ed8b2596e20772591c0b312312c8625985a4963f2d041978b7106612c7622587828faf08a45be822e8fab1f5c3ea8dd91bb637446e28ba71b852c6e312843096332d0c56185f4827b167c09e859c962f08f40cf823283d717d40f587648bbb)))) (q (q (ReplayFast.packedGroup 6 0x942393c7c310a10bd61c684550e4d0bbe5318b3e84ff112c13f42698cae2a6a100cb3b032e113c10081f484130bbc17a820884ab24e4244420f84aa09a2104c20f04111a8648186a09a3b1a9c3324bdf87e20f8a5a4c52b1675015e2f6805704b116fe2e28bdf0b7d2be63d08b4887cb2d1c36d8af8876b05541f2426d84da0ed268dc52d167934664e1838f02e5013e12c839d009e0bb2682c27d16a5055e0ab8d04841f084c10782589a2f3ddc3754d158572096a689c44f0c9524ce5a18605148e1d92230c4611265344659f852510f1343e302865680e70e341ab405780e6015a686c527124d0af65208a4305792f4e0a28bd2849f0fac1274d0b8f820a62684c3f714452c5e04d8b169a0f299c1f14c37871e30da682c1510491340e1c4864a962f05541338b16864b378c1924cc195823302680c4bb0b9a167a67fc5d301b12d3e47c8b4e99fb3abc3f14cfb8a9a171a67ccc110e1e082a67bc7071cf10856746870718c106260d48215031133ce1b78b7e99e313344854cb9873e32e2677c2650a7133b611d88f90fad33ae26c872e925b24b4603892a88872cec3df86c3088533a64e0861499bf0ec41d78cde99cf065c53e48b1938222c2672c81b138226f2459c6f311660be2671c7c30c86210c2ad8b748a6714cc23d455389ae154a66fcab91799279e06689e68bb3158c2ec4cdd9df60e5a66dcab90b29336612f891c8d5b1f0c4dd86ac99af02745554cd582962d3234bca170d2d334e58a8e988e733bf41cb4533902a210a221cb3b0c221ce4299443f908623aa0a3c443087d04760a3811c943b207c50e825099a32b941e184fa999f1ccc5554ccd8c221cc20bbc80304b605dc5ac4ccb84a2207c30085f496fb052c5e68b7d193d0a5e421825109ae1efc14b4ba3816e02e43128b76868b2b945d1431b868a0c6a664c61d18fd331e4f4873c998b2e845e24bd9918226dc51d89e71106200a444c9b70c29043e087825a8a6714cc5ec8888977301245dc84fa879b2ee41e64cc381ba15fa660ce99197f3abc6154cbd9dbe1e4a65dc30b19730d9c5bf4cb7862a0c0a041c0830ee113ee18584fa996b200c48d49fb888a01dc0ec443f887e27ea659cc110e0532c626c87cb165132be0a08c9e995b39dc61e4cab80f610ba654c023049131fe577881b173131066d78db70dba31fa61ec7030e0e31da105cdaf06e6304461a89ea8413082c10482f0831306246c44a1f8c0e18d23d1c8390a8e1e8a406c19f16611f6606486df143d189e06180c71019003e008800f0c4d0dd63ec8374856b0ad41ba47db8fb21f6a273c2b50fb50d1627383448fc730f43f14c3f987a3b62615cc3d1dad0b6e16d8c40813f027c62043259bfe0c92602cd95187d2dce46b8b72976706845d94b1b96362d1a01ec03d167d2fb60d58c0497b730ac5a34bc7907a2f1a5d2cbdb16892e063228ba4919f233c5a24b4b8ac62e02549c0d115252c4612f8b4a93a706844e94a7f83222c4236bc4db04ca037c2e04641907219022a1c6d713b6186c2a1412188c60482377cbed14fd0e1e37783868db32cec36c85290f7e131a04bc4cd0b8101b6036809694530c2c1b583548c532cec2958a2885370a6c140407d80e218a2035c07d00d527ae4f58386930f2cec57787bf130d1e563df86c30f2901660f7805903ed1f1657587c49923378c3794bed99222fb2653cedf1dcd279e06789e689870c2c16a42f989860be2652c1a10ea1328e30d82ac977f200c51e491d84762efa30ac52b15de24742e18939100628ec51e86151026195a650c5510aaa094264fc23b033e08ba64ec36b073e0d5264dc191112926b632b89ad0cb9326645084d111311ae67ab8b431e8a16e435c4c978f9e271237bc5eb0db91bbe37785e90ded1b461858b2e8a6b1bac3688534992b149c29e4c9396762bbc29587cb130f18744c34c439d5a310a648c8b31bc5323e32b86b30b4522ce3878dc4902322cc1c341c59022071451e48a7914e195a646ca45102228f2645c9c704b50b3616982cc8ccf199c59d4c898982167211bc237046522ce63886f68e273a8475188b30e25321e40b89bc990b1ec41174a0998862a145044c839d2a31da640c25711f208ca63fca7f0bd2378a0e2c1df038931f66fe832498f7364c61f4c7985de27fa0c4c1891b1531de7558c42857b0af44014c75899e223a5c3c1d7170e0762639c5eb1b7131c62f586ec8b8f147c2e347918e0a2f043c84c6f9d56310c7694c31900628e253fcdb91b8629fc6e68c3098db37e417c4c6b8bd636e46e6406b80d61dc25b4cce119ea26d437742cd859a2cfa463c34b058d0b361678b690599146e28d83868d731fbc52788c70d71245e059891698d312ec38e4c678f7e2412632c6a30c0a19923d9c05101321eca5cfc55b04a20e0e26a828c849f093c1c18b9e98c7026c11e8748896313242584c618e0a1e42363c6c50d8e094262fc4f70201081e6ec82071bb51f163e2872098bb136c3b64c5b8bfe1aca500c19f0322280459d4c5989b217725e5c2610166089a34ccbcb0d31315e30b85f6958b2b141194c55800617b2629c5e504b522a640888a9111d234e05988d28c071a8c301866898a3095411a822e82e305c41544c4f8166126a626c6a70972198a612cd7718491a6634c8bd69897068436d822904750d8e1c5836306ad) (q (ReplayFast.packedGroup 6 0x25ec4b5835112e620dc60d8b3f168617fc4f08047088e0aa414086a912062074242878f005d09fe5a180a9004e159c4b18a9b0b9a172c4018b4713ae2b9440d8a26847f32b459f41b1847e09fa0bccb47024a02a45a2802712f625ac1a8896312e60d2c2b381b102aa10240bc88370f6a2d0c59f8b471536172c2e680471006111c50083c505020f541818abf0cf20b1c24f8c84836302a409280270ace0d441a58b4312c62d1c4bd80471536172c2e68b4512d625cc4eb880314020c0c33c8b410362258c54d8b470b9a172c40189d708020b420d8c83709b22cfc14383c50ffa0f5455f82c7093e1ec453b83d907aa08bc1678265115206c2223c28716810e5e1cb8efd1d961e4a1e2c4d914ee20741e2888f144e28e42ed8613114d06c64848656824b2d0c05b8b45017206c4092867912f625cc4eb8447088a2d02223cae508e506c65a38625036201245a042dd8f422fc2092c0b9168a02dc1a882dd03422b7c55c827302490c0e2e685cb1006275c2e88473144a2b8456c85db09ee29b452d827b134a0734687404794c22af402342d185a2289c2d688130c26195a092c96b1082306c092850685bb2ae413980271406306a168cae5168d0a4e6ae8b4083d3275c57d41d782ae16ea0afc94704b504c6577829282472af45dd41218c0a0aa208bc90305a102264ea852e80cb2b9449840478f5e1d62022c8b704f5009e05b80b900f625ec1a88973069620fc41b8841168a2cfc5a080270a12306c1398ab9050e0ca433c80470ffa2074022881f1685011633c80470bfa22fc3628b3b008a06845b7816b168e2c6c18183c31a6a2d0a022c6190bed009e2b3896b016613640228837168a210441f80b7017201ec4bd835112e60d2c5a180270d8218945a38a0114ea01944b9896b12f620fc41b8841004e1b045a280b7017218945a3867915ca11ca032c32d0652023c1458085157209cc032825103ae045408b84cb0bda14f4397850107a2000c2e885cf0f9e07a455e88030bb620c427b8a5b04f6181438840478d8218945a38b6f07a1009e0598b3f168a2ddc5a083511102159c26c804500f60d2c5a1802702be22fc5f78d4b09ea045408b85310dde14f43978b3b0b9a15ec33e865f08c618144eb8b41088e273c1948153008d009e59f8b41017201ec1a8834b004e2d0c1a889d71101009e01381a111f2111c6ae402796862cfc5a28b770ace02cc26c8045004e09cc0ad82511a9613d408a85310dde14f4397875716722cec2bd89cb090e19b42318153139d009e2b380b309b201145a08b3f00f60d441a58ab9050e0ca46aa8679088e1fb40b08b3b167e2ddc26c8089167e2d145bb8b4307e2352c6838219004d022661982a8808f0a1c55c40458b9604c42e2402794ee2ae459f80a901720d441a588c7059e0a040138abf008a0b74044881d008e17b4447812303ba23dc00e8120935f1ec43d0822c927f195c6b140a1927e26bc0504d7388c618040ed4d718c1a17ec21f4d6f8f621c926b6c8a109e135ae0698d609ad3115c67342919dea0d041484d678c0a26926b1c91f124217120c0c8210301358632b825b0a42171233ac4d30abe19d26afc9030cc902465a0828913fe024458f40e181c203626aec2870651356e5a0836b00de0ca214ec2850539049e5a08449067a049a5a7c23d169d35661f782c89aaf12fc3d7859e9aab2d04222830b06510f961f28b469aa726a41414d518f4218e43ab4bf18c722ce2410cb430c122b0c41049b997e22cea1f2c3e5183a26e26a7c6cf1a9b2b0c3a84d1388aa344a56acb4502a20ec41ed4a7b95aa092223ec9b315ca206c46b88ee8387070c0e9888e873b29ec23e875c84130e741048075170d10462ff84108c4319e4222874c823f064411d811e85ef032c066862105ed299e5338b429a972d141f883dc887319e456184388f1306fc3c44d498b4a167c03d837f0651351e31e83dc966b08f4222819f1669252e4a1894b16a5180e3d586029a8b0f0c57484309a871fdc5114d418ac234fe20f82509a7b26444424d3b834206ac2054beb94ea2faa69ccb470d922b9c2054d3780f60cb2151c2a31d9534d653a8b9887671b941d94d33936613b2698cefd00c517c609e890280b70cac194808f04b2006402d85f085df0a2c14385f505de2d0a697c20304f92c663048b1899130fdc12884690c610b1e19482c700f63222696cac3149b235c508433394ee100430c8a3280bf01d402f833280ab015412446c58d8a315a02ac14f00a90cae5a08a4d065523ee6db89d11ba623ea664ca75199134ae4e189b706b11bbe3e5854b09b21cba183c3230fa235fc63d8db9060e1bbc17c42bf8c720afa335c4bf14c619aa694c36b19ad349e3668342830f061c5a94d0590060af426785c087d30fa41ef4c4187fa0f7a56bc8a115ad22ce1b988b293d737144f54c35976209223a1c7430e81085673b821496cf14741a14807902e201a327c00d062201c43b8413396760924327813303ed07d659d8197084a07d24cccb4715ca2eaa379c81b1382223228fc30b16cd071e573851f0e6906de0e381b70fad0c7e18f8d048bd708f40c8899885f30c8c3e88d7f18f615fc2f58c411b5e0dcc17c8c350de534961f789669a470f0c22b8b3b0a560952690c9c3071e220a631c9d518c5347e25e89ca927314945db48518c82) (ReplayFast.packedGroup 6 0x43a0b7cb43148e03440668ae513ae26ac1a2816f168a252c4d245258c2634d21f9c8d91a190cde5a3845707890c0e22583f2848f32dc5a34221850a0a6a0b8cb4502e20ebc1d88ab883f30944292869c82ef3bcc19b8ef482e302cc5a281770d822d0c111821f0aca2d1c0b887810eee2c0c5848b2b168e2b944e085fb1106091c1108a43156e2fe44c187510c3e1a4c48585bd167614b448a8d2f03f105c65a380b3168a05dc3608b430aca05c459f8b2b06062af455b85fb0ede1c9a181cb47114e0f0c18187a30dca12620b8c0b3168a05dc3608b430aca1abc5a38ae5168e235c05989b7168a15940bb86c116862eac239876f0efa1b943738abd11062cac40d828d08d6322426e8d0517f227d44fc87f3146e29dc42e843102e11abe59586af0e4e2d1c5a0836711c20d744e188dd15ca1dbc26e88831036135444385cd1006289a357cb43168e2b9436083030a022af455b876f0bf72704235888317f229ac4928693110d160e2c189ca85272d0403b8445052506561d389e882ef2d140bb8b47075e0ec455c417782ee1ddc3c28b4516561b045a1856515ca2c0c58480b9016e02cc31281950bf6184c289839d09b21aba2fdcb4516561b0450a451395ca12642698887135a24fc28b81c118021e220cac1770eee1e1420b4177968a2cac3608b430aca05dc06080c50c3202e405b80b30c4a2d1c3e18ae5032a1b9455885fb0786140432b89f3123e144a1e8cb470dca26620bbc3d1167e2d1459586c11686159405c80b7016618945a387c315ca24843e189e7168e2b945a188dd11be126442184d3110e040435785cb184205da490c3030a021df426c86ae87a32d1459586c11686159405c80b7016618945a387c315ca2d044f3836707a230cc24c88e109a60d7444389c30b9619d4401892098671b043e18b4715ca0c0c280877d09b21aba490c921144d1abe4f38ae5110e04042e58803144e204c12d88c10d5e29cc09143d18f86279c5a38ae5133226dc46b83d111060c0c4018a271032204c26e825b09a623044438a6d02452f9e690825a8ebb1d745f3876493ef10244fb4c178f86279a49fc813127d247e490891f0b852fe64e08d0506892f4e03d8d549147149c451441b83fa106a356c4d90d592676287873e90ef298c304899c8d8b118c154456d91be21da165c2cf06fe0b2a01bc6c5006d0b2e16584c10ada167a314cb3b0db618a21bbc37703f5280e2848a028cc312fc3304ba194ee011a262ca63098924463cd8910821f2e840874bbb8f86158c6754bb984a225a42234b978c7a14ba5c8cb3f07de00f25b3cc030e39170630585c10222096a5adc8bf18ad1c4630487108e1f0a2c5a1880313ae1e2a103cc11040e1c3a5a7c9c11a152d260a6890c96331cc409c85a895f7158c4dd860a95b3096c48181070d352b5e47c8b30952f12fc488470f8e1e1d4c59d8003040a09623dac39f06ce1ed2264c4c90d352a2626686a702010bd6131840505e929c65028b409473136c0298a20886f2d1c5788aef086e06ac59d4a0191ae1d624ecc251102a2fea4e7cb4507622002148c73700060a42115c2650f7e08aa4a5c3f114ee0f82463c8c7168d24be1f8857c8d3b29e429840fd9676131c2918aef0c3a1a7407e825b1006204c51f48f78c3a166448d48f58fb20942463c7ad15860f0a3bccc030ef1101e1fe840716a10d661c5836106b122ce30e86a09153228447a48a78f0a1df41e148499676128c574817283e714b429581f2900f2b94493428d89ae21042aa863b09660a323f6cd6704b51f16132825f169216f23dac0b315551e3e58c8b428eb32b941818bf90a011d0e031872f997a3bf2396c9d716850f365a383cd08690cae4a5832a8e2320a433046ef968a0ea4297441789b229d420b446b94e2272423546c58982169228cc5050a320d0a09dc14902761caa336c839109106a62f481a91675193e2a589b70a7916fe0a1813b0b7d18ce2968d328c1b0d9c19842db85b6362404f82a51aca2e5c6c545f781522d3a17cc8b305f1176e6658b428ba308d46404307874a35a2048c091167d0bf617e83068b0b055c61a457b818e34222b7c7a11add086e10d8742834b0694327455393b2201a298c9d91a8513ee56b8b3e893f152439344478c8a154a218cbd316890f6627d8b4687ab2ee45a343d194e61f121e2cb470ade10c21e1cb470e9a305c1e843b38e5a2cea1cec585168d065632183b280db0654036429185223bca181cafb168d009606180c9168e2b9401242d191ca228a0d3c1a711a10b365e382510c1a18ca163c80304b6204c5134179850e0b343fe41258a062d9a023cb450a5e2e441f1402f9686275c5618822804f04940138047106e2cfa013c2d102f202a40138567016e02e40178125002e0d445a28a7b103a258c54d85cd0b962d0c401862516820b1c4eb8a7d0786289a168c19f005d0b1e3128b5a84ff29d469a848107862c6a0bcc0b701722d140178625175e2cec0d5845714fa2d02023c287168100be0178b4502f209fc59583e307e214bc0a5863d168e04940548963004e159c54d85d10b9617344bd896b06a225cc41b8b3f1686011c2238281103a21dc2938349124e24bc1548a9715120e7430281cf0cad00be5a2817904fe2cac1f183f10a5e052c31e8b47024a02a44b180270ace2a6c2e785d10b96))) (q (q (ReplayFast.packedGroup 6 0x186c28348b3851629ea22dca750f7e22ca14bca75052d0bfe22d82fe8af7032424c857a964b033c06587bf0c3a159219bc337168d1cbe76587970e5d2c765a18ac313ae00bc12d8c031525041e083888c961712fc09e4a09941231da57cc8e1168d159e2b38557044d2bae009800d073e0b522fec2510bfa2d6a044c08916892a8e2228a49874a10ea382cc771886309c3824a2f86de335a30bc64317510ab659d87cb0c2e0ab2516c9b7053128465778bdc8ee302b452487708f072b946a74755967e298c3aa444b889609341b4878293eb270c4dd835c93e70fdc5a349dd8dca1f0c57c469794161a5a315c0770c55271657484a30a0124d649a85a2933b2e245f48aae93331ec43cd822c929702ac03e43c595e22b941e248c3871e02cc185835e81e703cc07381008e8f0fc41f78b430f56230a176c74704062cea14fc29f05d91ae63d0894a877b3ddc5a28b47032e3e8c1e586b883df0ef40f74337874a0cda4c1c7c316162bac4c143e987f60fa24c1ca731389252e59d8b470f6206ac5a2814b0fad248626684f08437136410d483d93ae2d0a2fbc2670bed023641e8b80807f2cfc01f83ef06de023248fc14b0b4d24566bb87290f11236e47d8c7c8be317c4331467b94ce19ea453c8db1682111421a437f86fe0d52450cb8b1911146612b823687ff0fe41ff8b50863b239428c41dd89ba127a0edcc250dd9006e59d801b03fa26e403481db063a0772118c56b0461227e5fe8b4490bf20645fd485d8966272a423c81b14ea2e6a3fac81b14591f7e5a083130fe91f763ee87df184e3a623a0c81b17d517264dd8817183622322bfc3230afd086e4e085c88057227c44e821b00561d02421cb3f07ea31a43bd480b96861ffc522875c8d6f2d9c35b46678cce31b227dc4fb114212ec5b347a399762cfa3c4cd7f18f51d763ae8b428efb2d1c1858434818b030406280c90dca35c23bac6c1074a289a3b9ca77172d076603b81d913f62ed23b7c8e111ae30e23b0c9d713311d6603787708e6b052c0598c4b16be2cea2acc6570ab11c86129826316a11b1653b8ba48d7b26cc40a89268d6b202c3f98bfa8d431a9c278469d9ba2379a34ac7bd0f9e2d4a337c61116d91886746870719050a663e582988acb18e4350422384462d0a28fc6c107b913a62318b251ae512065a2862510dd11ee595868a886336bc2f4851a807700ec2f642ef85de2d121e1c6570d5d0ca633c8c2f06510bbe2048430857b0dec58e427f8d8229dc1db8a3c844b1b0430f83bd146d088e2318a2f183a1d920e6ca470c26120204bc803057a025a0b8ca45148e2f5a0acc0b304fe05c45a182250aca02a44e082230d2a206c4eb8ae51a96273434982d710ba195c3b787610eee2d0428f82ef09d228440ac8171039a21bc13f8b4304461a545728225139a1a4c42e87770ede275c27483c3103627045a28565099e19bc23d8ba3167d056612d8d610a42039c24c81590bea1884145847f1a9225344238b33066113a60b881cd10de09fc5a182230d2a2b9411289cd0d2621743db89d7068a11ac40d89c1157a15ac34e8b4304461a544eb8171044a27341a28abd04fe2b94349885d0f6e2904235881b1382148427489288d3b096c35e8c7485df088c34a8ae502e2073413f8b43044a2734349885d13ae1edc1a28a410a5e11ac40d89c1168a217c26785b704b60bbc55e84e912510bbe0b881cd10de09fc5a182230d2a2b9411289cd0d2621743b789d70eee2d044e0881b0a5e2d1442f84cf04b611ac6a5834514861d843db88970d3a2cfc31083670b6e30ec28f8a11093211fc13985ff129a2ae417783308d3b123c55e89dc8d2b05c445a81cc844705c41118049168119be2678513111e1dcc3b0810d0226272a289c0cf099e170444744f58a42170c0a1892889bf26dc3e18ce519d61364420883f0a4e338c20b8250839b05c40e6822300922d020efc69d168107360e68b3f04fe137c13f8171044a02cc0ef44df81661f0c5a189d715ca217410fc8131802070415b41df968a1a2c5e289c109b2203c27a847a839b0734112817107b629dc5a28baf167609fc5a18223043e15943c087850eee1da45818b0901662ddc3ab8d4b0a26100434a8bc51382136440784df105e221c0e1888f0a5a1ad4091892503be0e8c5788d2e839b08940b883db14ee18e43378171168a15945d7827f044a18e41ed8a771676088c10f840101662d0c5e289c10f86127c26c880f09be1a544178887111e1ad40ef81cd15e21c8449e812315462892337cae51686275c64680b31989144e059827f168615944eb8ae50822144c62380b304fe05c45a182250446159412d89ad024a134c128800110322ae45cc861f0cde1b143ba47278eb22d1a357c79d13391a7646b88db110102060408b3a820f041c44b469393ae3232345cb45080214ba2fdc52b136e108a2dec9b7026114ce12d80b10a461cd221bc9c3136e1b4213fc27f086e05c4112853302e22d0c11285fa8a672cfc0598b45138213643e184df0a4e22d429784f50d1610042994437968605c433c84368a4b30741a244379036291c3098a750a4a120421b427f84fe05c41128565016613643e185bd110d09fe0b88b43044a088c523881b02de2d1c05c80b7168a184c13f830b168117ee6a5899305b916f65a286390f86035406884f5116a) (ReplayFast.packedGroup 6 0x301219dc3a518622d0a15fc30b06ce2aaa136cb3b1b8a17a44084231997e262456042239b9a07962f48bc280c71cbc03141e388a611345a841d794c62ce44818d1f04b506e603b8970835b09b459d41999d0227620bac4c51685055e31c8c66825f1e6c15f403980722d0a08cc9c10261036e59f8b0b0bdd02ae0f2892a80c326444c54039815615ec41a8b3f015601845a0830b06ce00e41ae40ab80c206643fb8b3f16820c2c1b3835d1386321a01cc12f138600e405540c99d061c0a055c9e30186032428385211006289201cc03901b6270c0978b3b13c6205c5458a8f0f1a21fc1838a33147a05d42cc4039938604bc06d8b3b0156278c40b8039076205440d6811903c6118c44681b90332352c11185f5148e2a2c2cc40399682000405580db1676055c4e18b3f025e018440b830b19760b5453a888d0332278c000803903ae270c2df848283af200c51e8a8b144900e659d81d7026a115c12f8038825f29d409741e394ee2b520abc15519b504be5a0881700c2078c1858835167e0d9c1ae89c31976133c4478113021a0b5405581b901b62cec000833b07e20fbc1838197016e055c0978817099e223c089810d115622bc4f180c3018e152423585130f6e1e8411889cb16062af43b58a0e825f336c4d083b10f6204bc231865e86770c2c59f82d5139e2ae20f1c061102e041c4e18c3f167e2d041858b2e81b7036c06480c3093105be13287c1044d036e2a98b3f102e2d04185836713ea04c2030c0c30192018459d8469102e16f2030cb41102e277c59f83670192030c23487fb0156000403087df02ad018606d81a1136611f45a0830b102e277c59f883f0192030c23486270ff602ac4f1816f15ca1adc38c8a910342032406184690c9226cc23e8b41061629dc4e6889f083a1094306806118020cec62a4061886a01845728d1a82df041c401834518062a8a06dc0c901862d040638c8913c6078c5728817107e0324061846901562a3458680db116a21cc0aa816f14ee302a0f1ca4d13e20c1c53a834481b705542ca800107622ae2055ca7509b2078c05581a10356036c59d8bd50c3a1242055c0ab074a29f45a041e381560e9422b83c11676187446e8a7509b2278c40b848315ca270448d81e3172e23bc481869a8157030c06480ab09ca124c05544e58932031c064881713c61e343658b40892706bc0cc881713c62d0c2a98b3f168232ec53a8ae5142a26cc5ad41cd95ce1392055cb431682031c53a84d90b9202ac4588b3f102e0734061849313c6000418584c306ce0d744e18c87111e06e42a68c45148a20b432b82650f8614f405b80ad0356275411787b119ce2bc42908d351886268a622c0c30926300c6734c438cfa1d5a055c0c714ea13642e483b1000222c455c8b3f09862d02035c0ab033a01aa61fc7f70f4d043e26c810f13f92a1e2a4865c8cff19fc5434c3599fa30d43f140a38146209a61cccbf158230d66138e94900f26e42968806953701ec54d4c33829608ec1194c2b84ca1f0c113404d82ba0132602c72918e519863048b428c87298c33040438c86010a5b2c22f188a14e2191c32318f630145b2857e984b02cc1338226981726cc4664c0395e2115c51e4c018fda2d0a5fecb430ffe302a20dc52d1676097c20d4bab8dee2f0c4e285e917552fee67a89b50b6119960a08cd8896f298c25b417f8c0a05fc3324bf982b208ca4a4c8d513a109f613e8949128a096a5f5c457032e2a8a5f4c9d70d822d1c0cf804916812f763d58a968e2315fc63844b7896e1c425dec8d90fe92ed617686349757370c63843b79a960edc44f4ba3967e12fc4c8871c97032cec6e285e91b9a0c92356c5630d59037606e8c7b180a2d946614b1597022452569c72918e5236e3e988da856b1f4446a87d513a20ad2306c60d168109e65c0827895833ac46154a6b9d6230fa3f1ceb10fc51c2e3858c428fbb2c543ee49e5962a3a6a4eecac10fb927665608e9a938b379463642db85b636ea4cbc2db1b79002e16d800a813f027c6dd48d5813e36f23e8c09f00151b764cb86dc8ddb265c37646b1932e36e2191c3230d611e8e19187d081bb0374358445b8c72116a35ac6b504a105e60bc8b3e8d97306c3d146178d96185a31fc63f13b91b1e4e28b468bfb1b1c2fe48a7914e2d1a2e4c0c90b91144e066851285fb306c4ec42f985fa0be235ecb0d15a518064f28a6a87d30fa45a244e98c0213a20f4c1e9168d1ade46a86bc8abb1adc59f431d8aba0c723b0c761168d106e20d8b3a95a331e459f479f95a21e7a538c8d714e11f1613387c4940328045a340ad97462d1203ec0ad00f915ee061857a93c32ef45a34023815e057401140c593c203121f9c9b707e5154e41a8552888f20e4223410f8c16043a5d4ca0303f120ee40d88cc8a6320ec46a8530931720dc4c547118f361c425c9c9d71a712e2e355866291b71f5446d4b898612275248fc241123d0ad663e82b491b7236c15a4b8181ba1f4234ecb3b1b8a17a434e4b6d8a562bbc5c940659036019222ac45503f527ae32187c3082d125611d849491672074459437386e627aa10ac215167d01f6186807c8f4725a43d14aaf94ea2aba0d2c013034929ae30c8a14912f123c5a98a6b112d2d9e30c837086af0dbc1ab4b5b8c26233608388cc966729d45c482c104b527ae67c89ea94f7)) (q (ReplayFast.packedGroup 6 0x1c1c3108ed3168e067c02483af07622ae42618b3f07aa29d43608f4506163c1c76f8cc911822acc3f38ee716761cdc42d89d919ba0ef2063c0c701ea23d44c984d90c0229d414685c90a0d044608885a481f716e47b740c7818e03d452c80fb0c7a0a8a07dccb11676064407d8c2b004e339207dca5901f50a8e46b89bb09b229d4572881b0b92141c30c82a281f7136453a85c90bba141a063c8f516822d0c07a8b4506ce02cc07d80c7032209845e5807d0c5a26bc31e815d13aa1d5c1cf82870a6a2c7a063c0f511ea2d045a18b4511ae26cc52c8b3b19921f6457480c702ba056c1cf851f04de01c423a8815033a1dc2063cb4301ea2cec57480fb11ae296406381a1033e14044bd8478818f23d45a08b4301ea2d1459d8cc9131202cc29c825707ce03ec0d88a59018e0c2c1cd40c794ea2cec5748cc911ae26cc1b3835f07160d040638857103628fc4bd8394818f235c363883f15d211cc36380c70f4e27c451f453591ae26cc53a847d15ca01944018b050059147e0ae89d515ea00044c58a6b04a111e653a847887372cec53a8a59073625ec23c439b95d2235c4d98bdb08e61b1c41f88150d6e1e9c40488ef119a1c5c38689f913e20e6a23ccae911ae26cc42b881b072a28fa1cdc9030c690e5652388cc8683078c55140fb93ae2d0a07acb4311ea03ec5a280f502960fbc28f8993174a29dc1a0418983121ca437b434189b208ec658834511822cec52285a7123a195c2a68265110d03d65a08b4501660d9c0a5864d05aa14e418480f5121a33b207dc0fb16890a8e44785f300ca23bc0e18ad881f73ddc5a188f51d96338407d8b4106ce2dec4da8cb11b8a3b7c78387a31b5e027c54788fb1be231f46db8d771aca15fc3948bab115e3a341b38b7b19ea0dcc4558ed30bd222743cb89d9158e236c3f085770fce1e4c1cc8d310b7222c41c08e7905463d344f18f6f0dd614d423c839b06360c1c1ca42a39d1a1e641518ef31dea0d043cf489d9d1a22741724b7b83222f2c03e8b8916fd03ee59d8cb111ea2d041b3864d01662dfc575830913aa03ec29c479196820d9c7bb8f450f212d6e2dc89de91eb22c459f447594b223d206dca59167e12fc53188371322121c30284750aa2036a07eca7513ae03f2252c0d301962cec57484990a4623c460384a4963b172c39f445f8fb2117a4edc38b0c990a5611d82948f232d04783881b15ca3b2c7468355070a238476f88ef0fce3b9c42d89d9158e277c37f831b072a1bac7b789db1e9615d469883410f221e4a582c61312352b0630e8a7509b21f2c248445f88be094251fcae914ea206c30e83f7147d2ace26883850ba911be59d861d14ea1b642374aab9dbe1f9c77389d913f906266e18dcd16762f0c0c48baa951f1e8c48a45fd94b217f248bc99713a107be1dc81ee85ff0e3417f414f829e245a545c395063529ae40e865e8fab3b4c5638ee70fa9197e574865e91ff1c4c63043fd968a0f9c620418383060c8a13ccc1f0b7209e21e4c15507910ed61fe83b4822704340894335866a0ce45a842798fde23fa08cc81b0231060e0c1878881bb03740c1827891ff273c7b78a6b063515b62b682508a0f270447f85068fe31bfc3f84a6b8dd6263a52bc3950635293e7a589da8fc33a343f08cf713b9283e40a82ae93fb216c56387ef183e1bfc7b787f186361bac1ca438187021fc24f1c3811ec1277e52787f093b7293c7b049d99dda3c023f3ceeb0fcd1f567758f008fa31f443ea400b80161f523e9c7d30fa91bfe7d086fe8f9b3e843e643959f420e524e7cfa30dfd263e7d18394931b2c345a3433b8d820cea42fc85f04a1028e00980a28e3f1c7c59f44fb89f62cfa2dec5bd16750b462a882d0837306e45a044b7817e12da30bc7c30c2d229e46b88a68b93031c2e4498b86121ff24c4c98d16891b7635886dc88970fb4225431d8daa0c723a2c63d0e8908c611888ae8d630c8c3584067861a019a495c54f125509e613c8c7a8c432cfc73b862090872644421465f8a52249a089c1130cbd224e3008bb88303060443241c7911e303c449410b82162992058c0b1038d1c1e73b8b3f1d1a1c1c6604971913e1d92310ce810c411476582851c91cf25a447345658c261592495c2511052295a1e1c54901a20f0a473c3f51812096a457ce8d19a62002455ce831d2a282244eccf711cd0bb66ed82ed1bb119fe010801f0cfd21fe06980d50e251e0e5a389d70f05200665f8cf70c9108fe73b823f0e0629aa3cfc94d178114764c7879e8a0b14742828d2684ff09fc4004867889e10ea42bcaef0a522ef237bc6f703c9208e433889f10450dfe4c8837e8e0b1c14769483596762bbc42b43c381a60f0a40bc1ab0fed088e6e28223167509fe13f83de9023056426147f784be0564119476b8d9e2c346964247968e0e94123472f802e32e2391cc7714d51c7e4cd889d0e391c662ab8b0d0a2502ae40c80ab16791b2e1b38cce8463334c11846499d021922111cc7304451a6e63986f683eb14b40fa40f991de2efa07bc0f901ed19264f28c388c4f1b0421c460d8e461c7c5cc43c9968a0e941e445f594c62e8a07bc0f70b4917be4ed8ab28b7f033406880d5163916f60d58b7a8b2b20d461f45539ab22cfa289c8d700c113963e189fc898b35dc58a85b11809124e58a83c19aee33d467089b50b62) (ReplayFast.packedGroup 6 0x2cfc53184bf0c660c1c234830716862cfc2a685dc88d316044e185e70a8e11a457282650b6a26bc59e8c5b090d11a662c84688c6732c459d45e7967e2d0c2eeca550b071804234c5950a0d10465a18469060e275c2a58b3f1322172453184bf0ac226dc572821f0a76104431e8c650cae160a208c497167e2d0c2988ae513ae087c46b89b70a96264425f80b70172009c1a5862510f226041d6828b154223046aa841100f6323a234c469168517261858b43167e298c25f80b31646008c1bf83e10a9617741838c4f04c218f44d789d715ca17222eec46907c1175645f8b8d07fd14ee2ac8605090d11a659d87d9167e158423489910a75160e3278c950a42160c0fc45c9843e17c22c1c5ff1abd153e3d887a10fad14ee2658d1104a2063450e453589823172278cb3b0bd237146d78ce119ea2fcc3768cb31b5e13c4504451f84be062a28cc9e91231142e1cf836706bd13de4e088dd141d13ce2a58512892b36bc6708d65064636dc3948baa879b0504657849504ca33ea19ec5cd099e35b2109c38b0799025603a8213067a0252156c2ad167513c6394826c89d7152c6098b52856736bc6b283231b6e0acc6d787291755122e4db88d7127111e609b841288e72cec6e285e906723242232c5cd0d4e2482229c09f0fa111460cf83d4839b073412843ff8c7218f429c43e181660e3c2c043cd86c20d7a1dec19100fa27545e5439b8a4214f21cac38f0e661602099ca89026631320e6c819039907060e0875e855b1b7c15642bf81660afa19ccd770671076e67081da81fb338467a80fc86c733842bf833b1936359219dcce117f509e67ab827882f705ec19d41db99ea26d40ed43599d1a31f45f28801197e2f0c17689be868700ac66643399aca1ca438842e584b63584290854d155a12a216ec4d10c3a2abc153863d19dd0a9e53a861d09210a8e53a89d7118109c653a890884372174128420d82b61bba0c5c15d017214e20c3c9d701f104ce13289ae80472d1401140c799622cea011c023018e2d0409988b1167e15245a3815909be130a099c0c71682008c5a38b43026632ec0cf81591366061c5a3819f07aa33220c3cb3b066e098461988471aa2206c53a89b3168e067c0248cd10d8234d407c861914f104ce5a3819f088a2cfc1858881086a0f341d783b115e227a4664881b167634d45af83850f4212fc531853b0ba9008e0118b44825b15243e181148047031c5a180230266061c09689d714ea155c5a087191366235c1a282d71182137c40d8ae506ce18cc53a8b3b03222bfc2cc80031aa22e542f683ef13fd04b609980c70046155c5a1820d030e008c0968b3b16862104063883f09ba062c5a0420d977613643e18c2915f6149c46b8b0d0f4218e452c863f0f5a264c60d86b50bb2240c2c1418b860e1d82096c187167604cc063802316862d04183807d0ec22cec586855716be296431c87a11aa2235c4d98981130a26540c886e709ba1eb4000881510121e9c4ea828b13120fc416e825b11de2bc456d8ae3025a13dc279866309821e920c3c0c70d7a008a099c0c700461c6459f4023818e2d0c0118b41024a2cfc1b38a7513ae23041a28a45178a332459d8ae5103605645af8b7f070a354447080f8824b29d44eb88c1068a29145e28cc916761804223859509321374449854f024a096c6a88b5e822b14842e5821a81fb26d417240fb967e111c2ca84dd0f4218e425f8a630c8617fc2a78bb9093204940eb87ff09d6142c0ac40819e96278c5ad80fb0fe1008e0638b4316820564011819f06160c1c1d284c315462cec229844d196203d40a5844b0101008e011899311622cfa011cb410046031c3e189c11d9633843d18daf013e2a3c47d87d11b6e32c45c083750fc215dc2a488831686279c4aa8dc5167626d467a81591d1a35dc6b281150e5210c417c88ab115e3b4c3c888b11cf1020628c83590c460ffc1f040238046064406380fd1685008e06381591686008c5af8c330a921cd44c98265167e16542238b3b15d218e40ab87d9159e298c25f8499094a09445848b0307ea14a41a183b3125a083404084d10d4e20bc27885e7030d020612d813f0846270c2454023818e05645a18b411aa21e8407e807d04c209c408a82d503622384184838506c627543a48989046a0fc41f3864b17e207ec224845100462ba453a89d7103623da011c133010204b4011825906720a9c23241158c721e846a88b3f088e165453184bf0c8613745f889cb0bfe1a94354849904a2153c092825b07ea203c3ff875f070a269c4cd850b069212145ed811512622c2439f8945031503f631c8b3b0f7e1b6c07e40f596761f6457486db0f7e18e43d08b3f088e1654252849904a2075c29483850845031e5a280c7168e3b2c67087a31b5e027c5478df111b623ec63e87e10aee2d0c5a08e8d1b6e03d4151839516860a8c5a080c719920d0459d439599ea26d41ca8b3f1cf2332459d8dc50bd237345e18edf115e1f9c1cd80ad17990e6e6d78a8f1b6e37342f48bc31d023a545a08edf168e3b2c6bb8d650e520b9438587931da63b9c4ec873907320c2c1de439589b228821a0cb47033e0124627807d075e2752151cb41018e2d1c0cf83d481eb2d1c0cf87a31b5e027c5478df111b623ec63e87e10aee36dc6bb804919be0ebc1d88d6515721ca42bf84c31756))))) (q (q (q (ReplayFast.packedGroup 6 0x3ec5a1881307862d042a487c313ce200c668877485472d0c59d8cc9168203ec0298b3b16862cfc02183d481f7014c59f82a30b7e2cfc02980fb17ba2d0a07dcb3f116210e40de8895167e014c1518b4316822d1454a8a9d171e087c07d8657132226dc4bf8d3d0c9e0e542db82e488732d0c0298b3f17ba10e45be8b44887332c459d44118a1e2c72151c2a316862cfc5ee805285472d141518b40879b02e405b8480878b145c39f43b38ad628ea1bfc8290cda0942021c595088e010c24c8a8317710da659d85230e760eca1b0c57104a10cf621e844d14910cce53a881b1182184c36083c51a6907066708db70382234c54741bd967e22c40de40b18c3a1f2c05842ed8b722d0a175c33d167d090e1018ac6837b2d0c1768b45167e014c5a081bd04862f745c785bf01f6143469686d3091503ee59f805317ba1cb40a588fd112a0c2c17580fb0822270c1d883af15722b941bf8c2b043e0e542a38582848715243678854837b2d14176845516820c2c59f805316862f7421f82f5029623f41f4834706c20e241af80b70172189444a8243004e24bc5d08439008e2c6c2a58d3d132214c44db8bb7037a12d4269875b1ac2184c523881b146906f646c8625078a0c2c53c81bd0bb609cc4598332868f2d4431183cc8487052c17a830b05d60da407d8b510c460d1c121445596822d1418582ed087e2cfc0298b4317ba152430b82f5029605641f48369011a14c453c81f917c6228a1b4c2eb06aa0da411b443f887a113c21a42378e4208dc5a840fb86160bac07d841182960bd418583530c4621d45a883cd86d2090e1218440872b22146114353887a219a1a0c54d0a92234219ec4bb114a21a43bc4339968600bc52f8a77113d0bb65a18053167e0bb45a18b3b171e3322176c7ab152d0a8e66f804884f3142424e423f8f2e1d0a101cca713b103c676f87e680a7014c0788b45171e0e94250802283d708ec0a0881682ff20645cc40c59612325a03dcb3b0db621aa029cb3f11622d0406283d915e22d140f583af07621b040bf854916862cfc3e1821f047e2cfc5a18b41018a0f645788445040607ac360821f02fe1f0c2a480f100f6014c4f381a91006096c30985ac847f0e544e08a75025a23044914053968a0ebc03e883307d20f641d783b108960c2c222807d0e661ae4312821300a61db422a84c119562e1a062cb4119a22d1410181eb075e0ec4360817f0a922d0c0788b3f0f86087c0628395138204b41518922818b3344360821f0f862d142a4808d136e14c44c18b7316be279c0d4825b1182031453681f902463252105ca4710f9080e59d8cc9168507ae5a28b4102fe2cfc5a18049024901ee29885570c3a023454c8b6d04062e1c03d8a6f04a2207c21f823b09d1078635186050c7219aa0eac23b02b21cf20e0c9b519ea33846db80dd092506a64db888282ff03c40e08b4101e22d145e68cdf16862cfc53184bf0a9a0ac41328b7d009229f44eb8af1035205fc32d865503aa161c19e853f0a4234520eac0f116862d1466f804914fa2bc40d4817f0cb6275c2228b3f179a15345a18a63168a052c11d857d0572059432b8a9b03a907065a283a502961a2c2dd8022835303340688613135505fe59f80f102fe2d1466f8a7d15e22d0c02489d7088a2f342a682b10476118c0ea8b2700f6078439f8b3b0b9a172c401861d0b5905fe5a18b4519be01244eb830b088a2f3453184bf0a9a0ac41328b7d047606a44d3899b02fe008c3928b3b079a0ae432b8bd704b635244e4833d0a820a2c0f541a99686298c6808b0b0572096a0bfc2b917ee279c5f3413f94ee230208dc3e11232008a07dc3af07622ae42c040f181f603c41ea8b4081e303c407d8b4106160f6457880490d821e845a18b3f097e18e44e5813f0c721e8459f854902362fdc10f87c31a42075a09fc02314ea19cc40d8b9882372cfc53184bf0be21ffc0e040f196822cfc4588e7719c21e8c6d78453013e359419188fb0fb637c463e89dd1eee2d1407d8b4307aa01241ec8f45075e0ec455c89b501e20d0423488d119ea3b7c24a8d771d021ca410589e5186a04fc783811b092e26bc4ea81ed0e3503c64da8b4501f601241d883af15720f6457886c11e8a0f541858e7719c21e8c6d78453013e359419188fb0fb637c463e89dd1eee36dc59f8b431676370c6e68339138a3a044f28c3503522d1407d804907620ebc1ec8af10d820f541858b3f168608fc078817e847f2d0c07d804907b22bc436083d5082106a678383e106a63b7c4e1813f18220bb40d487cb043e33c412d413f9cee1c0c504823f0fce216c29b82788237152c59f89911a0212fc24689b714c614ec24380d50ffe17fc09f811b1a2114de76587d481e31ec44f487d7135e2754078807115e505fe59d861d0f96152c53184bf136e14ac516821f1112170c39586570d0e05fa208cb3f1322152c5858d011006298c25f85370a7503ee5a0841116860c2c07d4411968210445a2446999c20d8c5f98b231aed0ce66b28daf06721bb45918cf488232cfc5a18411004611a418388d10a9a1772234c5c919622cea208c4690822234428f80b70901104623481550822172459d85e708d202dc05c84808bcf16040b789c30b762cec2958ae9167a179c2a386b31766328a2f3cb431676275c485888b0c2911a620885c91686) (q (ReplayFast.packedGroup 6 0x30742808b0700a600ac31e8bc7120a12fc22f8754824b10cc2058b01160e1b040158bdf13aa1b8c1458081168100ae5a28401167e20dc0598991113e12fc2ae802b10e2284c47786111085014e59f88370f72123c029411b808606840cf8b4703222cec57480f511ae152c3e589b70a5605ca07ac04303222cec07a811b07c22d0208dc043032232c459d40f5804632c45918b4480c32c8c59f8991106e13ec4d98b3b168e2ba446b8b4502aa152c2798b01160e018459f854b106e2d140aa8403116a2cac44f808b11da06a4421406193ae206c3a881410416284455b87bb112e0284213404380862d12029c5f5167d010e030804300a62d1c38c8b3e80872d0c08d8061167e014c5a3812d1682054402180b3004604941338c3301e9054659d812d023604965a08061167e014c5a38b5f04c218e43d084bf1222272c01186ab024a01f40aa8135080605f40288af5116904b608d838f016616045a0411b80a62d1c03087c30a922cfc3d081e102b2279c5a0812d0b02046c4e182ab0fb22ba426984990911046e59d8b3f00a62d1c03087a103c215243e189e716820564531858102a20e341c48d210296096c0ca83e90d162624360816907da0594410811a832b275c572821e82a32cfc25f806100a62d1c53187a1090e17fc0a8412d8c721e840f084d9025a2f144e0815107ea203c44783710bfe19c433541518a9213642ca89c1094e149c1bf411b83f62c9a07dc1510ddd03c61068227032a14ba06dcc1d08650206184890e80c32d145a18b3f0102264441b84fb14c6014c5a3811b00c203c45a18b3f01f6298c0408837174621c425f8991095e1c7c4d98053168e235c06d87b10f521ebc24288ef1086319431e847b045103c60118b2301e232c459d411b93ae2b9423e88030b5a184c42140f1837a22d2040c1c100c2046c59d85e91be236bc07d8d651b8a2d140118bf5136a338467a86ed182208541918db71b9a2f0c73b87a3013e23ec63e8ecb0c92188476982031d02279422984e713ba30d40788f07158e0e640298f770101070602980611686046c59d85e91be236bc67080fb1aca0c8c6db8dc51b9a2f0c3d1809f11f631f473b8e8113ca114c27389dd186a2d04765864901e22d1478383e1136a13c47698203158e0e640e0815511a23ddc23d8f45054507066bb872901fa3ddc040411b80c232c40598b4102362d120bbc5cd05ee1a8207dcb45029603ec030823b1686014c5a3822f052a09943eb854d06960d440bb802313ea199441e8b3b0382050659f8ae70d320504489886283832cac250417784762d140a587d701f60a542a6822f04ca2d0c0298b4708f6275c0d489e715ca200c40d8a2682832cfc4c8883709f6171c105877a81f7018411d80fb00460504332822f1676099c65840fb80c22d0c2dc8f07047637c473b8ce10f4636bc22984e7013e014c59f8b4502960a540e087d70e1231f44ee80fb0bd219946bb836303123a044f28c351d9619247bb847b1e8a3d5c5558ed3187a30440ed8cc91b8903ee5a2823b02961f5c6588b3a81630fdc0e6408399c232c45f9822280c32cfc5a18053168e0184041850d0ac21eb2030c17700a62d1c0418b3f16862f744c88ac3168a052c2a5806101062cfc5a18bdd02ee152c0298b47158602c469e89b701f62cfc5a18b4517ba052c3458b2b052903ee2df853115ca102c6108b6f09a60b92030c8371366165403084fb16022c1c058850d09b203ec462842d0c0e0b345ac8a53124a30a43de8683091e22420bbcb3f16862f7459d8b45029632c411d87d681f710445b8860a80c32d1c2ca88d700c215542a88b6f118d034e5a38ac31725020e07d80d31e0e014c5a38b431e8a37c473b8b3f19c21e8c0588b4105d63d5c2dc8bdd11622d140a588fd1eee21bc2be852f151e0f0420288d50e121f443ed8c7d13ba0c842a680831dbe37146e686671d02279461a8ecb0c9203c44fe817711d10c86173858082ef3bcc77a8177067e188a175cb3f11622cfc5a18bdd01a62d140a5868a81f72cec5d780fa85473d5c2dc89fc837b2cac46840d381a62cfc02985bf168d034e59f88b1167e2d0c0de80b1136a33d47bb8b450d823c1c0298b4715863d146f88e7719c21e8c28680d30a9a2cac7ab85b915ca2f7410f814b05d62d145a189a105461ec44d3899b0822096c4f387cf0f7a1a4434683b285d72a3c26288d50e121f443ed8c7d13ba020c6e28dcd0cce3a044f28c351dbe3b2c32480f113fa23a439b89c11036180453a89691931034e59f8b43168a0a545ee40838f96279c04140819e8a2d0c76a8203158e0204765823e81072b9c30e833901a6020a151c885168a26840aa84090f62208a0decb3b175e03ee59f8b43168a0a545ee40b1912a2f2c31e887681071b240584053967e2d0c0298b41010603ec2218b45066616fc19b408380a603ec3ce81bd167e2d0c0418b09153a2a5458185950a920bac5a282a316820c2c5f542eb9126206c28483c5144d020e04188b1167d020e5a080491686014c07d82a3168a06f459f8b4106160f2c27e8bdd072a0e3c5fb85490f3a1b041d883af186e333c399897b12de25d429882eb0786096c10f8af1086a0c8404186251066097451c876d04a2130413c43c38d5e050c23c439581f62cfc0298b41168a15241e187c313ce096c0248b3f00a6) (ReplayFast.packedGroup 6 0x2d1c0d580a918de0c0418283d9049e10642278720821b23a4773835b19ba0aca037c6a709a22c440e38999021900c67ab834a805f2cec054802f047a169a017c02f168a0574054815b193a2d02017c02f0bd62cea017cb45167602a448f802f00622d0a017cb3f005e08f42d3402f8c7a2d0c2628a63063a1214017403195ca2cec56189d71a762cc45a084f101522d140ad815d0a160e341c4839f13ae235c5728457167600c41b784710c7a2b0c69d886d136e107c08982ff048a189420e826f00de0a3c1968d5b0a5a0a2c2098415124e2a4c51282511416285c216802c82272cec5a280a9123e13c44eb8ae500622b0c2198112848b2d141f1835307f609142208b5085ff0f5c1a9864a80632b0c22b82ff00622d0217fcae513ae2b0c69d89b711ae02a42eb8989185607a4432897f16022c1c50c84f5012d00c60548b4502ba18f4200820d15ca275c69d89b711ae0bfc1cf815103d227544bf8b010eb214b420989270a7a28ac51881e702860d2401844f1883e0c84672883f0a0d0fe61cf8d28867b2d141f383f907c50bfe17f8b45015206ac18588cf10da0cf4681895089d3024c5a844df8ac6137a264cbe512021192089c9b715ca235c4eb8609083e29d4146881b11420d14264818713de1eac08944c9936e136453a881b18362262262c5311a8112f625c874688cb1c8c1a8830308c912de4eb8a1b10c912d657489b311ae203c25a865f183512d64078a4a88ff1484347847e821b0434334446992aa11a2245c52703f111ee155848a82eb1ffc0ba41e59b8a2cec23d81e488f3371459d847908f512be30c8ad8890b12f435388c90909129e231848689432a3c6bb85b1093b1ca4635449589fa02345d44493968e06ac19b41b383421e040d9448f967628b4156894e891b0e1c064448b94f214140fc4485897a3472103cc6f040e0e5223dcb151aee35943948cc318d511e62f58cf488d323a4232cac70697216c1a54457992629fc5a24043968e2b0c0214455968e2ba40ca4243823624045f2824288a7184c52386a3143d07560c88b4502960754208444d8476052c5fc82b0888718642f740b18e8a18ec058443d9032057a21cc26513cd090e1818242886b2d0c1cc848709721fb2121c85b18de090c1a540ed968e275c5728b4514ea18044608a1519ca1364349868d135a0d040768ca488672d1c36a88df0ea110b606589030991109e26c8d0a86371734284852706350606523866e80c32d0c40187ab168a2b0c4eb8181144a04fc030435989720d64353874681ef26cc40d810701ee142460d42f98b720d2a06dc9b519c233d417c839501b6146a208c23b02961f5a1bfc9d50b4d0b962f682e48697307c4ef834a86273a34669831283bb2c340ee437186723b9c474885b0aea3374176ca4f05d90d2e1b8837f15150bb6176834a87031e74576411b98fa046a004cae100110d2e1c0834b06e2295a206c6c113ae22021acc02b16ee351c3ab411b915e046c1ac41018a9600ac5a287ab019a033c25c86a702ca17342668d3d126a1d1c1658995130a0a2c3c78a2514b6290c34a865d02021a5c4ab89590f1a22fa1edc4b907b50fde5a280391a7d0fb600581838306265a1dac02b168a0f9c1da43db8b9a16920a7c2d1037e053a1cbc9c312d61b42151cedf05450d46101835085470a8c1018ee7072d0f1625c84648223032c6b540f781ee223c0868110821f2704087415f91de057a190c9b3108d0c4e7468313064233dc48043c38c1a33a21e0c5cd02ca0b2a1d9c02b06ce2afa1d5c7ab0a1a1acc590825087370ce4324872904450e662e5839a872b032438242698a9609a2160c5f317920b020c0cb4307c62e5c6838180840f19fc43f8206837b09940de438f84ca271a1bdcbc51be10dce22b8ce7098606fc1d543519d9631ba18dc0f70b890486481812104b50ace3f7835105660c6a19fc00718dd0c0e76f833e8567307c1b8898e831336bc0c482b2800f0be41b98e83000d059625c8164849b0dec126830285ff103413182fe8147003405141838f46060c547437f9ede1f321b8cf6f1a2d0d8674189e486a33ddc4e7434b9eee1bfa19fc7e30fcd0ce62bb87e6864333f43f243138fc61f9217bc6b10e110bae6398708854731dc76a421f9836087a078c0f116890626151818883ab06440ea42e58b562de209fc401027d08361068b4485a3004439742cd8daa0b42155c0c3096d0a8e06e8ad2852b0dd43f04227956e2b6c55a421f8d6a094412d85230d6d0856189894a84170e946924205983624aa0b3c16702c630320fdc59510a107860a281591759073600289b915ca14b4211412d8046055420183db074e04b20e0c0b30c5a05741d041bf816e2baa0dec9af0ead06565a386c91a9905de3e588e109320d7426982aa82e70fbc14a8b2b12cd05a6286836082cb13340bb4151850e02020a0c8e111ae0b5206ec0dd151d04b60118b4502aa138c28c41258972156208dc205178503d659f88371085036e6588dc480c306fc12d4043968e275c565402b8056010c0c88c928057010c0158191033e01ec5a3402b9686010c0d0819f03222e7407a8b45005601840114053968e036c280402b8236010c0d08b43033e064459d80f5168a06745ce8b23168e2ba446b8b45167e26cc2ca8cc90802049459f8991106e13ec5a38abd156e))) (q (q (ReplayFast.packedGroup 6 0x2cec1ef83af042a2752057c037119e107c5a18bdd15422b9430480ab0f5602c45808b07161a2a7c5728b45042a02bc31e80df0bca08e206fc02b168a233c0ae815b13aa189418882870ffa0a8406f83e281632cec1b4861d15022ac40588c52820314342a589b7073204244db854b0a1a18243d58b45019e040421a815513ed042640182c7144e184c46086a310321d1442e8b6281e7107c57286090f562d141f88865090e290452184b30972200c35f874f029204e41e382cd08c102be1ee849b015e189206fc2d3144e145c16540ab806e067c3608a9d00922d0201bcb4716862b0c4eb8ae500562d1401b872714021d3447088dd0ede06845a082d516de02ec0558993174a113409f826509a630844d640ab968e2d0c4eb80370e4e2b94470802b15862d045008b2f05aa02ec1b3874d0df21bd437d86d311ba0eac1ed85cb02121c3c5338a6305b20b3a01bc231006e034c5a18b4713ae00ac05582ef168a264c5d2823b0296324c2d380bb123a09944f3813f16822b0c304841f01be0c3c46e8499165e05a469080f30cb2269206fcb471686275c572847109b226b2055c231006e034c4da8d6519c20c8c67a8df117e62d0c304802b168a2d040df8f07168e2b944eb8ac3086616e47a28c930e52107c5ee8e79015618f431d8bef117e126440c81950ea2371411186f108a6037c1f884bd138205d206fcce10f460c8c46a82f718fa06643e8837513ba00ac5a2871502a60f7c7ab840908ca35dc24640ab968e107c5a186090f5600dc5a08ae513ae2b0c2198b4501be0fc443287c71042042c154899f0cae143c29086a50932094459e80ab1386085c2b581b70b01037e5a186090f5617945a3841f006e00ac5a081bf13ae2b940a980df0a9a1acc0a085811032270c51388ef148e268a06fc03701a62d0401581bf02a62d0c30487ab0bca2d1c4eb8ae501be1bc4610845304b627041cc40df968618243d585e5046237c401b80d3136a359467087a30646235467a82f718fa1f441ba8bdd1cf227745a3841f0e522fcc0158b4106ce3c1c56189d71e8a3b7c5728b450ea23b2c187814102ee12641cd8b2f0446134c25989c30c920444301880301be24fc28a8f5716560f8a0e4c7ab00560d9c5a38ac313ae2b945a281950ea22cec0d086d30df6274c1a083ab0392072c1ed8483005a0c9a0dbc2110ff1054e0158b4502a227544c440d387c22d0201bcb4716862b0c4eb8ae5168a235c0218b0716021b4c37d86f50df200dc5a180d3167608c40218b4715ca275c561843303422d1420882610df21bc437a86fb16022c1c46b8b4313ae2b9422982410c7a22fc58781b70ace000440c89e902a6289c28b85a50b4212e44ad859884832d0c22986d316022c1c46b89d715ca179412085e51686114c46b8ac313ae2b9428b878b0ec609f452d82450286178c2f0831e848b096c4a387f3170a086a120c2390b4a1684259896112b6217c21e8b6e806f00dc2a589b702aa10241ef889f07b621943e381750a2e20641d54239994225e44b6881902be288a118cb4700561b3c5a08b4300861e0c187836706aa0562088c0d1022100de5a388d715ca2d0c02189d70df61bd437886f913c22c1c5808b4308a62d0c56189d70a9626dc1cc850d15ca0404532870f1006299c52d803704fa24920f6c4fd03f107961188c27197d071e5a283b10c8d063e59d84fd14ea18743df86c3106a0c844d986d910362bbc5f48a7904a2306c08388090a6505d62cc815f140d04be11c8c4880df235c037411b938626cc1ab40eb91e212aa06fc73708d100be01784571581022606f80d880df2384465402f968a046c59d806f011200bc0a583e916862d040d582410152052c119826304a60c2c51489510ed60e2408983468113022422b802f14ea2d1408d8b3b00de2fb40f280a909862d02044c8b1167d01be5a0806f08ae00bc31c811b167602a41b5830b118628a45a1895109fa18244e187c31512260c2b180eb00de00bc08d8b3b03562d14054830b12a228a41b588c317760ba417082e70a5a003c147862513160222075cb3f025e1474531847b04b6025c15c862702e901be5a2802f0236071c5a08b4303da2cec5a1860908ae13f40d5830b0226124c53a86390152130c4a889c303ca019c40d821307262e6c037833314f2012436083af0762189407c89d5198e003c01a8af10472136c0758a390b7a192c447818f059107b659f86090c721e6c21482ab025e13f41858a7501522d844a888371386209423d856903f1079631c86ad0ac6210441f897b1859071e017811b168202a45a58a28823700bc5a380a914e21e0c5a1410d8ba61392017c02f168e04344064113887e2d1a086c10d168a2cec054891f17ba2d0a086cb4116762d14054810d005e2d1c0ae815b062a2cfc0d5836f06be0e2417a886d05fe09143128759168e0f640f68418821b00bc5a3880d168222c45a28df1167602a448f845708f200bc086845701522cec5a381ab0c7a05740ad831514ea2d0c3048b61103601bc4a889c3178607943a98cf519ca136403389730386116458d410d968e2d8459f8e791d962d1459d802f168e06ac5a1815d02b6091c22b83330152247c31e8a750c12206c03787371dbe37c46bb8d65054a1ca43c4891718fa0ad43f083130b723d147ab84790236043474689011676) (ReplayFast.packedGroup 6 0x206c7468ce10f4633d44da8549138203746f888d502821f4427688ef055e16d42d98b3b1b8a25240c885e911a2128463e8bc3052a22c41388e790e262d0c7a285b90991018601b854d0086130c01540379682010c5a2806100562d0c5f480b1168e00dc05980d2806f00b47468037016202b45a08b4502aa2d0c5a38ac317d200ac45a83b7165620843e3878f0282195c14581c8806f2d0c0568043005601844c98bdd1cf237c46708d77030635942bf8a8f0e520bac63e8be507da0a5430487ab14ea02c45a38ac317d23d147658f07103633d44568083136a270464984d91b8a22bc48083870732223c01b83030d76080c42d8435158e0edc176863d047e0b0447f40d385a205041de8455167502c6056804300562d041b98c92815b2d040218b4500c200ac5a18cc91676064405681c1179502b6021806116822d0c058802d19922cec0c88333015a33846bb83ed0f462a3c4a48df118fa0a541b185e91b8a16e47a28f571d963c1c746802b138222c424e83991cf22f0c3898242815b010c0168cc9167606441998a750056206c65d84c30616334405689c1081a2e6426c8c8d111e17046b087ab188502c60308c93168602c45a38ac3008600ac5a0814f005a03b2058cb4502aa067c6288043168a2d04222819f061600ac0df84c30172189421d8adf168610341b3835d02aa06c46a588730f1e0a2c58f8093016a101a030c061168e2d04015804316861e0c47082d502b101860308b408157270408840618056010c261815880872d042a58043005a29d419080611366206c5a2802b029602c40308b43033e00b45a28159015630cc26f8261031d02c65be8c9f073209944de8ceb13ce20fc5bb852702f5010e5a38043005a0c845b7883f19c9010e0218b428157067c0308b4502b207ac6198b3b04ce0402030c54b005a29d40308b4711ae2b9419089b310362d0c0218b6f0de220fc22988cc80c32d0c0308b3b005a1eac0558b43033e00b419089b310362d1427e876b1aa2063c53c83370666012466885990ee902ae19080ab0a1a0fda055cb43033e00b453a89b310362d1419b804919a20ebc3ba8d35077a18641cc80f7100501860168a75064226cc40d8b4515de2a040c08cc9103e0e942fe81df107e233201bc02d1d1a24046b282070e522da2016cb45005600dc0168061015a2f32030c037005601842a680ab0a960182055c4c3168101863d58037033e2d140158b41088a19840308b41015600ac15f803680c3034c26186d1037e0c2c66880b913862d0c56f862519260e64183835900c102ae5a180ab136e1eac01b80cd019e1d5c4f3831b097218f431d87bd0f9e19f4341881f0ab2175c4308a3a815726dc1cc8c93006e2d145a0819f061633442068beb06660b1a016cb41006e00b40158810805b2d040168557021200dc15f802a811b26dc6b0402d968200ac5a280ab07de155c3ce802d006e2e3c0588639006e155c3ce802d035602ac0158b8f168a05640a5823b16ee0754362844d0bf22d0c360803d1182099436686f90dfa200c12d82c717b202343c5800515e2187c5c881cf0bda229c0f9858881632cec4c386d90c3a2bbc3ca86c30f7e0e043988aa50e8a20642b940ab968200dc05582bf005502ae01b830b01561e740168037168a1b041d28b43007a324c30b8639032e127c40186cd19a2037a055cb4b110100b601b8b45005602ac01680ad179900b6016803701622d04015854919761b444e18398816300b45f0879d0a1e02c2084c7c3035102c64b2896f12ea16840a18137082500b60168b40807b152460b402d815600ac01b802d098602b2016c0ab006e2d1401e8b7d16861e7401e80ab006e00b405886450212264409240b1815600dc5f0879d021226442588124805b00f4055802b006e071c01680b10d82042c02340b1815600dc5c78a75118100b601b80ab005600f40e3802d0d82042c023402d84b6204c01b80ab005613f43ce803d038e04e44c8880b10b2212c429842f04f21ad415b825d005a0c441b38937050e02c209cc0ab021200da092c4bb04f207b2085c02b01620b8c4c5410980562d140e3830b06ce02c41d78179008d00f6055802b006e2d1408480ab005600dc2a587c313ce2d146498b0d168626dc5c783ef032e05643c08b770d8a12543608bd9118200f430f825b058e001457885ed034607cc5a484db0ced042666f8b76811b02340f640ab968202ac3d5803700562d1465d84c30da21984185854d138602dc05c819f088a33443128adf19260e645468a9d153e0c1c23889030212351c25e80608213179415486690e1e299c1d94101936e109a079c0cf0249037e1638a270d46206410d40b186161b2a057c13f058d02ae5a080b10a9626dc1cc8b430c1202ac3d58b45015e0fc424384b30972200c432875d0dfa1c04501845304b61fcc45f844304a102be01b80ab168602bc058854b136e0e645a2819f19260cdc06f8bdd0f560f7c09f80f3019e12e43ab83c10636156431b863b0516258442f40f3833e334416340df888a18240cf87ab168a18f40ae815b0bca0c440d1880315be2bc4513826f058e206430986a308a6217437888ea81632d0401b82bf005502be5a0803701562d0c5468a9f15422c0407988cf15ca18243d5810101562d0c3048ae5006e2d1446780af019a03440c0813f00c2)) (q (ReplayFast.packedGroup 6 0x27340928c7f187629ea036c02b0a9a152c261406980560d9c1858add0901018621b802a806f016c0158b4502aa067c02f834116820c2c1b38beb1686275c5a2881b006e147c31289cd0785016e0308a771676097c5728b4502aa067c015881b1382273456a842b075e10742128625157204a4025882b16820d9c0a0805b124e06ec0fa4061804e01b40308b450056270440d819f16760d0412f8ae51686275c5a0856f088a2fac03482d7030e187c00185cd0972201c1448d4880db1364379406980560f340a0406186162d0202fc05f033e2d140158b43005a02cc5a0830b09860afc1b381b119a2206c109802316ae0d7c0aa826707260e4411a85bb07fa2d44030895f124e14b4664820080c3017c5a2802d00562d0415f802302aa067c1338391046a02cc185821306ce0d7c1c981b1184a2d0c26183fd16a216ec2b38b5710361034668802700c2017c5a2802d00562d0415f802302aa067c61280b309860ff43d082670ace0c2c1b38b57103633442228a7710c6273456a83af00d2130415d8bd30b3901a60aa80b316820d9c1af81b10b0a2ec40388771141a024c4534061820e1e845a1888d01f228f446b88d91006291c089813d1676035c2a1821e80bf2d140308b3f1686298c02f80b3168202b45b0828b0dc5018602f836f00da018403b8b4080c3017c5a18cc919e6067c030805f01660dbc1af8b4319920e2c1c9824f033e08f41f3806915760aec056406180c217ac35e83ca80c32d0c66480830166017c1b7835f16862c5c66483a51a8e067c6a28cf303be28bc5b5806113861f641f184b514ee267412d852311e21adc3708474810711445a0406d967601b4631829280d3040c0a381e31491018648281570c7a203202fc30b168100e62a78756804f2d045a2802d033e2d0c015830b19a20d9c222840d0072056c0ae815500460afc03080270a9a02dc55c8219043a0d7431281510ffa0a1c110805f138620741cc8a27182a291c40186570006271c29e82590f9614b403489b880c300ac5a2802d0072055401182bf0296057431e815b16860c2c206844506ce067c66884c306be34ac4b1897d12e60e6403080830a5a14ac0d28b3b04920c1c3fe822108e2207416f8903144e341c52385990552000c25c846305c9020e1cc84230a7a173432b8121027e0fc41f14061873211145a18b4500560e94312847100e2069429685890a7a173c2e686570242230452d8a6114e60caa01cc02b168a00e41d783b11572130c4b1830b12e60184016802312d62d0c206819f19a2206c0158b4509860e940cf8b4302321fd447783f3167614b460d8bd104be06943d8862501e6012c40182250b5a26e43078b8280c300ac5a28039075e0ec455c84c312e625ac4be83a516860c2c206819f19a20afc1cc8c2b13ce11c4401825b0eea230409f81b50d8a227c0908043917e1a1c5ba403980560e5c0158039057e067c53e8b43061610341b38cd1008600ac5a28039057e067c024897d004e02f45e781a9138e042a021c4c306ba21bc5a28d4b138615340ac802d033e00ac0118399075a0e2408489e704ca1f2c64f822f16761ec411a8c4d1a26351a01ccb45005a008c1da830b00560d9c4e0819f14fa01245a1840d088a06c40888c15148e00e45a2802b138200b4011819f009202cc0308cbb179e02d201cc083168a27345a1830b081a067c024812505ae00e40738b45033e1484185802b06ce270440d8049088a3344139816b017a010a073c6b30156039c28340839006133c0418b4512fa009c05a8bcf1245020e261835d02b2153462887c5010608bc3d88d3707b5010e4948add0085049601685bb0045042e016819f00922d0c185840d100604940cf8b4306161034668810a824b008c088c9cd0b760d12085c3ad02132d0c08485d7118104265a185d7058d02f60cf8b4313ae2b944be802716820e64615886b13ce0eb418388c1058d02d60cf8b4312f62d0453e8027061600ac1b3835f0362293433c897312c6352c4eb8ae5076a125c079809306620a2c49980b50bf62bf423840b584b609a429084f8812702f404980b5041e2b12079c0cd01e501860cf8ae5168600b401580b300c204244bd896312fa25cc5268b41157a0afc40d8023139a103c13383c90a4a145c4d78b2d030d04260158cbb1681018601581091522067c016802b16820afc011803900c23092084ccbb168104165a388e50dce1402080c56103f103de53a84d913ae1d04416834481a72cec012c23d0bbe056c402826514fe066c5988b4704e6275c069877f0f0e00942ad40d3968e056c0cd8b3108d6275c26c8b4101522704572881b00de24c41ce81f101a62af431c8c5e80f31004377406980f201a459340ed82b20b5206fc251129e0e0a06cc10506f20362069c9b103ce1392058c2650f7e08b2056cb4106d606e2041c0b5017a13a2030cb43051a2dca01bc7c11686275c5a08037168a2d5c5a78ce902e2135444584e10072141a021c94d141900de015854d0aae130a016cb41005a01845a380370a9a2d140158043103615244e08141037e0b542768309055e16cc2da89d5167614e412f8b4314ea262456184b7092100b67ab802d168601845a380370a9a010c5a2802b13ae034c0308b47006e1534021802b12821e0a016c061168e2b9401b854d168a00ac0218f07005a) (ReplayFast.packedGroup 6 0x260048b46829307745a3414783f62d1a0a2c1cd168d05060a08b4680f701ec5a341438baa2d1a09fc4f7168d04f62528b4682730ab45a3413788be2d1a098c46f168d04962838b468247197c5a341218a262d1a089c595168d04465b38b46821f13b45a3406580ca2d1a085c57b168d04263b78b46820f18a45a341058d262d1a081c123168d03e65d38b4681e71f645a340eb967a2d1a073c46d168d036e2108b4681af0abc5a340cf89322d1a065c4f9168d031e4718b46818b1b845a340bd8dce2d1a05cc9d7168d02de5838b46816b2c045a340af8dca2d1a056c0d101aa1592053c32f1675024e4f58b3b09960a5a047c7c315ca14842778b3d0cea15b2046c7c314ea275c5728c8d021d022e5728a730189016e2ad8b7504a1011e1f582bc806713745a34023847a0dfa00ec023003a052c598803312fe25dc0388b42806700cc5a1801d0046052c00d8b4719aa2cec57480a91896241c029896f008e2d0456b8077003e24ea019c01b11ae2d1a00fc033047a0dac55d801f0dad015e0a6803301c224ea00ec01b003a2d0a014c14d014e24ea00fc0a70066092c03b8cfe803b206c0118b470ec2235c14686e50dce137450e87fb069d006600c801d003e015a011c02b1686006c01483ef168e235c14689d715ca0e74586810507a20bf44f8881b0046051413f40298046006c5a388d70cca046459d402380560fbc011814b07bd008e0148557005a008c2008b430296006c0ac8b470ec22f3c4eb8ae50e6a06a44f380ae805300b4011840100562d0c11d814b00362d1c4eb813f00b61f5c014819b0f6a2d0202dc01b168e2b945a189d7029608ec02d854b136e00041cc8b65071e0b1a042cf4516863d5c17c408396ba023c194400994e60022038c19f168e06840c8807100a501d655b8b4680e32ba459d406d91ae2d1a034cae51036270447740618c7a18e411440398eae1ec401c805f887208ba02ecdaf06c233241364047808e00ac5d28a771686275c4c980011182016c0ea8cc91675016e57289d70a9626dc1cc82c7099a279c247826503221132023c047168101560d48c8a808f2c340a58c19002e004400d80a9169a0dac483897f073e06cc59d826515d2011c59d836b002e00441cf80a906be14ac68c4047808e1b0404283290815011e0238a77161a2ddc59f814b169a2cec574890704ca02a40d9896f12f622a459d88d70a5603aa025c02d004501260aa87f71341005600a8b4480372d1400ac01b00be133c06780cb019a005405489c10096056c0ae83c50092279c1fa854b077e2cfa025c015047a02a402f880d01162a1a00dcb43002a02a400d804984ca1f0c20c401b80362d02021c58f0b22272a00dc015005e2cd4231830b081a067c11e89fb06d602a402f8cd11a5625742a581a91006006c06a88130eea289c53e81df1a450086401801b9206096c3098bb4802b017c015802d1686067c00a802316820c2c6688061081a012402a801b10060084025863d0bae0b1c51388c11032010a025c0210036017c0158b45168201540258015005a008c0308049033e33441858b4300b60e941ea867b17d6048459d886b01aa2a9c244405b8042017c0158015168201840248b4300360c2c206819f19a20b1c30986a309b21a7a010c01b00be00ac5a28b4100c201245a1830b081a067c66887cb16762fac19982c68037017c0158b4516820154025802d002a008c030819f19a20d9c222830b1686000c2e6803d099a0f143f589e7192a0a64296826516761c6c0c58beb0c4a006c45f87730cfa05fa00dc7570f6208bc0ad89d5141a0a1c14d805d0042006a01bc3ff006d01562a6854b0985012e02f802b168a00545a0802d004601840248b43061610340cf8cd1089a082c362826511820b1c01e89e70a9a2f32024c5cb0a420e64327854d098500de0de8a88804f00b43948d651b5e036c2f480c6802b2d140aa819f004e0c5c05b8013001a00540158b41088a0d9c0d8877d0a1628341fe8092804f00545a28155033e00ac0138b4300be2d04185844506ce06c4668840d00da1144024877d15be0ebc1d8825d01722b741af8497006e0a2c025895f14f203cc2ff805b00aa27dc26089330eca30542ac405b9686206c02d8069148e183c51b4069811a14d42ac404b968200ac1448add168a0554025806902aa0ff40494069865a01d412c811908361fd202dc1c5148a29dc4b840379682111400a819f0efa2d14015830b06ce0d7c0d8815506620ff40494015804e2d0c01589d7006e005446e8a2316820a2c1b387de802b00dc05b826f002a00345a2802700b62cec0d3882900d203042598b9e80d300dc1378015001a2d1405b805b1676069c009815510560c5c0158b4313ae09445d985ff00d21ddc3db87c9168211141b381a5037e05043ef8a0d0a5a2dcc2c482270516250c55e883080d309bc00a800d168a069c41487b100560b0c5758b4080b700dc05b826f002a00345728b4502aa067c5a1852b02de01a401b80b7033e017c5a2815502de016a034c4a304a2186c2d48543034d016e26a8b28806f2d0402d8b4502aa01b4038806100b601a440c8b45006e016c0aa886f00be14ac0cf8b4500560ebc1d88625157209740a0816f109101a603488d7026101c603888d7023101c64e0881b00560d9c185852b168a009c5a18add0c4a)))) (q (q (ReplayFast.packedGroup 6 0x6c04541398036054a037c01b00dd04de00d814c826b006c0bc4131803612d45a3400980360022094c01b028d049600d814080a7006c02941238036050a089c01b027d044600d813c821f006c09c410b803628fc5a34109803604da083c01b0261041600d81248207006c09140fd8036044a07bc01b022103ce00d810e80cb006c03240ed8036042a075c01b0d8d03a600d81e881cf006c3b040e58036041a06dc01b0205034600d83e4819f006c1ce40cd803611f45a340cb803603ca064c01b01d5031e00d80e6818b006c06d40bd80362be205bc01b019d00ce00d8032816b006c06540b38036031a057c01b13e501b600d806c8127006c233408580360312040c01b017901d600d845c80d3006c03a4063803602e202ec01b0ea1016e00d80b680b3006c05a404f803630645a3404b80362632024c01b015d00f600d8b4516820f844db810902322cec0c88f450062097c2b7886f168605544fb802101720f3c01e801b02122d041f083cf0a421fd201ec17b04b6138c09a83b9074e05144f481ad195100de00d8b3b168602e41e7817b026a0eec1dc81ef025201642968b4508122d0c015880304b6001402781810d1a1442013cb4313ce1a1401c402180362cec5a180b9019a03440108b390d12230409a83b903ed000e5a18003148e184c0c040039cf235dc015804b0e2a3b2c016809f02321a7403d8b3b0bd20c945a08f45006236bc67080250c92012402d8d651b8a26d43948cf508620324001826500d2006c0168daf013e1f4c08c869d00f62cec2f4832506ea27740768f45168200c4765802704060d6c6b287291b8a00f44f38df10a9603f478382a300c60bb2001c11916762d047a280310056012c024805b168a100410681911686270402e8003006e0f142a687eb0a5a0e8c2f6828901022ae202ec05d00d3006c39b89c1103600b46bb8e7902322d047a280311d96012402d8027013e1a7403d8b3b0bd20c946d78ce1004a19243e9837513ba2d0c05c83cf1dbe0dc4783800b00da0fcc0af859905fa18640c0405d9686291c309818080b72d0c02d8a470c26060202dc01b00b62d140258b4107c226dc015810902322cec200820d168602e41e781510f6a0ef412e817f0291016e08c8b3b04c2012c5a28401041a2d047a2803103222d0c0b2803701d2039414f89e8809301245a08119167606445a183330036012c0848119167609845a08f45006206445a180b9079e02cc238803700d2096a024c01b005a36bc04f87d302321a7403d8b3b0bd20c941ba8e7913ba3b2c5a08f4500623384012864901da00ac02587151aee35943948dc5136a0f3c5a18cf5004e10c410180c906b6021415180fd14ea0054082837a8063006c59d8191005a36bc04f87d30d3a01ec2f4832506ea37145a180b9168a00ac1f7823b02961b1401881d5049a264c5d280491182012c0ed8291089a0fa42028c9104a6024c3ee816300363d5c5a280f71d961ca40b48167003635dc19d802d1686079402e811300b637c20b3c0ed06962b1c76f88e882c72e442a9816702c62b441bb8b26823314ac4e081191682206c1e9818300560d9c5bf88ac830700ac05d82d48233006c036811881bb06840c885a881af200c0c0407b81ba00b46d78ce100f6359419188b91b8a035c5a0407b81ba33d40168daf168a060c00d8cf519c21e8c03d8b44830722e46e18b5e80f724545918b5f00f5035e00d8cf500560d9c059881b166e050406b418180362d0c05c83cf0b1903760168daf168a33844da86dd01ba359445c87291b861a6c2d881811aed05fe0bf863082ef37c40ac4175897e121c15c87b10a9e08bc13289b700a905ce3d089ca81ab29d441d402181aa1814010416b832226845a240f994ea05da02dc7c309b227ac4e0864100b503de00e8f0681db3b2c76f833880ff01dc0fe807f13520a0a061c1910ece129c07c409385e2112410440259aca0a9448a87291aee15fc34d8472802b184c5238be91235002e00d8b4516820a3400580151686012c01286450abe0f840ad807901190096005828d167e2d0412e839f01d90056146800b04ba030c0498b4102b2209c0128b4280170a3459f8b4104ba06fc005895d0612275456b400b9cf205ac6d78d7705b6002c6f884e70e52270476f828d167e2d041b38ecb19c22d0c0b4804b0a8e26d45478a850ca622b44e88cf506762cec63e817504da06444ee864901920e6c1a88183056205cc07b8839002903de13280f683070a347838b41167e0d9c02586530a8e22b46f88ce1151e39e476f816b1b5e35dc16d89d118fa0cec765800b09ce27741cd89b519ea05d43248a850e5209b40648351158e1fa41ca8b3b0bd237146b280fd047e3d14176418183c21992096c02d025905fe0c681af02bd00e66a880388133064411b40578132015a0bdc2c71685037e60d80de82f311fc5a34083985e020a024c191009101e603c8b44825f0644097411f847a2aea060c19d155102fe0178a5c806300bc08f4015967e02fc0608c1b1e0e00540b98ac71e8a00c20bbc4d1164905c60b8811882eb35dc2d8818882e30c6457c416f93aa2cc2017c02f005905ae017802c813f00b46d78ce10f46027a0b4c5b91685024e0498b46811b02345a3406980d22d1a07bc0f7168d022e0458b4682a72ba45a3406f80de2d1a0a6c9d7168d) (q (ReplayFast.packedGroup 6 0x2d0459d81390126026c2c089c3005603443bb88f10f0a1da46648903004a272c0ab8ac8807b000c5a28b3f168200dc16881bf13aa026c2c0839306fa276c0d88077047a2cec07f862f023e00d447c85d1168608cc66480ef15ea0cf404a8b508073003c01a80e0806f000c59f8b45168206c41be8077013608f459d80070072000c5a28007167e2d040d8837d01362cec1448b4305f600dc0ae815b073e142c58f80910726332419a83d7053a095c589403780062d041448b4503620df403b809b047a2cc401b85390336095c19a8b1f064e0e7c224803501b22d4201cc0ff0c5e047c01a8b430072000c5a2801d16762d0c0658275168218f40ad87b5073e04c40358a59120627540218001018e094201ccb31006e14e456b81a104ae05c4143812704260ca46648b51159a0cf201bc003013609ac29c4031851a215c085402d80062d145a0823d008d00ae5a08003017a01b44ae402780da000c0548a04804b000c20187b301f632e2010c0030022005c413401b9676024c09c87bf0db2187407c8b190036135c05b8251015e042c0c289a304b621ec0e889528037000c53a80f90f7e116c05688e7167e046c03781c300c90066001807703fe354c00c4007800e039c5a1401598c6000a003c007168602040248128800f2d040018b3f0c72012c2b18093009202045a18b45183626ec00a8041006a037c05980070bb1005600184d913762cfc1be80770ac6024c59d804901022d141028001023e04340338c62800f000c59d858b01a6001c27240098006012c2f54007800201f412440039686000c52386130301000e004802b000622c438a8ecb005a027c08c869d00f62cec2f4832516823d140188daf19c200540128d651aee15fc394800702ee09b41b08cbf02b200840c8801b0fa60dd43ee8b4314c612fc0318737004e26dc4c8856102ea17fc080848b006e2d0c5a08ecb1e8a04640188d65000622c400a8d77005a36bc04f87d30d3a01ec59d85e9064a0dd467080250fba001c0bb802b0e2a15fc394826d06c232fc0c8801b0e6e009c0ac802100c6002453181750bfe158424589b700da04fc21140378cae27b401c40098056000c45887151d9600b404f81190d3a01ec59d85e9064a2d047a280311b5e338400a80251aca35dc2bf8729000e05dc1368361197e00840c8801b0fa60dd43ee8b4314c612fc031863d18ca1cdc013803d006e0ae43d7865100062d047658f45023200c46b288b1002a35dc0168daf013e1f4c34e807b167617a4192837519c200943ee800702ee00ac38a857f0e5209b41b08cbf0322006c25f8b4314c618f46328737004e2644004821d02b2008403182a90bfe01145a18a63097e00ac5208a6d04f622dc422884d109e195c12d857101da13fc2d14045820200e45fe80a100d213aa01ec00316823b2c7a281190062359445880151aee00b46d7809f0fa61a7403d8b3b0bd20c941ba8ce1004a1f74003817700561c542bf872904da0d8465f8191003612fc5a18a630c7a319439b8027132226dc036825b04d2148405a40398cae096c281859a804f00ac38a8729005a046459d85e91b8a26d46d78ce107c2009c67a833e800f00845a1800314c612fc08c8b411e8a00c459d819100c62d1401580070c7a056c0ae8c65074226dc00480370f5e26bc13282610352025c02a8bfd05720284034865109d629b40224007968200ac0928021000612fc08c8f4500622cec5a18063027e16bc003808b0c72033c4e580690d521a9406d88f30b3d001e08c8b3b03222d047a280310006005400d8b43097e298c2d784870c0a1cdc2ff8c2b00560494010802d1b5e027c3e9869d00f617a4192837519c200943ee8d651aee15fc45887151d961ca46e289b5027e37c429c826d04c20d8467a8cbf000e31bc01389b70ac2122c2118054806f26440048b4314c612fc03189cb14a217c435480db17f9009e7838edf0279008608c8b3b03222d047a280310006005400d802d1b5e027c3e9869d00f617a4192837519c200943ee8d651aee15fc01588b10e2a2d0c53184bf1d961ca46e289b5168a15342a4854b03062bac6f88f0707c20c2476f826d19ea27541b080070b5e32fc6378487027a181439b401b9686298c01583c5108a2134076801b0a9a151445f8132803700ac1e28845109a03b42b888bd1176213c35385cd1686354453184bf00c604fc4348d570b46006c31e8a8905521a542ff816100d202dc02e401b8f62153c02f4015800604645a08f4500622cec0c88b43168a00ac0aa856f068200546a885cd004e29440a7401580062d14458811916823d140188b4314c62cec2b7819104be21bc0108341007a00dc4e08398800704645a08f4500622cec0c88b43168a000c0aa825f0682005400d8b4502322cec0c880030682097c0aa8b411e8a00c45a180b9079e102403a803d1aa200e4078881b0d021a24519407582322cec0c88b411e8a00c4001825f168a15bc4378b4302aa27dc0108341004e00dc4e08398802b270426c801514ea2d0c0318b451aa200e40138681025a01d200ac01509c622d41d381ef0a5a02ac01589e9024a03ca055c4a901561a3406b4015827e2d0c53a80151036018c0bd8a330d1a0452047c01b011e2d1a09fc01b079d023600d808c8243006c090413d80360dc2061c01b0185034e00d80d28117) (ReplayFast.packedGroup 5 0x246c2cc8385168100365a18003167600445a28017001a007c007802b047a04e40298b4100ee0dac0c98057006e2cfc53184bf003633240ae82671646100c09580510ed21e145c5817c8037000c5a08b45002e08f41f08b3b0022003400f815d013608ac065801b0049005e001800f00562d14003801704ee026c59d813913660b7440d85990061009659d81390c3a018c16e8a75163232d200ec2a709ae02ba00bc003013605541338538801f2d0c00180251682026c00789910af22d140108597167603f400e8085003e003400b401d800600945a0809b001e264407e85930af200842cb802b167629a400b825d0196094200bc003013608f459d88f900c212b40658250801f000c014801701fe003c0128b4100ee2d1404d8b3b06d6047c2a5801d0082295401c80011686298c084803501e900e6001801701fe2d0403b836b023e01045a28029000e004c0078025167600e4006801f0006026c59d823d02ba08ac2a5802b167604e441b89b30242016402d847711e21c741a183f48073000c1b58077013609241cf8b13018203bc1af403598ca1844091402980062cec5a0817112b9007e00181a1012605ba00bc025002e00ac00f80711685007e0018b45013608f400f802900562cec0688b428053004c114815d0052152c090402980062d0404d80210071007e001802b047a2cec11680d11685005e012801700062d0c0028b451682026c11e8b3b016200d400380930ed21e1c3c280fd1992007c0158b3b0272052c0eb838511e1007e119801f04e600a40eb8a55022100d60018b4106d62d0c5a2809b005608f459d813900261044114863d02ba298c25f839f18ca2d5401a838501a900a600183a904e6026c11e8b3b0162047430f80c51771007e001809b004201dc0158b3b02720e1447881d70072007c0144039800601dc1cf8249113603bc060403580060fe45a04017800606840128b45013608f459d801704ba05741158b4301fa032c1288529098d005e00188f91682026c010819b034201dc0018b41050a2d141b5839f010e020c5668280801f00940018b4106fa01dc5a2809b047a00e40038017001e00d4044818a802f000c5a28039000e004c5a0809b0a1600f45a140138006004c00b819b02dd00f600180071676032c2a5802b13860d346648a5501fa0944137810315ea20743fe88f902dd00e60018b4516820df403b809b047a0b442c081bf13aa00dc56b88f9088e041c119898901c60b1408f403780062d041be8077168a026c11e8038804b000c5a08077168a026c11e8b3f06fa00dc2c0803d000a00fc01c8003168a2d0416881bf13aa2b5c5a18003168a))) (q (q (ReplayFast.packedGroup 4 0x14840478675019200ca003c003001a06440b74005800600340c8823d005e00143ff807f00320962000c00112f6003a000c00d0006001c11e800f00122d140c8801d045a099400080231682007c675852d0dd1000600b80010035007e4bf800e803b000c054401b80060034003800f137608f40b5804f14ea0b0403280cd051a1d0408281d3095d005e0068003000e08f40c8863d015208a2007cb41001e006c672400f800601b400d800f167e02a41b58b37176d003e007800301520df4036801b166e2eda007c003001a01b4003802f032208f45a28b43002e0bcc1f3800f026e04fc0ec401b968a00340018007003620fc4208191047a007400180a8803b08b41328c590209006e006800303221d2a00bc003001a08f401781910c5602a459881b1045a057439083890026142a008c003014a0132007c00d00060df4568803a801b043c0068b3b0f9604e44e0852b0056003c49684230022005c12a81130d65005e3088b3a8023000c0548b3b0f9604e406e813b06da2cc431e8116801f003459d87cb005604e404980e51382044c05387870abe156c0b680ea801b000c5a280170136003400785f700422d02007c003001a005c04d8b3b001e09943df8b1300422d02007c0031676187440d8a75001e09dc04d802b02720314153801d09a2) (ReplayFast.packedGroup 3 0x275403c808c801300040018b45014602ec0108549000d00165a280111686018c000800d00062d145a080a9032208f4010836b0ca6005c0c989c30146001c5a180610032298c25f800500361e1c3b4848703ae17fc004401b8002000c0068b45168202a40c8823d00420dac32980a3000e009c0c989c3002e00645a18005097e018400d80e901ee030c004401b897e2d0c4818172802f0004001800d0152008400b836506d601cc03b823d017e112c1f4809880332cfc5a28001001a000c054836f00e60d9411e8b41005a01dc01080bf002e04bc3258af6802f0004001895d061a2752007c003001a2d1453f4009827e)) (q (ReplayFast.packedGroup 2 0x1c00180010f8613640048a75082e2704458881b027e002c44780b7026a24f459940038006003453f4001801a00040018b41013a01f40108014801318e4003cb45000200340018b41032202a40098b3102ba209a002cb41000600044ae80030002003c0048b4501460c240038639000a0e7c1b58bff1686) (ReplayFast.packedGroup 0 0xb45000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x480009080000000a000a000000004000010084004000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x480009080000000a000a000000004000010084004000820000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x480009080000000a000a000000004000010084004000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 74, 86, 91, 100, 122, 157, 159, 173, 175, 207, 212, 215, 231, 234] 0x480009080000000a000a000000004000010084004000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j9.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
