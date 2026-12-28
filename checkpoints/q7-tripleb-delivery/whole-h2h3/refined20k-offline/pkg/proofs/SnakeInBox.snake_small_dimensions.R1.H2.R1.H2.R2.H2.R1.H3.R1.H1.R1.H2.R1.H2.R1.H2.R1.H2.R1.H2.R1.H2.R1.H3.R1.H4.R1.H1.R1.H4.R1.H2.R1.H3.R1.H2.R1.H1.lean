import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x112a23)) (.fork (leaf 0xfa1b43584d) (leaf 0x149862))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xeedd63aa)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0xb7d68236)) (leaf 0x1ae27c4b817)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x122e3e272)) (leaf 0x1c237c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1622bc1882f)) (.fork (leaf 0x1021e43b839) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x109e0c264)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x124818)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1418d2)) (leaf 0x1d239c72869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x12620c09803)) (.fork (leaf 0x1e61ec39853) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x12f8ae)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xc7d8830e)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x132e5e27c)) (leaf 0x1e639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x17a2ec4e89b)) (leaf 0x15e2444788b)) (.fork (.fork (leaf 0xc214427811) (leaf 0x114621440)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0xe2dbe37a)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x148e8a288)) (leaf 0x1de39c678af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(conC h 8 (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 17 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(inc h 2 2 (by decide))⟩,(up h 75 [79, 107, 11] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 32 6 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 25 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 6 6 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 37 3 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 71 [72, 69, 87] (by decide))⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 28 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(prev h 14 4 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 43 5 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x85)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xf75e725a)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xc0d7a2f2)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x12a64d276)) (leaf 0x2023846e8d9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xf61cc2d853)) (.fork (leaf 0x18628c41803) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x134838)) (leaf 0x1be33c6588f))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xdd5b324a)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x142e7e284)) (leaf 0x1e23b4758e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0xea1541a815)) (.fork (leaf 0xea1cc2a835) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1035ff260)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x122814)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x137e6827e)) (leaf 0x1ea394628a5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ea3cc728e3)) (leaf 0x11218f)) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x11ae2e26e)) (leaf 0x3d86f0d81ae34863056))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xe7dc8250)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x14f69728c)) (leaf 0x1fa3d4798e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 20 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(prev h 4 6 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 34 7 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 12 7 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 41 7 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 23 6 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 38 6 (by decide))⟩,(up h 114 [122, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(bitC h 6 1 2 (by decide))⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 30 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 15 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(inc h 45 4 (by decide))⟩,(up h 122 [121, 126, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2023fc778bf)) (.fork (leaf 0x1da1b42682d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x12c828)) (leaf 0x17e2f45d89b))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xbcd722e2)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x126645274)) (leaf 0x1be36c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xea1942a845)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x10ce12266)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x12589a)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x1428d4)) (leaf 0x1da3ac6586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x13a2340e80d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1005f93f0)) (leaf 0x1161bf))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xcbd9031e)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x134e624c2)) (leaf 0x1ea3a4728c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1be35c678c7)) (leaf 0x19e2bc4f88f)) (.fork (.fork (leaf 0xb615429843) (leaf 0x11762726c)) (leaf 0x3a43c86d0d41a630849052))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1288a0)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x14c69128a)) (leaf 0x3e87b0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(prev h 3 5 (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 33 6 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 26 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 117 [118, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 22 7 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(prev h 7 7 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 37 7 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 71 [79, 87, 103] (by decide))⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 29 4 (by decide))⟩,(low h 105 [106, 109, 97, 121, 73, 41] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 44 5 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x79072)) (.fork (leaf 0x1e61ec3a873) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xfb5ef25c)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xc4581300)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x13d84a)) (leaf 0x1d6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x2023f44087d)) (.fork (leaf 0x13623445883) (leaf 0x2bd))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11161b434)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xe05b924c)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x145e84286)) (leaf 0x1fe3bc758e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x7a0d416825)) (.fork (leaf 0xf21dc39837) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xd613425843) (leaf 0x105e04406)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x123816)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xe619431843) (leaf 0x13a66d4d8)) (leaf 0x3b8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x11a804)) (leaf 0x340580a012223846010)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11ee36270)) (leaf 0x1ba36c6585b))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xeb5cf252)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x153ea028e)) (leaf 0x1fe3dc798e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 21 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(prev h 5 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 27 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 13 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 42 6 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 24 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 39 4 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 31 5 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 16 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 46 6 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2023f47a8dd)) (.fork (leaf 0xfa1b43284d) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xf0dda256)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xb9d6c236)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x124e42274)) (leaf 0x1be36c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1722dc1c837)) (.fork (leaf 0xfe1ec3585b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x10ae0e264)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xd8daa248)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0xd219431825) (leaf 0x13e675282)) (leaf 0x1d239c54869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1322240c809)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x14e86c))) (.fork (.fork (leaf 0xca15426845) (leaf 0xff5f725e)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xc9d8c240)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x133e604be)) (leaf 0x1ea3b4748e5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1ee39c5b8a7)) (leaf 0x19e2bc4888f)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x115623444)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0xe3dc037e)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x149e8c288)) (leaf 0x2023c4768d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 18 4 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 2 6 (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 33 3 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 25 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 11 5 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 40 5 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 22 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 7 3 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 37 5 (by decide))⟩,(up h 114 [116, 118, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 71 [72, 87, 103] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 28 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(prev h 14 6 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 43 7 (by decide))⟩,(up h 120 [118, 128, 104] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x5602c)) (.fork (leaf 0x1de1bc2782f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xf95eb25a)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xc2d7e23c)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x12c651278)) (leaf 0x1ce394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xee1cc33863)) (.fork (leaf 0x15226444809) (leaf 0x2b5))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x110619430)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xdf5b724c)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x144e82286)) (leaf 0x1fa3b4758ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0xbe16c0f81b)) (.fork (leaf 0xfa1d42a835) (leaf 0x1518f2))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x131832)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xd1d9c244)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x140850)) (leaf 0x1de3a4738c7)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xb1d5c2b6)) (leaf 0x16224447889)) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x138840)) (leaf 0x1f23646b859))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xe95cb252)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xf61bc3582b) (leaf 0x14785e)) (leaf 0x1141f5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 20 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 5 3 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 35 4 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 27 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 13 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 42 4 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(inc h 9 5 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(prev h 0 4 (by decide))⟩,(up h 72 [71, 68, 88] (by decide))⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 16 3 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 46 0 (by decide))⟩,(bitC h 57 1 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2023e470881)) (.fork (leaf 0xde1ac3384f) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xf4de2258)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x11d88a)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x128649276)) (leaf 0x1fe37c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xbe16c2784b)) (.fork (leaf 0x14622c41803) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x10de14266)) (leaf 0x1a233c6588f))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xdc5b124a)) (leaf 0x34c2d8570a814e28843026)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x141e7c284)) (leaf 0x3b8760eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0xde13c1780f)) (.fork (leaf 0xf21d439835) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1025fd260)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xcdd94242)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x136e6627e)) (leaf 0x1ea3b4728c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1de3ac678cb)) (leaf 0x31c3385709e12023c4300e)) (.fork (.fork (leaf 0xe615429843) (leaf 0x118e2a26c)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xe6dc6250)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x14d69328a)) (leaf 0x3e87b0f41e638859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 19 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 34 3 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 26 6 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 12 5 (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 41 5 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 23 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(inc h 8 4 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 38 4 (by decide))⟩,(up h 114 [118, 122, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 71 [72, 67, 79, 87, 103, 7] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 29 7 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 15 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 44 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x640a813024043084)) (.fork (leaf 0x1e61dc39853) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xfc5f13e0)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xc658523e)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x13065927a)) (leaf 0x1d639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0x2342681d01e03806c0900a) (leaf 0x1be33c4f88f)) (leaf 0x13a2444688b)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x11361f26a)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x12781e)) (leaf 0x1622bc5382f)) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x144858)) (leaf 0x1fe3bc758cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xee19c1b827)) (.fork (leaf 0x1ee1dc39837) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1328b4)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xd55a3246)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x13b66f4dc)) (leaf 0x1e23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0xb5d64234)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1398c2)) (leaf 0x1b632c4d85b))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xed5d3254)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x1566a5290)) (leaf 0x1ee3cc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 21 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 6 3 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 36 5 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 29, 77] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 70 [69, 72, 78] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 28 3 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 119 [117, 127, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 10 5 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 39 6 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(inc h 1 5 (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 17 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 47 4 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2023e47a8d9)) (.fork (leaf 0xda1ac2682d) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x12b8a6)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xb8d6a236)) (leaf 0x115197)) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x13a844)) (leaf 0x1c237c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xea1cc1a833)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1548f8))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x10a60d264)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xd7da8248)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x13de74282)) (leaf 0x1f23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x18620c21803)) (.fork (leaf 0x1e61cc31853) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xca13424845) (leaf 0xfedf625e)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x120810)) (leaf 0x17e27c4781f)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x13365f4bc)) (leaf 0x1e63ac718a3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da394568a5)) (leaf 0x15e27c4888f)) (.fork (.fork (leaf 0xc214426849) (leaf 0x114e22442)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0xe35bf37c)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x14968b288)) (leaf 0x114a27))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 2 4 (by decide))⟩,(bitC h 10 1 4 (by decide))⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 25 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 11 3 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 40 4 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 22 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 37 4 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 71 [72, 79, 87] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 28 6 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(prev h 14 5 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 43 6 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x87)) (.fork (leaf 0x1de1bc3382f) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xf85e925a)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x11e80c)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x13c8c8)) (leaf 0x1d639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xd219c32863)) (.fork (leaf 0x15224444809) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x10fe18268)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x12681c)) (leaf 0x1da2c4568a5)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x143856)) (leaf 0x1fa3b4758e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x13e25c0f817)) (.fork (leaf 0xf21d42a835) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xd216424809) (leaf 0x103e00260)) (leaf 0x1131c5))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0xd0d9a244)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xce19431843) (leaf 0x13866927e)) (leaf 0x1ea39452865)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xb0d5a2b2)) (leaf 0x12223c46889)) (.fork (.fork (leaf 0xb215429815) (leaf 0x11be3026e)) (leaf 0x1c23646b859))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x129822)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x15069928c)) (leaf 0x1ea3cc5a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 20 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 27 3 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 23 7 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(inc h 9 3 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 38 7 (by decide))⟩,(up h 114 [122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(prev h 0 2 (by decide))⟩,(up h 72 [71, 70, 68] (by decide))⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 45 6 (by decide))⟩,(up h 122 [121, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2023f470881)) (.fork (leaf 0xe21bc2782f) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x10213d) (leaf 0xf3de0258)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xbdd742e6)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x13b846)) (leaf 0x1be35c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xa213c2684b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x15687c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x10d613266)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xdbdb024a)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x14167b284)) (leaf 0x3e8760eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1308b0)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x121892)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x13f8ce)) (leaf 0x1ea3a472865)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ee39c6b8c7)) (leaf 0x19e27c4780f)) (.fork (.fork (leaf 0xb615429813) (leaf 0x117e2826c)) (leaf 0x1b235c698c7))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xe65c5250)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x14ce9228a)) (leaf 0x3d87a0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(inc h 19 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(prev h 3 7 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 26 5 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 12 4 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 41 4 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 114 [116, 122, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 71 [79, 103, 7] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 29 5 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 15 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 44 6 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x610a212422843084)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xfbdf025c)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x11f80e)) (leaf 0x17e2844f897)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x12f65727a)) (leaf 0x1e6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x17a2b44e88d)) (.fork (leaf 0x19623c45883) (leaf 0x63e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x111e1c436)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xe0dba24c)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x146685286)) (leaf 0x1de3ac738af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0xea1941a825)) (.fork (leaf 0xfe1dc39837) (leaf 0x1528f4))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x106e06262)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xd45a1246)) (leaf 0x16629c51883)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x13ae6e4da)) (leaf 0x3d8770e81ce38863066)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xb4d62234)) (leaf 0x1a62cc49883)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11fe38270)) (leaf 0x1b634c6589b))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x12a8a4)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x148860)) (leaf 0x1ee3cc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 21 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 79 [80, 75, 95] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 36 3 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(finish h)⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 27 7 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(inc h 13 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 42 7 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 24 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 10 3 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 39 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(inc h 1 3 (by decide))⟩,(up h 73 [65, 89, 105] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 31 7 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1da1b43284d) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xf1ddc256)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xbbd702de)) (leaf 0x13e2744d88b)) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x125643484)) (leaf 0x1be36c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0xba15426845)) (.fork (leaf 0x102a03) (leaf 0x1558fa))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1338b6)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xd9dac248)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x13f677282)) (leaf 0x1de3b47586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x19222424809)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xffdf825e)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xcad8e240)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1346614c0)) (leaf 0x1da3a4728a5)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ea3cc5a8b3)) (leaf 0x19e27c4788b)) (.fork (.fork (leaf 0xe214426811) (leaf 0x1368bc)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xe45c1380)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x1458da)) (leaf 0x1e638c59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 18 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(prev h 3 3 (by decide))⟩,(up h 77 [78, 79, 69] (by decide))⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 33 4 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 11 7 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 40 7 (by decide))⟩,(up h 117 [118, 119, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 22 6 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 7 5 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 37 6 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 71 [69, 79, 103] (by decide))⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(prev h 14 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 121 [113, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x6704e)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x14c868))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x12e8ac)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xc357f2fc)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x12d653278)) (leaf 0x1e63ac728e3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x2023c440871)) (.fork (leaf 0x1922a444809) (leaf 0x2b9))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x110e1a432)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xdfdb824c)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x145683286)) (leaf 0x1e23bc758e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1422741081d)) (.fork (leaf 0x1ea1d432855) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x105603262)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0xd259d338)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xd619431823) (leaf 0x139e6c280)) (leaf 0x3d8770e81ce31853066)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xb2d5e2ba)) (leaf 0x14224446889)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x11de34270)) (leaf 0x1be3746d85b))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xea5cd252)) (leaf 0x10e1b1)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x152e9e28e)) (leaf 0x1f23dc798d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(prev h 5 4 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 35 6 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 27 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 13 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(inc h 42 5 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 24 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(prev h 9 6 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 39 3 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(prev h 0 6 (by decide))⟩,(up h 72 [70, 68, 80] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 31 3 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 16 5 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 46 4 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x20238460881)) (.fork (leaf 0xfe1bc3584f) (leaf 0x14b866))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xf5de4258)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0xbfd782ee)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x12964b276)) (leaf 0x1fe37c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a233c2884f)) (.fork (leaf 0x14624c41803) (leaf 0x15787e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x10e615266)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xdcdb224a)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x14267d284)) (leaf 0x3e8770ec1d63886506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0xba1540e815)) (.fork (leaf 0xea1cc32855) (leaf 0x150870))) (.fork (.fork (leaf 0xa212422809) (leaf 0x102dfe260)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0xced96242)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x13766727e)) (leaf 0x1ea3b472865)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1d239c728e3)) (leaf 0x31c2b84f09011e2284300e)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1378be)) (leaf 0x3d86f0d81ae3484b056))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0xe75c7250)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x14685c)) (leaf 0x3e87b0f41e6388690b2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 19 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(prev h 4 4 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 34 5 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 26 7 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 12 6 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 41 6 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 23 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(inc h 8 6 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 38 5 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 71 [72, 69, 67, 79, 87, 7] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(inc h 15 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0xf61cc31833) (leaf 0x14d86a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xfcdf23e2)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xc758723e)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x13165b27a)) (leaf 0x1d639c71863)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x17a2d44e895)) (leaf 0x15a2744888d)) (.fork (.fork (leaf 0xc214427849) (leaf 0x113e2043e)) (leaf 0x10e1d1))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xe25bd24e)) (leaf 0x17e2c45782f)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x148689288)) (leaf 0x1fe3bc738cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0xde1ac1782b)) (.fork (leaf 0x1021e43b869) (leaf 0x1538f6))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x10960b264)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xd5da4346)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x13be704de)) (leaf 0x1d239c728c9)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0xb6d66234)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x121e3c272)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xee5d5254)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x1576a7290)) (leaf 0x1ee39c6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 21 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 6 5 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 36 7 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 70 [72, 78, 86] (by decide))⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 28 4 (by decide))⟩,(bitC h 39 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 14 3 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 43 4 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 25 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(prev h 10 6 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 39 7 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(inc h 1 7 (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 32 4 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 17 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 47 6 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2023e47a8e9)) (.fork (leaf 0xfa1b43582d) (leaf 0x1498e2))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x12b826)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xb8569236)) (leaf 0x32c2d84f09812e24843016)) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x12363f272)) (leaf 0x1c237c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x720dc1a833)) (.fork (leaf 0xfa1ec3985b) (leaf 0x154878))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x109e0c416)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x124898)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x13d673282)) (leaf 0x1e23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x14620c11803)) (.fork (leaf 0x1e61ec39833) (leaf 0x168eca592))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xfe5f525e)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xc8589310)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x13365f27c)) (leaf 0x1e63ac718c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x17e2ec4f89b)) (leaf 0x19e2444788b)) (.fork (.fork (leaf 0xe214427811) (leaf 0x114e2226a)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xe35bf24e)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x148e8a512)) (leaf 0x1de39c6786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(inc h 2 3 (by decide))⟩,(low h 75 [76, 73, 79, 67, 91, 11] (by decide))⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 32 7 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 25 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 40 3 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 22 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(prev h 6 7 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 37 4 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 71 [72, 69, 103] (by decide))⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 28 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(inc h 14 5 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 43 5 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x7)) (.fork (leaf 0xde19c2782f) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xf7de825a)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xc157b2f4)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x13c848)) (leaf 0x2023846e8d1)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x20238440861)) (.fork (leaf 0x13224444809) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1348b8)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xdd5b3364)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0x142e7e4fa)) (leaf 0x1e23b4758ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x7e0dc0f817)) (.fork (leaf 0xf21d432855) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1035ff3fc)) (leaf 0x3883906a0cc19031442044))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x122894)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x137e684ce)) (leaf 0x1ea39462865)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1de3ac738e3)) (leaf 0x11318f)) (.fork (.fork (leaf 0xb215429845) (leaf 0x11b62f26e)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xe7dc838e)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x14fe9828c)) (leaf 0x1ea3cc728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 20 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(prev h 4 7 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 112 [110, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(prev h 12 7 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(prev h 41 7 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 23 6 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 38 6 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(bitC h 6 1 3 (by decide))⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 15 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 45 5 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0xe21bc3584f) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x12c8a8)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0xbd5732e4)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x126e46274)) (leaf 0x1fe37c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0xde19c27847)) (.fork (leaf 0x1021fc3d877) (leaf 0x185703604))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x10ce12422)) (leaf 0x1d633c6584b))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xdb5af24a)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x140e7a284)) (leaf 0x3e8770eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0xda1341680d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x14f86e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x130830)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x121812)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x13f84e)) (leaf 0x1ea3a4728a5)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1de39c678c7)) (leaf 0x15e27c4780f)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x11762744c)) (leaf 0x1111d3))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xe5dc4250)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x14c691520)) (leaf 0x3e87a0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(prev h 3 6 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 33 7 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 26 4 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 12 3 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 41 3 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 114 [116, 122, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 71 [79, 87, 7] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 29 4 (by decide))⟩,(bitC h 40 1 2 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 15 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 44 5 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x2102202402803004)) (.fork (leaf 0xf61dc39863) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xfb5ef3dc)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xc4d82302)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x13d8ca)) (leaf 0x1e6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x2023fc4087f)) (.fork (leaf 0x19623445883) (leaf 0x2bf))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x111e1c268)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xe05b9370)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x145e84506)) (leaf 0x1de3ac738cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x15a29416825)) (.fork (leaf 0xf21dc33837) (leaf 0x152874))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x106605262)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x123896)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0xe619431823) (leaf 0x13ae6e280)) (leaf 0x3d8770e81ce38853066)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xb4561234)) (leaf 0x16625c49883)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11f637270)) (leaf 0x1be36c6585b))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x12a824)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x1546a128e)) (leaf 0x1fe3dc798d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 21 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(prev h 5 7 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 27 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 13 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(prev h 42 6 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 24 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 39 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(inc h 1 2 (by decide))⟩,(up h 73 [75, 65, 89] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 31 6 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 46 7 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2023f4768dd)) (.fork (leaf 0xda1942682d) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xf15db256)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xba56d236)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x125643274)) (leaf 0x1fe37c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x20230440841)) (.fork (leaf 0xf61cc3585b) (leaf 0x15587a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x10ae0e41a)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xd95ab248)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x1ca1a432863) (leaf 0x13ee76282)) (leaf 0x1de3b4758cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x15222414809)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xff5f73ec)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xca58d240)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x13466127c)) (leaf 0x1da3a4728c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x17a2ec5a8b3)) (leaf 0x15e27c4788b)) (.fork (.fork (leaf 0xc214426811) (leaf 0x13683c)) (leaf 0x1e635c69853))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0xe45c124e)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x149e8c516)) (leaf 0x1ee3d4798b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 18 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 2 7 (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 33 4 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 25 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 11 6 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 50 [49, 52, 114] (by decide)),(inc h 40 6 (by decide))⟩,(up h 117 [118, 119, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 22 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 7 4 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 37 6 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 71 [69, 79, 87] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(inc h 14 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 43 7 (by decide))⟩,(up h 121 [122, 123, 89] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x5702e)) (.fork (leaf 0x1021c428831) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x12e82c)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xc357f23c)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x12ce52278)) (leaf 0x1ce394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0xf61cc35863)) (.fork (leaf 0x19226444809) (leaf 0x2b7))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x110e1a268)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xdf5b736c)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x144e82502)) (leaf 0x1da3ac5686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x13e26c0f81b)) (.fork (leaf 0xea1942a835) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1318b2)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xd1d9c336)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xd619431843) (leaf 0x1408d0)) (leaf 0x3d8770e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xb255d2b8)) (leaf 0x1a224447889)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1388c0)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xe9dcc252)) (leaf 0x3603c0600b115c2a048030)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x1478de)) (leaf 0x1f23dc798e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 5 4 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 35 5 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 27 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(prev h 13 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(prev h 42 4 (by decide))⟩,(up h 118 [117, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(prev h 9 5 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(prev h 0 5 (by decide))⟩,(up h 72 [71, 68, 104] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 16 4 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 123 [124, 121, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2023c470881)) (.fork (leaf 0xde1ac3382f) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xf55e3258)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xbf57723a)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x128e4a276)) (leaf 0x1be35c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xf61ac2d84b)) (.fork (leaf 0x18622c41803) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x10de14426)) (leaf 0x1a233c6584f))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xdc5b1360)) (leaf 0x10d1a7)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x141e7c4f6)) (leaf 0x3e8770ec1d63885506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x7a0d40e815)) (.fork (leaf 0xfa1d439835) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1025fd3f8)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0xce595242)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x136e664ca)) (leaf 0x1ea3b4728a5)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1ee3cc6b8d3)) (leaf 0x31c3385709011e2284300e)) (.fork (.fork (leaf 0xe615429813) (leaf 0x13783e)) (leaf 0x3d86c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xe6dc638a)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xde1b43582b) (leaf 0x14d693524)) (leaf 0x3e87b0f41e638869072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 19 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 4 3 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 34 4 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 26 6 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(prev h 12 5 (by decide))⟩,(bitC h 18 1 0 (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 41 5 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 23 4 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(inc h 8 5 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 38 4 (by decide))⟩,(up h 114 [118, 122, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 71 [72, 69, 67, 87, 103, 7] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(prev h 15 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(prev h 44 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0xf61cc31853) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xca12422843) (leaf 0xfcdf225c)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xc6d8623e)) (leaf 0x17e2844f81f)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x130e5a27a)) (leaf 0x1d639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x10111b) (leaf 0x1de33c5788f)) (leaf 0x15a2744688b)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x113e2026a)) (leaf 0x3a03c0700d119832048050))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x12789e)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x1448d8)) (leaf 0x1de3ac678af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x620bc1682b)) (.fork (leaf 0xfe1dc33837) (leaf 0x153876))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x108e0a264)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xd5da4246)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x13be70280)) (leaf 0x1f23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xb6565234)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x12163b272)) (leaf 0x3e86f0dc1b63486509a))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xeddd4254)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x156ea6290)) (leaf 0x1fe3dc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 21 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 6 4 (by decide))⟩,(up h 79 [80, 95, 15] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 36 6 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 0 (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 70 [69, 78, 86] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 28 4 (by decide))⟩,(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 119 [117, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 25 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 10 6 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 39 7 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 1 6 (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 32 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 17 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 47 5 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x10ea1b)) (.fork (leaf 0xe21b43284d) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xf05d9256)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xb956b236)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x13a8c4)) (leaf 0x1c237c6789f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xee1cc1b833)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x10a60d418)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xd85a9248)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0xd219431845) (leaf 0x13de744e6)) (leaf 0x1d239c64869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x12222408809)) (.fork (leaf 0x1e61cc31833) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xca15424845) (leaf 0xfedf63ea)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x120890)) (leaf 0x1be2fc4f81f)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x133e6027c)) (leaf 0x1da39471865)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1de39c578a7)) (leaf 0x19e27c4888f)) (.fork (.fork (leaf 0xe214426849) (leaf 0x11562326a)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0xe3dc024e)) (leaf 0x1de2fc5782f)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x14968b514)) (leaf 0x2023c4768e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(conC h 6 (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 18 3 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 2 5 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 25 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 11 4 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(prev h 40 4 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 22 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 37 5 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 71 [72, 79, 103] (by decide))⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 28 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(inc h 14 6 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 43 6 (by decide))⟩,(up h 120 [118, 116, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x4f01e)) (.fork (leaf 0xfe1bc2782f) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xf8dea25a)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x11e88c)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x12be50278)) (leaf 0x1e639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xea1cc32863)) (.fork (leaf 0x19224444809) (leaf 0x2b3))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x110619268)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xdedb624c)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0xee1a433847) (leaf 0x144681286)) (leaf 0x1da3ac728ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x13a26c0e81b)) (.fork (leaf 0xfa1d432835) (leaf 0x151872))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x103e003fe)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0xd159b244)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xce19431823) (leaf 0x1386694d0)) (leaf 0x1ee3bc748e7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xb155b2b4)) (leaf 0x14224447889)) (.fork (.fork (leaf 0xea15429845) (leaf 0x11c63126e)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1298a2)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x150e9a28c)) (leaf 0x3e83f07c0f51c83505a074))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(inc h 20 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 35 3 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 27 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 13 3 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 42 3 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 23 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(inc h 9 4 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 38 7 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(prev h 0 3 (by decide))⟩,(up h 72 [71, 68, 80] (by decide))⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 45 7 (by decide))⟩,(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2023e478881)) (.fork (leaf 0xfe1bc35867) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xf45e1258)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x11d80a)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x13b8c6)) (leaf 0x1be35c6785f)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xba16c2684b)) (.fork (leaf 0x12622c41803) (leaf 0x1568fc))) (.fork (.fork (leaf 0xde14427847) (leaf 0x10d613424)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xdbdb035e)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x14167b4f4)) (leaf 0x3e8770ec1d63285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0xbe13c0f80f)) (.fork (leaf 0xf21d439855) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x101dfc260)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xcd593242)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x13666527e)) (leaf 0x1d239452865)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1be36c678cb)) (leaf 0x19e2bc4780f)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x11862926c)) (leaf 0x3d86f0d71a43184b056))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xe65c5388)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x14ce92522)) (leaf 0x3e87b0f41e634859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 19 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 26 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(prev h 12 4 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 41 4 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 23 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 8 3 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 38 3 (by decide))⟩,(up h 114 [116, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 71 [87, 103, 7] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 29 6 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 15 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 44 6 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2402803004003004)) (.fork (leaf 0x1e61dc39863) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xfbdf03de)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x11f88e)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x12fe5827a)) (leaf 0x1e63ac738e3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x17e2bc4f88f)) (leaf 0x3285509a11c2304580a)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x13583a)) (leaf 0x1c234467851))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xe0dba372)) (leaf 0x17e2c4578a7)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x146685508)) (leaf 0x1de3ac7386f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x7e0dc17827)) (.fork (leaf 0xee1cc33837) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x107607262)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xd4da2246)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x13b66f280)) (leaf 0x3d8770e81ce388630a6)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0xb5563234)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x139842)) (leaf 0x1b634c6585b))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xecdd2254)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1488e0)) (leaf 0x1ee3cc738b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 21 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 36 4 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(low h 69 [70, 71, 77, 85, 101, 5] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(prev h 13 7 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(prev h 42 7 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 24 7 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 10 4 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 39 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(inc h 1 4 (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 17 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2023fc7b8bf)) (.fork (leaf 0xfa1b42682d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xf25dd256)) (leaf 0x17e2f45d8b3))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xbc5712e0)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x125e44274)) (leaf 0x1fe37c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xda19426845)) (.fork (leaf 0x1021f43d83d) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x10c611266)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x12581a)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x142854)) (leaf 0x1da3ac718cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0xba1340e80d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xce12423843) (leaf 0xffdf83ee)) (leaf 0x1141bf))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xcb58f240)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x134e6227c)) (leaf 0x1da3a472865)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x17e2ec5b8b3)) (leaf 0x19e2bc4788b)) (.fork (.fork (leaf 0x1a214426811) (leaf 0x116e2626c)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x128820)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x14be9028a)) (leaf 0x1e634c59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 18 7 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(prev h 3 4 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 33 5 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 26 3 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 22 6 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 7 6 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 37 7 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 71 [69, 87, 103] (by decide))⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 29 3 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 44 4 (by decide))⟩,(up h 121 [105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x6a054)) (.fork (leaf 0xf61d439863) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xfadee25c)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xc3d802fe)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x12de54278)) (leaf 0x1d6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x2023e440879)) (.fork (leaf 0x11e23445883) (leaf 0x2bb))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x11161b268)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xdfdb836e)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x145683504)) (leaf 0x1e23bc758af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x14227c1081f)) (.fork (leaf 0x1ea1d432835) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xb613425843) (leaf 0x105e04262)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xd2d9e33a)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x13a66d280)) (leaf 0x3d8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0xb355f2bc)) (leaf 0x1a22c448889)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11e635270)) (leaf 0x1ba36c6985b))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xeadce252)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x15369f28e)) (leaf 0x1f23dc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 21 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(prev h 5 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 35 7 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 27 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(prev h 13 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(prev h 42 5 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 24 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 9 7 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 39 4 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(prev h 0 7 (by decide))⟩,(up h 72 [68, 88, 104] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 31 4 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 16 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 46 5 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x5)) (.fork (leaf 0xde1ac2782f) (leaf 0x160eba296))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x12d8aa)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xc05792f0)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x129e4c276)) (leaf 0x116a2b)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0xba16c2a853)) (.fork (leaf 0x18624c41803) (leaf 0x1578fe))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x10e615428)) (leaf 0x19e32c6384f))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xdcdb2362)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x14267d4f8)) (leaf 0x3e8770ec1d6388650aa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x13a2540e815)) (.fork (leaf 0xea1cc32835) (leaf 0x1508f0))) (.fork (.fork (leaf 0xb212422809) (leaf 0x102dfe3fa)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0xcf597242)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x1376674cc)) (leaf 0x1da39462865)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1da3ac728e3)) (leaf 0x10d18f)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x11a62d26e)) (leaf 0x3786c0d71a43184b056))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xe75c738c)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x1468dc)) (leaf 0x1f23d4798e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(prev h 4 5 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 34 6 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(prev h 26 7 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(prev h 12 6 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 41 6 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 23 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(inc h 8 7 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(prev h 38 5 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(bitC h 6 1 0 (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 30 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(prev h 15 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 122 [121, 124, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x11620c05803)) (.fork (leaf 0x1e61ec39863) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x12f82e)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xc758730c)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x13e8cc)) (leaf 0x1e639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1be35c4f897)) (leaf 0x15a2744680d)) (.fork (.fork (leaf 0xe214427849) (leaf 0x11462126a)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xe2dbe24e)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x148689510)) (leaf 0x1fe3bc738af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1622b41882d)) (.fork (leaf 0x1021e43b859) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x10960b414)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xd65a5348)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x141852)) (leaf 0x1d239c728a9)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x11b806)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12263d272)) (leaf 0x1fa3746d89d))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xee5d53a8)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x157ea8290)) (leaf 0x1ee39c6b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(prev h 6 5 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 70 [78, 86, 6] (by decide))⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 28 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 14 4 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(prev h 43 4 (by decide))⟩,(up h 119 [115, 127, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 25 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(prev h 10 7 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 32 5 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 17 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 47 7 (by decide))⟩,(up h 123 [115, 107, 59] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3541e3831a89b720ac098841b086d129e13c84a684bf1b5c12f86dc89b304940f544cb905616442e544c18dbe235436e44b5830a20aa259c6a711a61aaa258c7e505d912be39f8741063112b641686930f661a8a255c7f5106112a6380870b1079129e1388314894b16443a08578894703ac076831a894307ac43c81e6893f1aa4416449d847a0a2a24dc2d505a20c5224cc2730881125e15982b90635124e6528cb4887310e4581448f88722c02245c43915fd121e21c8afc890710e457d437f86fe2872240c37f143511fe1bf8a1888fb0dfc50b447986fe28521c5c38b141d11de1c58a0c88eb0e2c505447187162822230c38b140d0e3e1c789f088bf0e3c4f7445d871e27b222dc38f13d511661c789e888af002c4f044558856262a229c42b131111462158986889f10ac4c2444d837a25a21e6c3cd12b1112e1e6895687d30fa44a5443187d225221c6c93b08620e344964449886224a2223c8210cc511163fa84438cea1daa220c33f065d10fe41585d11176173a21ec0e3104d10ee58a8677162d10e657b800115f110de0c0882a886b1ed43d9882b00aa20b2217c7430e8a0c62207c16b0b650186145806105250ede41485b1116a16ba1d7c96112c6022e045882e871f27941ae89e68717280c50281338b2e04cc415438193e621cc4fa437f94220da450941bf93a2273c43689a4819726e406589ba8017002c4e589b913760df400583910856272c0df897b13162674005842b037a272c0df89cd136226cc4d28999131210d44bc437d931e21ac4c841bf937626e44b8886512e5002e21b81bf085626341c8897f081e25bc1e6895f07020dfc1c5838f075e0df40058cb3196223ba005c00b11f90df61be890a875f0ebc48a438f871e248a1c5c38b12650dfe1bf894287030edc4a841bf88560e440de83cd07d226844d1898f1322262c4bd897d12e225cc4b58959129610bc1c68381125624b4493891b037e2462217c93b126a24dc067842e886f10ac1c881bd136a26dc4d28433133a262c4be843592d2258442f8962886726944c78867132110c6218891706522462218c381123510be29e8826885726041b18982872306f4207896c837b10ac2178391071a0e0449e893f126e24ac4968927123606f448c442f87d22532215c3cd12b5103e20783e9076e253a207c3cd12b90fa64a28003128d0f364a9832b12a90ede1bf839112810dfe1c5837f12610e2e1c7838b12410e3e1d7838f12250ebe1d783b7196232bc47643b7801623ea1d7c37d12110e461bf838d125d0dfe1c5837f123d0e2e1c7838b12210e3e1c78391195e32b44754391801623e21c7c37d120d0e361bf838112390dfe1c5837f121d0e2e1c5838d195a32ac474438d801623da1c5c37d12090e061bf890d07020e2c6548ca711c90e2e00588f287030df4480437f86fe0e046558ca911cd0e0600588f486ff240c1bec82311fd002e40f88f080130024459800a86f70024458800a86eb0024457800a86e70024456800a86e30024451800a800f0024445800a800b0014426800686d30014425800686c70014424800680070014423800680030004422800286bb000442180028657000442080028653000441f8002864b209441088388637208c40f8836863320844128834862b207c4118832861b002c40e80088617002c40d80088613002c40c8008860f002c40b800885fb002c40a800885f3204400542ef9012002a170c80500150b7e401800a85bb1f2400542db8f8e002a16cc72300150b4e390800a853b1a1c00342998d0a001a14bc683000d0996340800684c719fc00342618cfa001a12fc67b000d097633c800684b7195c00142598ca6002a12bc59f000d08de2ce8006846715d400142318ae6000a117c50b000d08b628480068457141c003422789de001a111c4ed000d07e6275800683bf139c00341dd89ca001a0e4c4b3000506fe2588002837b12bc00141bb800e12b400241b9800e12ac00241b5800e12a400241af800e129c00241ab800e129400241a9800e128c00241a78006128400041a38006127c000417f80061274000417b8006126c00041698006126400041658006125c0004163892600220b0c48f001105762408008828f11fc004414588fa00220a1c42b001105061328004827f098c002413d84c2001209dc25f000904e612e8004826f096c002413584b20012084c257000904161188000820708bc0004101845a000207fc22b000103f6113800881f7051c00240dd828a001206cc143000903560a08004816304fc00240a7827a0012052c13b0009028e09c8004814304dc002409f826a001204ec1050001026e0808000813303f40004097814e001204ac0a500090236051800480fb0284002407b813e001203bc09d000901d604d800480e702640024071812e0012037c095000901b603a800080d701cc000406980e20002033c06d00090196035800480c701a4002406180ce001202fc06500090176031800480770184002402f80be0012016c05d000900ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x60c415417982f220a22bcc173105105be0b7882882ef05dc414422986ba15e2003c00704510a9e153882c8b5316a441447998b6220a22d5c5ab10511e3e1bd880c855f0abc41642a5854a20b23c5c7d910611da600488128e1f1f4441845518fb620c22a7c7d7106115363e9883081c3038441340df81be209a2a5c54d104d15262a8882688bb152441344518a9e209a1f4c54b104d0df60048494815f117405789d9037e273c4e889db0aba26ec4df89a907d2263c28d8990815f1c3c22889bb13720df422889b90e1e02bc1f489ab1326113c0c283af089610c43768449124a2144493437d934a26a41be83e8815f263c05789908ecf2ee42d08bba8e9718ac2d7417182e220a2141c27d05060c523a3c0b7016a0c52398c82b02aa04ac21b472f905604940c7818a8e47209c10e804f01bd1c8652985dd14a91c7e1fe840d0f6a1e6a38ec36d0629039607288268ddb1bb449c445188a2270a236c46d18f11c462368c768e1f11444e243af875e25920c2c18512e91c1e3d6879a8e03075443a81d88def314c3db8c548de72da415d8b6a8c1b2a843068aa282730a2c09c828c8ddf126c1a183348c9317840d68325000a0c6a322cadd044a2b6a299caaf15622a845518a9511122a32293c6410c29108621087c31059137e149884f051d1356124882e896f015c26a882688af1e9c3424189831220aa229c2250c7618f441588270846015421b444d8fca20bc1248396886720b4134835709bd10ae3dd80590f250e46124846b072d0e3e12283c707350e2e19d8351066d0e0620f814f07ed08961c082250c8a20aa1c0c649104d0dfe08e85ca85570bfc41741bd855620b2065c329096d002e1c086ef06fe0e2c1e68a01071e114c226800b037a0e4421589e1139e278c4c78433019626444e8852712c5032e4b4897d019626444c789d1139e25c44b980c70a66209a065c98b12f226244cf89b10196271a226c44d1332115c0df89ac88a7115c0df84531362272400589e28ddf287c5144381947a28ec3778a2b070228b2377c3cd13fa11dc240845f943e289a1e6c45f0dde11444e483cd08a626ca377c9df08a2270c4dc89bb13ba274443789ce88a30f344d789ad08660fa61c68994879b0e34226899a871b114437786f3079a0fa4376838c8de70ebc4b346ef830a25da376c6ef0dda209c49a84d5126d1bbe41686ef0dda209c49b84d312691bbe415893700b624d2376c93500ae24da371cae9000e2baa36fcb23000a2c92369cb3104ee2cca1adc6d3104e2fa41ad8bea8da72fa438d8bea8da331242068c4a8d9b32541bd8c9688ab32740048c9e88a711344cf8455030a0e444bd444d88a61b341d7844c8d9b06144bc46b186c21372354c127031e0622350c82b0326012425a418592e2024c4b94181939e27442b685670649028641581810142061234ec3250d330d8c18d469386d609041d04687897a16ca341c6b10d051a163cd88d90f291a0e35a83248d03143425d84b68b9b1a34349832e846f20ac2e68237044e0c9211bc82b0ae208dc2e6467f859e0b2418d467d8822018233dc1290bd119e6037807303a5137e41684970636012c26f466390621fd439b87d08cb71cbc39883188b5b16b4414465980a20a9232bc8270a9608ac32ac5570649194e0d881b3062919461498061073e0e5c09f80d5063518b6316820d1051193e084831a87f30fe4200883a8c9b19d4370463190c2075a305c829029e181e4148115031e05da300c1ef022a07622fac46503e6075203cc1b300f1016634586910631015e02c8057105517ce1ff836b072d17c61e383c9063517b641682ab055e215c38d88268457209c2a5822b0a9117ae24b828c853b1b8414e86d68bd307bc0f445db83c2079c051856b83e20c6a2b4c7ab04920a2a2b2c5690ad620f22b1c77f0ef61de43be83250ac6159441e45d7985a1e0461745cb83a6216c0eb45718b9620aa26bc3c9022e0e7202cc05909ae20b22b7c56f0ae220f22e8c5e50bd220f22e7c82b105a14ec20f8505054a060408485bf81420c6a270c6cf09c116be30186168b3f18ac2cf446d88da20ba2d2c62b0c2d168e3ed86e105c21b8c41e45a18dd61b9c192459f8a1e167632086188b2f11ac176458990ee061a2c2c4ed0fa1160639d873906310aa6154882c8afb2964537457b954207d455145778fea1b1c33985758dc222fc36d40e781ce209a2b9c6750f821dda2b0c57f0af1157e2c8876a8a8b31741b98c5e853b08b414e4543985a30bc3c387890649141e33a87f50a0d1406074882681c7209c43180e2865b0cc444f832c8127024c28088268a7b2e345d0437197ea0dc45fb453798fe14da29dc82d083e0aa21bac375191114de1ba8c868a5f1dec3bc883c89f31fd427c450b905a10641554509905a107c155450789da1b5a282c82b083e12d2281c5d70bb620f21e5cc2d079630ba236cc7308da31d227cc6750dad0dd66418375190913de3028603063113b636484ec89eb18042ff831889e71cdc3fa876a89df1cdc2224231846216aa276c6c70631062e0c5882a89d716ac414443f8b4a10fa274c7ed0fe620f2273c39b11220e72272c6df11b61b6214ec29d0649138e320861889c31b3418c44df905a0ab444982a8855b0ab4416436f8bfa20c2136c36f088a20c2133c26d04ce0c5226ec397073e)) (q (ReplayFast.packedGroup 6 0x92c58343c5878a2212453c6e1045a1b5a451c229063122865d88bc4913f0d5c413403580a600d212ac2550f79225e41686690dc20a5c35648938cd21ab2448cc15184a30d2445c6750f661ab2443c2ab063522161e1883a90f32a0454a45a98bce16a243bc8270aaa13ec2a548738c561882437c6fd0dfe14ba330c6610c6121b620280410515079e0f2887703cd21ae065831890cf20a4202811b10ce054c0b848679052101408d823f02e221960a88314846f1244353825d046d217e1b383650629217618a865310b7043c0a587b690a31eec3c9484f851a223c148484d8efa1dfc192484b829e169441441939052064c01f81728b1320ac2c484b490931e9c3cf484784e602cc410471d86d61c72422c217043e20ea31cc11b081609241c888a50729188e31c86230c31210e11e87bc806b00d4059814d0f55210608b8176907f00e44114839844a185241bc8290816046c41ac16f10f605c2419c18f03260c6a412c08905d9208e124840b0515208601b81570f550a16142828706291cd639987350631201e399866f0d451f561a7882e8f93189c30e47c7981e308a3e2cc0f183d11fe6028be108fd1f0e5de8bce8ef72e545d74779972a2ea238dcb6f17091c5e5a18b588da72d0c5af46458c8a1b4a376caa715751b8e5538ac08dbf29f454846d194fa2a5a23cc47914dd099e1338a4a8d9b28c452546bd84ce291234eca311489120e22d87c9177d116e22d87c71755116e22d87c3172d116e224877b170d112621d86e316e110ee21d86df16b510ee21d844908b6120c586443b88762d12224c68708921de456946878d021c6c55e46818cca1c5c55446658cca1bb454946658cca1b4453f466588f21b34538447988b21a1c52d445984ce11e4523426788c211645194031801e0034194805104ce00c2167c2cf0d661ae4164869c8c93177c0d286488c9f190428f86148ac30d7439a86030ac115163e28664891b201c35e4215891a08521c6c38d0fa90ebe1c689bf075e1a044eb4461871a118432789c088db151423647d18a8a1f423e6c7cd0fa1207e6158c3a903b30a461d481b985630e240ccc291871205e6058c1a902b302c60c481397b2121a408cbb71795203e5da8bca901b2edc5e4480b976a2f22404cb8d174520165b28b7a90072d9c5bd480196ce2df23f8c47d169d10e656384388fdf2b2421c47eb953e2aca3f2ca9d15651f7654f8ab48fb329dc544400b8016299a3ebc00b14c91f564df8460871b1f541c689968fab264c4d54455991a1152240cc8b08a911de6468c9088bf322c64840af815e293a218c0af1499002e057800b14a10f362188a34815f1f5422f848108ee02bc1e689fe8fab10c451c47d3886228da22acc8f08a90dd6640837488db31c423647d198de11b2388cc6d0e211f3e63587108a8b311c2a247cd988a15122d1cc430b45123e62085a2891730fc247448797ce122a1b8cbe5090d0d6e5f1837106b62fba1b8c37117f51f265d387c797261f0e5c1877b96da1b8e5ab86df88762d0223ecb1308f911d6588847488e32c3c23846d39616116a21dc4830da61b7c584843b16311b7e36f8b268da71b4c59a443995b210e2227cad7089d112e56a844a8c8b2b4422444838ef2120c3718acf0c8a2b7a371c6e315d91de655c871b954a1c5e54786ed94f61b4653686cd94ae1a1e521847988b228ba230c9d5075d1166340868708f211844fb89d308b11a1e50f8a208d0326f4327c993134d06164938184892724940c24455892611543668c9a88ab115465144938926193c3668c988c9f115465045458a8a316c3688c508a8b151463245a38b4631643688c4e8b471514631448f891e315c3688c4c891f1514630448b89160d6c5f9448b86e22ffa243c48706b62fc2243c37117f911fe23f835b17d911fe1b88bf888fb11f423f843b164111fe36f8b2e88fb1b4c59e447588ea11f421d8b1e88fb1b7c59644758da62cea238c47108ea10ec58e44758dbe2caa238c6d31671116e22d847108762c6a238c6df1651116e3698b36887310e422d864515cd116e3718af4889f123c227864515c9113e3718af28897122c225864515c5112e3718af08893121c224864515c111263718aee886310c423f80af13f611d2218ca1f14490ebe1d7847d08e2116c4fc43af943e288a0c2c44f030a0ebc225843108921bb21afc71b104e0d7c38b882c846b168c418415b80020a4c030864f046905660ac815b01b217aa32ec05906321334340432b88d620ba03cc32b012201e2083c35d02aa04ac083463180021a24338865c8c031f8c3f284d5073d16c641485d90d0d161e41487a70b0e16c2226c7e3089917a60f781150c6218022b2c3290d01158e1ae8560894b04942f444958ef21dec2b2856280130024409426d86c209b20bac35d094903a620e800906aa122424a4063904e018c01780e882930da41e48127031e045c0a44173905205cc4388174846308c441440e381c6039a054c363015116ce2d9882885db0bb441746a380021972248c6a310590dee1bd84908b3304cc41285988f7b000411a44f1800613c2259c4b310591ab6356882c8d571aac41646a58d4a20b2353c6a710591ede1ae810685d70bac41742f185e220ba17ac2f5105d0bce179882e8f570ca40184187830e20aa216c36902910dce1b9842c8307) (q (ReplayFast.packedGroup 6 0x11d623a888508fa2d42473c475169918ce23a8b4a86b70d6c490437197ae0dc2207c4bf081d10a63da84291055083610686331051173e4a385ce91cb1a5c4af424b834e1d0c02c824b0d4520961fe88e484f709ec16888e68e5320bc2358824852f0a5c41446578356195a096c15502591986394866091b30ff42068684900f1b1c403482184f220823f3c46f0fcd09f613e88d890271acc33f86b9102524fe1ec893e90fb21f441540098e260022223c24b088d17962f28a548d9b1f4c3664985904e023c07249838d2e1a5418c49818fea15424bfc7f90a9d0dde1bb8379062925f60e7811b105125ee31d85fd10e523661bb88d892f32f541b8497780b220b24bac4bf051525ce39b883092e323fc14944458e6e1ecc222496f8972032a4b6c3570671124e24988148a032cfc5a3447988b211e42be88b7147d134e4b6882e80b7016c269882a80e7209c07288570a0101be037807303a9233e39287b31091225e5e085fb92422f441ad45db8042006430c8617044a233c04785da83cf008400c856b011e079a2e8ca530ba22952046c07d012e075203bc077011a07522ecc5d9112d17e62fd85f9063125b65dc8303177503ce4e889cf01e61574413496580ee2592316c62d12d718644678616913b2da444e8b6a8f871f0c23f49698c7618724b3c5d7184230346084965811a074a449c82d0e12224a256c82d0cea12b24b1c82902f2214c0bb4961867e20ba460c61511821872221c7b30885257e3da879292bb04f418d407b83a201ec0eb4891952a2aaa361c48f082e2242354c6a9105515ae0f7856a8d7f1afc361831888a704bc229495b806e0a2a4acc46b048e1ac24abc23d0529255626789538976032a108c21109c52236147888d051925461fe85ea927f0f5c18d8787127d253e20b8c14929b14942918318929717dc4a0494980aa14ea463c775118e1dba49dc82b1276251e416882b009a107c15480670a09251602580e2928718ac08788288bd709ac2f54941821607bc2e5493f80060c9247ac2490ca1218e33986a290ab23d430e85fd03cb07a443181e4830f20ac0c38855031124f6087820903a124ee02a85ce92730d3449449378f821112326c7090c9924d609a831a9267087421b47c98c761f2208bc11707920e82498c82f05e20bd4040892f847a0c5221ec08705e101c621e807101bd24b65a98b75167e1c5a0d6c7f70e1d06965298a55034a06b418d46558aaa1952495c249096124a612483fd051515e60b880a70af102c60e880b103a912de12182928247042c09187b680b7016c25b882c924f0ff41c84925848a0e5247ac2250c7607a2271c52109c5204e1b483248def146430b43cd916629044158829145a22dc1e68a4914b9124e47a881288ff124c47a847e89171bdc245435b91ea0d6a3e9c8b30fa51916442864488e322142384475910a11d23f8c8850fe110c64598430924722cc1e64267830a22cc13340af916602ba21dc8b3110a061421d466591660614332445b830a2214459845a88930614459888508922e1235ec18511661af2343c8b3030a1a1a340c18511661a0455d44799166061423c44599166061422c44619166061423041bf916606140df47d980161f623e6c6f70f9911b637b846c8fa31bdc3e845a38dee168a247c6f7091d205e2498816902b124c40a437191ea0dc2243c8f517b6121a490c493180d105e2498c0886fb144c28a831886b311ec20b8359044212241be491f8a261454217491d825e1eda327c64f0c820c6428e861492370c6c2f88247073124660b8805f02ed245e18d85f1048a0e6248ac57b155d244e3d087a51079195e41381af098a195a462c8290b6212f42ec88c4825b106c09684369223209c05680e4921f20a42d988c5918a16b243ec18310fa062a41bc8290082082441b490d96d20b3c5b5490b905a13443e08490921309bc13a8314920f20bc044846b05d5241641885fd0ff21c3a2aec9d10aba273a481c5fd0c7a1852480c185116611642be84790e42290247fc2b5056e20ea47ec49704a20aba47dc08303e20762456c46b115923e630c861d0a3e13da2f2ca53116e179441448f38dee309c464881f0fa2123c478c3750f9e14dc47946078c0e125a3ebc35f0e120cb2005c8b30fae23e451f88f711e2002a47cc431001523de45b8a2a8927300439e8c02830b23dc0c284bf092523de4148493008a061247acbdf069e2f72479cc9308a923c61e680ae91df10641fb48418e4228b2212c42508361e5a14bc18f10810986130877284bb0a5c12e86e08ab315642ad883c898f209c19284c70cad23b6416882b0f76134411b48eb88360fda474c6750eed239620687968d5720b4472882b02621aac35684b7084a10da473c24111b1239641687bb09a2124246cc2530f790d3e1a7882e91af00e43d5426184c21daa3f9c0dd063500263f98008912f1754192422d8dae225c370822d0649234e27f86d6919330d461b83cb183a3082456c08911590ebe52981a114a90e363908a410d3906fe1c681bf075d22f65b988bb968e2d7245cca530bc6295245bca53032e2952445c88b105922d627e8318916727d408e89f29163304461048af94f22a02456c11b03a11ee608d839c80131ee400446a7850209ec18a449f905a1a9c468849e9157294c2ef8a54915301240c14885960a) (ReplayFast.packedGroup 6 0x224a055c04f01562082465c51d06321334065445d8c82149c4658618808f209c415882d008e134438a845c86930d241bd471b8e2e1c6a51bc3470515286e02c8a1a8ed3190c3b449698bfa25a251ac08f063528ce08987b68c4317f4310465d86521972518c58f0451160e41487a70b0528be19f88f494031c4c3818502931b05944c647718b161e243b849ff8e4a21224c7ca3f131e20aa111c2230a5922f65aa882d167e1bcc45e498f8d7a263a4fdc4cf019527062d188f0808f011c416498f8afa210423c47198e321da22f0c1ed03d5177e2ef85e1064922fe08789a88caf209c32084c68ae3125c2a4c20d0c56284a100caa104022a8a262c6550cae131445f8548846f20ac41684d10c821c542b88237046601624b7c4c312de0c62023c059008d23b63fe84428f0b0d8c192422b825210b2023c82d1056134438a822b11d900ce01980468f071e0c3c2883c91671acc192438f939e03cc1c7831a910b133c4ca4817983a30844e047cf8f9e14da241c059100d11fe106861688f327ec4c7847886b727fc4fd898f06b506164ff898f13f6205c23f8885030a22cc2418bce91e72804479490193f6263c480471b93fe1c6a404c9ff101114f64ff853c84cf263c1334665931e27ec332445b93fe27ec4c7881708b51af64c786bc8d0f263c4fd86868d03263c4fd868088b3263c22c41bf931e06fa2bec9fb0af91f664fd87d8801727ec0058a7715150dd650083748a6f280429b4a2993fe2e22513c9fb14e928964fd8a72944727fc5c54a2188de153209fc29300c204fc2b54a1f932a05c22d3c0450b4e05c250ec6030c0a01643cf4a1b905a1c542668490943319d43ba48698266110a023c0470f550cbe1978869066d285e3db874692e3162c3bf8770867b0cf44b849978ffa265a018c039016e00c250ac039139521de10c80ef1309048609087b6898f209c287871510ee131a224c34710d910ee4fd89ff131e10ec38d8a03089123c650087d111e1284e414811512c603640eb4a118f4e1e52507c089105d1b8e371844a941b180c3a289ae851322541444a0b82260742504c54f11c226ba07dc14101f60c6a503c40b0511281608d81d094072d4c44e8b54940331ec3ff8c7c93ff2dfc41782d7170125264a4882c93fb089430d489f90621cdc3c542058a36143c44f832c84030814100831a93f729a40db8a6a922b2a3454c891492ef00fc146487582d220b4267897687370e7c43a839a93f315ac38049f7807e0ae444645eb807e17aa361cbc50d8527d64a78c248d131a24347831892b70d344ad486582a621924f8c5e913e127ce376864492a30c6c01e8950808b12fc0228828882709ac47f883b08260aba4aac2490525145e28b868f12a927c62b5831b010e07624f7c121063527b6124839491f7046c10488fa86670cd444d833291ab0d5c05683348d7f146446a46a386321afc351497792ee127a068c98f01a2031c4dd89cf08b1258636586c112c20cd2083c113020d27ae4c788271372157422c49918ad607aa230c461131f263c28d899093d3134438a86ae93cf18cc5b046c392f21b0a3dcc3ff0f71279624b81fd11fd278e08c81d288c311840df855d1375235631586188ee31dc446a8772871f0174032828e868b09141c78875073d0cf619e834493c32da433f8b6a93bf112c5558abe93bb2da44098b6a93b32764387411182220e5a03ec2ed00fa0bd21adc81706b622cc442818509062f4a225c8170895191640b8644889f205c22747ef902e1fba21cc817087110ee40b843a8893205c22449db88d6046c1ca88a5072d276646685508ab31f7c2ac49d785760a4a4eac46f0aa1274e3dd879e939b1c741fe83f6939702dc02787aa939301ac03681e0915f20c4360870e873b04641e4839c8a672abc299860d115d074623581d0938f294c2f38a54938b2da435c8b6a91bb1dac46e876c8f9317bc3e449c389921ae435249c1986230cc2eb8c0d0f8926ae6168c2f0f1226aa1bfc1f306fd26fe0028324937b07bc0eb40d581aa0e7a22ec4fd08b9268e2fe89a28e6b05a40bf857f0b1e1cd2284c82d092e14220f9c1f303da20ea039c08f00e526de0f7812903c9215e41682af10ae06f24dac82d0846015415249b38b2608a24d8c42907ba1e6a4d7c8310d961c3a4d6c46f0f15205e566820d159502be40b80af11022922057c0af14c122065298a551482220451f49ab985a24fc617442988521ecc41647358e6a228a4d4c1b106f224724d3c089041207440bcc883039d00b601681788843108420c8772934718ec30a424f849e1ef24d0c82b029e10da28ec51d0a3e0c624cfc82d00aa0d5c1524195832a064441d4077863615ac043806f80ee023403780a8933b0cfc1248060933728b4366882914ba297c45b8a3f0d39262e134898a8c4318f42878620933318f428786208b0720a42ea85830f31016e386835f0661015e02d8057104d265e2ca87b50ed5265602280ca932710d421b498d80b225521a2c3451075262e19f8336931304641ca498783ae21840ec42f3905e0bcc43082f4911311a41bd48158c7a18523f5c7a70f291f763f587dd15422a8c54c8889151908be295822f0a51121e28d8616882f121c20b4471890e2052225c44b08e110c62188a60902f02bc5314417882e205a490c417182d11f61ad8bbd17a5)))) (q (q (ReplayFast.packedGroup 6 0x6dc30b42f784920bda565c827062a1d1c0288070958717c4115c31b0ad608aa465c0591195191654686448f071e0c61648f1904e024447849cb862a0a144e547b986c217c43dc43af8e3a2b2a0d2ca5314aa0694414872110560ebc5614af58c5211ac043897d841a18ac4be41ad906217f40d64af3813e029c0c341719052083408d817095e30cfc4944aef8bfa1c3a576c1b70bee21c2575c8310d82198a574c82700aa038a573c8310fea22ba219c27f04090f2600c801b003a10ca1ccc11907920e62439c98500dd0fee320887286930fec242820f06912b9608c8ae107292b8e08985ca81ab03541cb4ae181ba02940c64adf895e26ca56ec2a902120a921e8c62b07a12ace1128ab2955b04945564adb90621fd42a84ad9836e1692405c53d10152b5e1df8c1c95ab0adc26f41fb85660ae40fd42b184a20acc15842c18ad60b040f941ff829e20cc0c641fb83fe07ea2f6c6770bd91cc610e87308ba716442e94acf924629745678a4895a7167c5204ad18cee19d44cf41238246094418d4acf8b3e29024ffc98313fd2b3602c89fe80df15ac037831a943b1ecc50e41078362041a565c3150ca6041a564c62b158925fe41885fd12fd2b1e553831500a6136a562c37d0c2d2b0e0cd831a92a30894560421f83de087a2f0c04d0551087e0f88950842f085c2f042158e8e0cd2074c47b043e03a2109c21504252b06315850f0c312afe3d1879e957b0f2c61841f783ee23fa55dc21d09b52ae62ee818c954f055c5534ab5814a03740c34ab38266170421b42038b2608a20ffc20303fe0c6a0aec14502ba10b2558c38d11ee2972556c19b10f9097612e83249557260c37d408386aa0cc2037c08300dd06660cc842c91231a34467413b827615aa225ca811122112a554c40507010e363668a5d071a2822075c4af10c501ce41380eb00e526160f7898481bf209c0ab8155062a1d1c06f4aa782aa0c524c2c1190b95211e02988468c4f17dc313844e9187209c0758984889f185c461861c87a3146430b40f79556113a07ac9d1139e03d407983d101ed2a9619788268bdf143c2f74a6988c229a254fc8310bfa1fdc44f4a9d96ee2022306c9f30c1a0b2a54bc18f12c529a63668a5c944720b45aa86f314d1119e24d8a2288ab0ffc08d846b07410d26233834886eb0dd422a48d18dba234436d40f781ee2742485c82d0cea1c5448541af835606ba549cbc106e128664738b6092db2f0c1b848bf8e8e25b22b7c9d10ade273a264c151117d127e41684c90d72127a224c273089112063fa8a1888bf117c2404a918bee18a437b476d8b161db2359cb3f14b628a45b48b6b0d661c5a547c1bf0d39297e5bb8a0c944f2e943bc4a23867e0cba4f2cc13184230dc247846d06ea1154526848b079630c24b7cbb317890b2e53c86650af627ca162c1f305960b12182c747025e07920fdc9e503f623fa14dc26905360c1442946498c92294a2efca530bbe29523f7c51502ca25ba310c62b0c411cd60d385ff0e6911d63f78474887310e423a47f18fde1fc223bc4390fe10dd61ba847688bf0dd422f480994462022512ca23173d28365118b9c886310c451340af815e289a227cac5089d282652f8a248827104c416498d82d22632102c5190409169e5068830882310442d349fd941220c243ac16510e9270e4e1882c8497068c1254959804200744ac494b836e252a4d8c361029e0ffc4754213841a084a4a2c51b13f9103e20689b086cb0474207427b86ca09ea096c12d105503ee04b80fa8d872ec436140ed904e03b44a247838f0630ba545c24d0f79037e04880de942b09d450a4079810201e253dc59311d91a0653d85fa829b05340a583148c8b1a043224a15829a28521e8c3d307a20c6a544c62f0c4a14ba52cca5918591da63fd876894ff18144c146e395561b8a43bc877104d0b16162856a94fb15ac4384a7b978229de5d28bac898b20ac4138641008d06be41381af098929d60388496943720b433a8a1a94e720b424b831b049a0ab2325c64b0e3115f62be86d08a3b123c28e43cd879a28924cdc99b144928a65ba8a2888bb143c22e4a718c762302537c82b148222dc21d4815867e0cd2388c90911ad1bb624b88528a6f274407a89ce8a3b11b424583750e2211dc29b845481f3147440a40f7939e03dc07c46998dda19122a1cc2d185e150c1ec83d70d31281e01f8a068cd71df4335877491e3087406f481f984a23cc40f8c11181a175c4784a6d8d1a237a535c92118491ace35982c90c8a290c376ca4f0dd9271659f882d16aa1bcc38d492d91562432459cb6916d627144594223844614a244eca29113a24b2534cb5d14b5299e28d861494cb0da418d461b9586113a2f7c5ef0c52186a531c5f90c7a230232dc65b0f352576033895c94bb297451248df8f2e237c3c94a61856612da324c64914a9296e5b98a28858b0b140f948838d3a15f20f1c88303c529664498c2e94af17f4460487183a621c40ea4a518afa2a0a527c57d0dbd2936388853694972d245ae4a478dbe27ca522cb7314522e62521ca5314aa06941b185de947b18ec4604a3b975a225a225cabf089528e601f82b9051d23c661a848f11e103e607c883a867b09a419e48bd917a28a2429c29310a60a42343c6870c89224e1eb83d906352086410882c90931cb442448218d66) (ReplayFast.packedGroup 6 0x67c3c688dc845325841af8357105a01e41148c3d04e620bc19f81f103de0b142088c3d04e620bc19f835d0b0e18ac3d3857f0db2011430885aa8db330f4139888c8b0f20bc4148611111910461be85708453051c3dd86a908221cb41ae8603125e230436d81d700ee047408a8549045216dc2c3441186320df402c8329099e26344e980cb092220a42088677021e2c02308c82f007200fc18a856b047a210c09a82f28ae30c6402c857100ae157c06545718d520a3418d804500be032c26785888abf011414644f391fe0aa2003c0a7000d12fe11e874682b708f40ad424d8f760c644c684cf10ea284c33f899682eb146c61e8273067e05d418c898d099e20a450981fb132d048e05a8c3d04e620b41268123105a146c11280d30c3215c4154412383d612fc0678abd07920a940918746897f20b428d81eb019e10dc15482a50f6a125c33b84f3022a15242c385b70c3109364168099013e125c12643a79056087455d80cf09410b1e10e81331566033c0f541479056087461e835713b612fc4168869086d050e106872d0d921b1c3608c3d04e61b2c417833f065e0fd41f083f1090a122404688db02861b2c417833f11b6276c4b08487019e034c25081eb02661aa43da84430ed620b457f804b13dd050e0a1820d187a0fd41f583e107e212142448273105e0cfc24383170a36180c27b8147131a016426786a9132e20a4442828b02e608f41638a16828f30f4139882d054a0aa433b8497028e2af44d48746828f0834396882f067e231c3da878111ba04cc42a87b7085a1d1c07e823d11fe051c179414392c20d7c1a98357105a1eec3548143187a0fd41f889a910d21eda0a1c92f06360da40a186c706521eac46b84ed09ee011441488c10c2e158430885b7121d050e18a823d10860bcc14582930cee01144e185a10db2024c2af831b136e128423983a7043220ec0a1822a8abf157c18c837d00b227ea497c061006624ba4edc35701b6035c41684a110d207aa4cbc28d0552011402c886a8d5320bc12184b7027b04f417944bf9056087455d80d70941114e41782490e510236046882b0bfa28f2046cc3d011a19dc33a8127104e18f452b412d847a0bb2093c82d04fe107c4cf408d8bfa023441485a5123e049c41788db0d960cfc3c5846f04920bb2046c08d025a114c25f44f5904e0d5c02a8070897f20bc12489da88a71cb42fe8127105e236c365833f0f1611bc12482ec825b0ffc61e41278d921b1c61e808d132e1b0441786cb08a604b41ff812688a717f4460863d104e30f441485a51592146c1ae88610102021c14284f5097e0fd424c412d810e20ba093c081187a20ac20d814f0bfa2304112863d104e1a8409386a914360d740968453021e0c64564837d00ae20b4348862d143d286e61e8285067e28542338243062a0fc40ad44f58a3630f41f08498897f20a43158c3d1056106c50d87a70afe15841db85ab026612fc0c3833f033604e427a4a1b987a25641b0839d133a0c6a273c361078a139a1bdc48506f5265e2fe8a708b7f11ac2df48ed810e074a0e7c087039d08e611c824e8b9f1684272402d90660c6c01684b4833f06440cf83b689eb0c6c41981a1076d10f64178465060210f216fc23d04f90b6e41687b3143503e6202888c811b1b0461e8273105e0cfc36586c70bfa13d40b48aa50d8e17f40b480f9104e236c61e889f08de0fd41f58737132e20ac4608515043a18d431f8617041a18a431782db187a09cc417833f10561cdc365835700aa258455988ed133e02342e742db905a1a443d984430eea1e7c55982df05b6015c5314aa581f22a9227ac5fd0d8e1cdc41788db0d8213b453d8593136620b427a876e94c720f4381849089eb0cfc61e827f09ea1b2c585832f14c6209a585c11d187a0fc41f0889f0ea60e42077c21b01de001a10ac35704290406120810102b51b7639b86dc805f0624017843691c7238c3cb40ff90f6060a04dc51b0a320cd2046c08700fa0bc407f8097011a1d1c04d81ce91ab0d0c46a4b098f4e01044144a118e5a28422eec5dd1335257603e895d05e92316414862b118925fe41886c112fe238448249558e121fd433a86c1114d1a7e33b869f0549220e1fe895483f7125c0fd873b810e21c2374ca77178d1b763d9868d0f251b6e237878a8bd714c4295808b069e0bb206cca3f105620a451587211105028e2f581cf01b2028c43e455f8e761ed42af45ed8dba17b436d46e58dca1ba441e4a078572281a583c7c113d12af6416841904a60a920c2cb91030929363e088dc82eb180c0ba448b949a14743e38abd091513e638484f8960b2f0c2fd4b03905a0a940288b0190860c52126c8570552012c028831b049a0c5257fc67309ee0ca418a823d04a92bf633a882c8bd7027c053887c8b7f09041cb42cd841a18ac040886512310b1e03385be858b07bc0f882c5058e0b3418d42bd880a006400d85ea83e70af40f94afb87820792093c82b10660c6c09381868c6312bc18c84e10c612be60c9831a956304940ff4a9b831e04940c4411187fe044248ac07d0ca1228e10381d6902f164445145f3823617ca28ecc1d1826308440b8c370a391cc6415841f00aa1cc244ac82d085210d41528895054d238e47187948bbb1f4c4158a4114922ac2299ca81122a2a6c299419b8bba066c4154af7841a)) (q (ReplayFast.packedGroup 6 0x120214cc7f50dad018e36087090d1e149403186fa847f12fc48641e38e6e1ecc3c9419f84d212b2031c5250d1e225413981690faa19d438487370f661e7c20680cb00ae133c26184cd104e20ac03187b30e6e1e7c384814f03c6107c0a7869f043a067c27741e391160b6416e81e30d8224120f1c69f043a13bc240872f04ae166414c82cf091a166a031c8290d1e233c4158827043a1cdc44a86c1065213e408381e302620d8443e890500c60ea40f04063904e0e6c1a2823f0e8e018c25b41e38d821ecc39b86750e121fd4277848104ae0a720f0c1e303c1123624686ba8197124435780cb0576157a44ac7370f661e4a447c1b70e1d221e1dd843690c31fd42a488cd0e1d1fa62fd87e7944e2f0a2a2c1b70bee2182223c4470fce15143f441fd8f6620b2077c1fd01dd132e41584d10f82132a43fc20d0c31063610e8055031921d6139899c90d309cc578417384f220fa012c173004a1622430c209115920d641884ed0cc5205e0a788ea81b3118406c447988d623b21cec90108f220a21ccc39d111e0e6227cc09309f110c655a8af30729048e2188a53015e248c5168a2b10fe295205cc51b017104163148122805b00b44144101820a04023f9c169102d1fbe563882a8fb717f44cc41cb8396209a3dbc16915bd1e3655389ca8ed31cdc50e40eb834603aa36cc17b0fdd0b6e0b282da8d3f2aec4154611953620aa2f9c62912f9179e3d988948b9f2ab441543fb8a1e0fea2dac26b1551161e3df87688b0b279428e454d90621e2c46d854c8ae31f6c418428184ee1a7a083c36d020d00d61408034813302645dc438d871a266a2acc33f107d15264c088308a1b05ec0d388310fea1612279c01d0032069225fc023003e0692227c5f70c52113a25bc65313211136237844d105e22944f644b5881a238a166c46f0fc6283c49e406d940a0b3403b406980d201b4438449d909a0c9433688c688bb046c205839088a320d4414437186e22f0c5c88778825b04b441744118e4e26021d3caef10610c5e3fe88d285eb0da43b342df8fc2156206cc98f01b10b1e24b8297905a0ab442c82ae849b1fd43704239905e09242cb42298c8213dc46041eb88d609042f941cf9126231a0e5c357159507166188c67138100263218008838309fc46a419f826626820bcc6550bd505c60dc808c82b7179c2d64149844a087447c8826828f07bc0c7842c828707bc0a44141823611ac0bc8a04818f07c40e740999776134c443408d904e195419284fb08a1001e0038827187a09cc417833f0d960ff4124808d1056167c2878641105211742938619036e180c106846b098a17a403e8a070d520c6a046c6c70d96236c00388270132031c396808d028e1434194882f049230f41fe8273067e05040db85f708d60bcc176807d0116020438e83af108604d40ad862b0286048a0adcc3d04e6210c09a86770a1a0ff419f88f9044a267449481010ad601141b484d90a62024c29c85570b9d0506417824907fa212c4d685a5089e0bb417a807d105205c4106803f052e0c6c08d808102821a4c1d741478132001c46d86cb0d8e13b461e872d104e09cc417833f105e092461e83fd09ee143c4d6874b089e212c17682f500fa20a40b8820d010200fc01c83af0c161c7449a88428287053c41441238c56152457c40c7905e092419f872881331b1c4178249187a0ff400388270d8209cc19f86cb0a1e056c23583f107e60bb424c80810e3a0ca401384ed09ee1d2c0b88616800f1b0461e82730d9620bc19f832f07c20fc446d815b0e5a05d43608c3d04e61b2c417833f065e0fd41f583e107e2023446d872d049211ac17982ed00fa0204003820d038a072c0e08143074220ac0a38ab5028208744b0809b06360e9c30c8947058e110a003c6c1105e0cfc23586cb049201f417682f30e5a1b1c61e8273065e0fd41f583e107e2236c00381b7038623043c583a1044a1d743b28141013e026409188c10c562b242b08975018d048e091896282eb17dc3f1878a82b720bc124846b00fa23d2091c9190fe5031e2db85b4813f20a431589750b550266417833f10561a8450a8a9b0ca608f442182f300fa24d2003c72d0d921b1c3608c3d04e61b2c417833f065e0fd41f583e107e21214244808d11b608a461e83f507d60f841f88485091209cc417833f062e146c00381f103de0b1404c857106ba1d2c3a38829047a210c4ab803f05e604d42b54099905a0aa402584b70ad5001e18b872d187a0fd41f583e107e212142448273000e146c18b8c3d07ea0fac1f083f1090a1224139833f010e21840eb811d0246031c0eb872d187a09cc19f81330132027c2218747047208f40308076818f031c112821d01a6299c415860302ea0932063c08710c2075c091811d0a3630f4139833f03d6033c21b8175049a0d743a587471426056a003c5f503aa076436d811d0c0613dc003872d187a09cc02c80c700b2146c19f8225043a18644158943099e21ac3a380450939031e06380590a360cfc4c684cf10d620a4022810f097e0a2a063c3a70886233c099882903d6033c4d04007905a067c003882d016a30f4139813301321d1c58182df0cee1ed446e4007800e086406984f2800f20b40f580c7019e023c15488ff000e125a0cfc82d187a09cc41583a7043a2524093805511fe19dc21b84b50266) (q (ReplayFast.packedGroup 6 0x27962be857b13bd1ca61a1872893b3209c4dc89d893b713b42a449d98aba1af240fc921103d269e27688608cb3293c47b86de8c3f11ac4d342c3837e2b3c4dd42c18c56187a0f9c1f3058615aa0f9c1f305810a0e41682830cb20c524eac7c10cea1aba0ffc41b03fd272e546857b152a03da0dfc1bf14ba28244408a8e938717bc5248a0912fa28b454749c1905228ac3908a68913b1b345288a2d0e42227451547e58fb21f92133c5ef04cd24ce5bc8a0c91cf2de4512480996f22022468cb771449200647388008fa7239c5b146338c662002368c63316c5048e0918a84815f02bc542400b815e002a1cec39d0da11b7e1ce86de8d9b0e74541446188c21b3232fc4610fa506fe0df86cc805b00b441541038cbe0c62080c103020109b639e826c88c70d84231448d891a20ba1a9c68906a517b646885ec8fe7069c3f948638e8224ca39cc73910c5235e3da88d68a0b14144154411882220c203bc01f00ed24f649e883082eb05d44184859836221623dbc72d125d17fe2ff87b68db305a436c49bd937a20c203cc0b500f103ae0bd80ea93372764418485b8362216a019c0b70065223e39e888e90ff146c43f42db82d20b6a4b1c1070bb91f963ee896308711f26546857b0fc9159634885648bdf06fc3e945dd905e126c22944578e5a115a2b2c4cd0ac911de55b84771396002c4e089c30fba2a1453c85dd0c7a17ba2eec9bb037e266c3e485dc939702bc09189230fa6290451681bf13761904287862b0c312226546857b1111137e12284de93872a34005857b0fc927060058a870fb926f639b81ac849b19d412649a188de15c2472c73711c926664c1879e899720ac32084ca8ccb146c2d2460d8cca183203cc2d500f1165e41383570b2d09b61b0826d04ae1202499c591126d218e345886291e317c444982d891af10d4214882b030621ec46b48a98c76295a3a6c08b14f9079e0f383448e0f0ffc43283f6845b16442b041f983f208b2322c74d11d1135636584d51229183630686448b2f209c02a88f089171e8c383446d981a3044464848f08da122c1ba41a19056068445440ff9056108c0988597043a015407f48a99056087445440eb834e13b4075408384fe12240414043808601042d547e788521064356449197221dec3f341f983f21242481c8310a1e240a44ec8b710550196511889d14b500ee01d806501c5061e4158195029e061a220c6cb1061004e009800d0936110238bca5b1452280c38b4453905e0d34229459790560154211893288d30814314861686f720bc0408596868311a4105834106f5141602a8504932f180c293499393a2273c079856713b923b631288ed0c5d263e41487a7076d23ee07f8436906f2d5441686f31009042621487b50f6610d42c482a510560aa4084883282b305640b742bf857e07ca32ec743085e1d1432e455389a2154a1c6c38d08c226944148041124620dc47d884f147e0acc52481a514b92606396868484a720b41ab8252824f20b4093827f06ae0154084853a92fb20ac51f8721070d258e299861a80ef0064010807681b3036436f462f8c4a18bc41e49578f6a1e7a4a3c6730d450bd617a809891a720a425d890e9007234c5dc48019002200c5018b60928719d4583469d88c21a722a9c7150aa524ce415813112651ef6079853714ca06021c3ca4914b90bbe1c38c2c85a70bbc16982e110791a5e34b856484e309c43de41d5811207544ea493d8e4e2b9a49dc46b130924d613c895a8f2f1ffc36589fc8ccf1eec3468796896b09ac25a465f8cce197c351488995322aba078c0f105f602a22afc0d9148d136e4e3855e831729e42bd8686823f047c0c5402b86ee00ac26d48878762221a1a5c34b111124be3d3879a923b0f7c20684c2923309dc13588de920310a420f879a91fb1c84414486190c220c247cc40f055119ae2f48405057a298418d4253905a094c4da41f983f21ab22ccc7270cd516362c6877f0e4a1dba2c1c49b0259065e41485830f4e20ac2cc81970f31216e095885a8bc725c44154197832e178c4144345905a125c21185e10689094624b825103791bb608a86ec8e5f0acc39748ed92261c1a475c40d16120a2a3c7c7a50c5e1bfc3f0878e91bb1a3442847059062180c573455b90621814575454b904e156c382854a8b93015c21485c9086d236e32081ae8ff7125c38cc24310a5191e3fd86470f621c6219dc33b1061235e214899289b307bc26c48d38dca2eea467c2b3057201da466c05903c522b608c89bc858f20b413482c691171a340f1468f8d1e162c526839e90fb1ed43c9452b823a0eda25ac3fd11dd118e1fe88ea869f0924149888309690a4620683fd0f35017e02f8290860311bc2a6428f905e118c18082ea81bb0a4c1a7828e814b03740528598851f0a3c02284df0a5508ee11d8a8a824320c439b8548821b04340904859822624723c2c40504d627da3b6c737036e2b9a397c24305211aee0108023105a09ac24b82510832215a34fc15304f2235a275c11d023613aa347c7890ed9166e49d882c8b3320ac0c488590315157e45c87850349130e39b87b50f350d4e18c866f0d450cee396833a850f1ecc33540038ece000c04c4033850e00ca19dc7e30a990cce1a9833b066512b6237878a891b091c15582ea868b23f418d42dd881a0ff447142d98f66) (ReplayFast.packedGroup 6 0x12d64d38830857f27bc41841f3857e07ca158c269056111361b084b488071f8c226417f82fe1fca137c2d104dd0e762fd839c8683100c1a046cd86ce21622ffc17f0bfd1ab634886d88bf71184366451d90621cdc2fb87f5135e114a127c909049d0b7646c82dd0d221602248cb91087612443bc85fb0a3a1f0c0c2800304ae2d52133c26714b917263da879a852b102c14a44b38966172435649bf974a0612042c49711fe0214147481584d2205238cc33f0e3126d64dd81f50dd924d6124893483ff01240ff490594b626d403248139026220a473c9c900552346043823883ef07dc24b48b99172271c48241bd91a206f4473456d93a215b44e7411f8296047a46fc7bb11bd26d64dd89b4847f2d4c11f882c92a7247c4a949b593261a1a4a9c745085e01644a949b396922d74032495b83561c6a0facaa303ea2a821eac023004227820d5c1a903560f520ddc1b903760f52499c01900362782497cb3f054d0cee41885f7067524164df81a491e71c6c37589dc8e2f09a410243858e2e2e62177cc2d05de29641c2807c916717dc41842578cea1ecc3ba82570885029e13482b905c9019e05388310bee230202fc06700bd2266558831a814f029c2fb88308a632a542984597904e1d1c2cb83148d6309fc1c040179722297a00ac017002a242423344b194b6239a1dec3bd13690a6e416827f13d907f628d8616814f20bc02b82250b8a0a6c2588131067e20c419d82490cc61fd439b889f0d962364180844d00fa189c26e86b1076207f40c18293014e2572258c831067e0cec12487b30cc61fd439b889f09021b2c46c8301096201f43138893039a0e52313c87503fa2672234c27303f90a6e41688310b8a0894314805704d2189c20586630fea1b2c44f882f08de0cfc12489f700fa2984234831b090e04944b0829b11f5189e414882d04d220c431484870c4e209c1ab89610cc509be1378842910317ec04c8bc08a5b1bc429642a7968e0a9a427c7b31101077e528857c83bb077c0ee481f829e078a408c7b315990a9e3e982a68a632adc403411f831e047a088c24902e604420eec1dd0a6105d6418872702e9129e25383f68e571cac2b143bd877a0f0447d41fd84ee09a40fe879287bf1cf41ef840d0d0908fe36f89f3167e1c6c11f843a8e030ff4206879485ef11ac17b40c18182030c3804699951a15ec34c48078af6277a3fdca7913c90a5612482948ea315c43a888c68f931f7c2b8475f8e7a2b9a368cb470da11cee4d983188e531ca441746ed8d3a293c4f98b53105a1c6c4c9843a862f19c43638715062d1ba65a486d284f309e40ab84628c931b7c52780f30c910ac6211805506ae0ac2127c3150936093a2f7ca35132110d6414814f080a064a1eac8b30de620b21e7c8310d8e24121cbc31b092e0b921c6c46112fa28b2172c347109d0396124827512b501ee18a885f02260e4201dc82f0bee17f42bd8ab7151a29e428789bb00f628ac0df8a81152a277c2f780af1112186c59f8b470fa61f643e484750c66180c30288cd105a1bcc54e8b5516ba22f4473851904d2209c1ab891f0a2a276c2378c6700762f3428d81b7187a0cfc5d28335176220441728b3f0bee17f42bd8ab7151a29e428789bb00f628ac0df8a81152a277c5a386030c0a23345aa8b5d0bde02bc444861b0fa622f447387d90f9211d4319882d0de62a7428c851b174a2ec44088269104e0d5c6338829123e2f340db8c3d0f4e24bc26184290bce10d45c8882b14820aa456e8b99043a2a3c37484f512f2125c0d28417094a293c56b89f301ca207a172cc0d092605345e28979129e23cc60885fb17822eb45c88b98829b2ee404c82e503de278a072c71b092217ea03dc5fd0bee29e428789bb0bde02bc44487d90f922adc30d8475167e18cc41385150c060df448f803b0a322f3428d81b7187a01ec072882d16aa09a41ab86f313ce2a743fa867313b6319c237882f17220cfc52f8ba5066a2ec4408814d08de03fc3da84c308161d2453087770ad604cc43881e505d2021c1d4828b06361bb411581670bd1053660e8109105a17dc2fe8a8d036e0534416857b14f20ba417288530dda2ee415989f1178a25e420b881f0bf62f045d68b99117a277c54a8a81071a05b4411438d945a0e320a6caed03de1fec2b5410983e21cea072c07b0c060df448f860500b21a143af880680f7180c30288cd0c060df433981b70bee247c301837d0d8e1fd44d0803b0a36143c000882d00f60924417407b84d2209c1ab811b08160e5c1ca88a500f6209c1ab821d0b2e13d40a6889302121dd203dc82b118e224c1ea83cf10ee023c03d896501ca082c110833c911b28fc4e142a794be24cc0deca0316b9017626f8872809706f444c82a68077284c415851b0c0a180c287891f104e10ac416804b06ae038c01d805d105a0d5c02582690552103c446882e9427146c509882d009a143c48f882706ae2ba401d805d04d20aa4207888d105d285e413835701d9284e3028603119928364c880930531044618a871d0221137e15984de941305fc0d1860515911a9e205888c84a720b400b80150d4e094a502c2250c3127f61b0839a8a5308341048528910301643c9446188c2297450488810d3923ee47d882a93f7293c371484f807a213a4f7c6cb0a9127b64138357104e20b441584f50b35))))) (q (q (q (ReplayFast.packedGroup 6 0x2c145dc8bbb09a61de437586e713ba177c24f413996a62cfc5a38b5d0af62a344168a7913661acc47e8698825317f453840db982623b41e5839e81af15ec5468a79134a1a644f980a991561b7c32481b9030100ce27380c7105e20ac45481e10992101419f827306820cbc1ac846702a602dc01986d900720cb406d80cd01ae1a9c1458139058a0b8c17382e901522bb418d879702510786413850f132e1312094c12903c1139e415882d094e031a270cc1311d9129e41487bb10922824348868b00b213dc2b0857f118216dc4c7449f8d321c6a21fca3f087e12fc376443f96a620b451f882b0e3624b437643c38a6e15b417a439f9036253a088c7a70f3503d659f843a818f031c41840d582262422063c82f105a20ac07a80c708ba1cf446e882f04920cfc1bd8110818f20b406386050c0603d4344882b10520fec28b84f709c203544168689105218ac4178361124e04742d883fd049211ac416833f04e625d42d985d5052619441b183250f76208206ac3fd105e0924235833f04e60a4c41686710a2e12bc3e0870901aa1fd424f829d090103d64178249018e180c302882d10560cfc1bd80f508ba1cf4088842a81eb20bc124833f179a2e444d2865f14f202bc1c6853300162a0406385fd139611d44d3853d151a2a542bd86030c0a11ac5a9882d147e20ac4148a2b0e421a7452786e3125e0fec1fe8273087e0f2c5c88a79134a0e34540865f015e14cc06385fd139615ec5468a95147e28ac34e882b10521c8452786e3125e18ac4178249067e0dec0058475134e14f4235882d07fa09cc1b08391073e25d41cc811d022613ac1e185b30b6217542cf882713760a2c14989150ca20b3c168849b06c61d1c014832501ea129c3c886690fae1f9a21fcab70b3e1a644d98b99167e21d414989b50ef61fcc4bc8059105a0fec41783fd179a09246068c1d13ea20b43e080d5093e1d9c2a1880d112e30d424986c2822311ac19f81eb02210fee3018605007610ac4c6842e80db0ffc08d846b041a01b2078c35901e10c9e5e68b91174a1f8c5d684930fe625e442c87cd06ea1f3c2478c35101e304444b8b0512b60bd2190c01500f508fe3e187c481ab1fd433a87c104da1a3a063c83101aa146c417846b105a20ac11f88290236092422e840b072a1cf4063882b105220bc22e846b0c72046c2058249072a07ac1b687c10e7a1dc424087870e8e195a063c85104ee11fc4ce80c711e108fe06a851b0c56185a06ac831105e11ac416882b01aa163c06a882d10560c8441680d509ce20ac417824908d60c9c46e86670e7a08fa193cb91105a0354193857b147e2694415872114f22a341fd8b53167e20bc235863914561a74527838d150215f43718b4716ba24145cc865f015e14cc4e5892f0796002c3f889a70a7a26ec31587bb187a30345e68ab70c3a185c37686430c6e247c3bd879b0fe61ea43d18979174a200c3f18779112e10fa190c1e30d220c822c7c82908ba18e439e846d86421a444af443f892611b2193c82b0f7618ec4bd8513123e10ac3cd8a310b1e10fa190c863106908fe417833f06420c9c50b40d5847e20b4415860d1722269432f8a79015e0e34299800b150220ac27385cd139611d44d3853d151a2a542bd83fb1376209c315872107fa20bc124846b147e0d841e5863913fa0f0c1c880d51456047434e8a4f0dc624bc1e880f48c1b18ac50486170a2a12bc431850d06f908fe417882903d611ac124833f06f6044207ac9a5071a2a0454a882b0e4228fc515869d149e1b8c1fe882f049230345c88b53179a09cc2428489067e2adc07a89750c1a2e942d989b30fc617545cc8493000608fc4b78bad0ef225e444b87c318221f1c47688c90389173631d88c089cf139c417882d067e198c0f186cb0b990dee41782d506f5139e41784e708ba1d7c19f827303d611ac009811089cf20a431586f7105e1264365866281e30d041ff8959099207ac08d846b00f2219418a80330f7215ac0478087018e081c07884e68b0b20742c24383986a0e0a3eecba50fc62eb43f98946871b197c1c646c398220e0e61081c590b207120fbcc2d14b20e0c4ce419991fe07dc0cc437386d204020d5cb53174a06aa0bec17d06e51a1641886c10e6e21820d5cb47125e2d743f187dd09262e6440c8a5b0f9a24cc0d5837505ea1b0a180c6850602285a22dc7cd08b528763e78374943720b441382530b2d22d645a8460889730f42474387870e112a280c50103791fae4c187ea810b20bc124834d0109285e3d3840d1229256e4ad877891e723cc3bc4a13899a032a501c827015a285a4f7c49b00f927b65d287dc929f1f344a7445b88b60dd24f1c7e30ef211c44b68920916b23dc1c3446d90b21f0c2364267837e23dc133446d938611b2283c715116a141a4f0cb990fb91b0e36187ce93b7207442c83cb1839270e608880e934f2cfc31947dd8fc62eb424987dd103225e43e689f5129f0dd461a845a928f124c4bc8921903227d43e68c3508be116e24787ce86b7116c5e1835a88fb2f0423e47c58f8a30ca40dc921103523b64908c2690b3253c40d480f929e309a3f9cbb3178d1f8e5d8880e8fbb2ec45e3400b80161f723ecc7d90fb91f3663387cc8fa3319c3e847cf98ce1f3a39dc72511d91c464a383188b03160439d46d9801a1c422fdc9db1061) (ReplayFast.packedGroup 6 0xa4441482e3105d0a4655b8827001a07dc4158033079220bc39088a9137628fc1718a2b151e29e434c8b91134a0e3454089e5117a2e643798b55167e197c05785330afa08a44f38a5f00161fc4402853d079630f4606832707a907de006882b0f6a1cdc019887d04ee0a4461e89bb14f22694417833f0c4e298410083d5179a2adc4548a8d03ee1a2c236869109ed002e057800a851f0ff4135824505660a4a006c3fd006609ac413800d105e11ac1248489090a0d5c19f829307e223d448a8087051e0c7c43b88fe83ef197c057838d0a66186c5c88b3f15022a544ef82a700161fc4319853d105e092460e8c0d117a2e644f68c2d185e07dc1ec83d7138a0e3c2af4177841a18ac0bb4205857208120fbcb91181a27b4617878907b2000c406849303ed09862fe863b118107de606896f0ef6073e4bc889713ea304440e88c908b506ee49781bb14bd03c64c4831a81bb30746068bb91776134c37589ab1722278206dc33f06f501b61248c2d185e036c1ec87870f1206a4192865506c6125c06e40698b2a2a32006c82b006607dc034882f001a20a42cf882700f209ec434844d07fa0f42006c27b04fe0d8420c843308d60ffc26b870712b2003432980f100da16744134069906200cc0fb882f039e20ac2cf8069105107ae1ab8747065901a613f83ff023611ac3c285590492117419f871d072a0b5404082f701f617cc57680690dee004a0e7c82b006607dc41781eb086618ac30c882700f20d5c13f822508d61cdc3da8617036e21a412483fd067e2674530826106d60db438e874703960ca4196831b06421fd408c8673039e0e52130c3fd08d6249c47a836506c6176c2db85d90ffe09820f5c1f7105e20a4413803308ba0db413581eb067e10fc16a88be887f07ac432845d00621c720fbc83103ee22a441543d1805201ea0fbca79134a0e345408a8d0af62a540fb8ab713bd08de4d28236815328fc41589a5105228b434e80a8864313dc1e84205807e0a520fbc82b03ee00cc102859f104e20bc1ea835704d201e419680b70e6e1c7c1904205947e26941028a2b0d3a20ac0fb8a79071a2a0432f80af0a66272c0058475100200cc60e8b3f168e1f4c13886f30e6e21f413b84c3081a0f545e68b3f0fea1c8461e8c0d14f22adc2cf8699104e1b4c1ab8a5b037a20bc5c8833f1316189c1968b9914c226bc16887470fba15ac0db811308f22962102c11b105607dc01987370f6a130c3c9840d04ee20bc102862704920cfc2d2828b14c206dc0b689f087ab1cdc2ad887d0e0a260a0fbc1f71056239439b887d0d2a13dc57541f783ee20a4171882e83ef2e940198a79134a0e34540865f015e14cc4e5800b08ea20044158b3f168e1f4c1388c1d10522cfc261840d04d2046c61e882f172211ac124833f0ab22674102845d054e0e5409f87e307aa0cfc2358bcd181a00541978653029a11e445081f7128d0f5641385270c8206dc30c839f841a261a1c4c69913890b9e4d289d885c711ac31c42718de62a720ddca7907aa24cc0dd8201148627ea054ca4f108202a211bc8271372157406c42298af603da0f0c7130b0d07164d98b98835b234c18c411783de10b206dcc2d13560e2406bc1f108f1031e16284a0806720c4063882d105600cc3dd8a6d179a2cfc5a989a50cbe29e4057838d0a662a045c88a3f08ae28b434e8ab70c36279c454857b151a2a544ef882911be1a443458229137613142808b99022e1dec3f9897900161fc44d3853d09ee230431b864313021e943d08c3d174a200c06d8ab716a620b445484a7151a035c2bd8a9513be26cc5cc8bad112e2c145dc8bbb09a623ca06dc7790fc61f0c20b8c1311da161460e80da8273143c320839e815326940548a4e822f28fc4d2869d0af62a3453c8117105504a661a81c4822f035c21f4033806620b4063882b0d1a20b436087090a321bec37e86ff0f761cb4004879f0f4204a431281170c5d04a630c86371226045e27487c882031c9c0d64033818e20ac0198727105a1f044178863090225c43be87810cae01e4139833f08d60ff412488750eaa1d3c3ab82bf0bf61aa403e832906361c7404f81150741036e4508979082e1de43e18bad112e036a019c033113620bc4158117145628b4264859f104e01e40804117974a2e444d2865f14f202bc1c68033156e1f94299861b134e14f441580c7025215ec5408a8d152a277c49787e3167e20bc19f889b179a2d4c4168a3f0d3a04e45cc8bad0fe625e420b81e1022e2ee45dd84d30dd61b9c4ee85df046e20ac41680070f760b8a11bc0db093e134438a87c10cea204c352411790562e445e68ab7174a2cfc0948a3f134a1a742bd8a79071a2a045468a9513be04e45cc8bad03c2197c05785330c3624bc3f987e5134e14f43f18979082e20b408b89bb0a1e19041cf8236822f28fc4d2869d105604a42bd8a8d156e2e4453c81171056031c41680070f760b8a08bc0db0f861de4173882901ae10fa080c405105e0cfc23583610ab2092424d831500fa045c0808270898b2d4c59f838d15022a544ef8b4716ba20b451f882b14b61acc4c986bc893f269441389bb0786061211bc82d10561eec2938605046d0e7e27d85550aa50b9e51f89a5151a2adc53c882b0e42167c4da42e38e5a048433186050c0601643ae879e83c32d4c4168a79112e)) (q (ReplayFast.packedGroup 6 0x12c026882f05c620a412483c904d20cfc4138ac10b3e0894098805f0305023e31e8a56809720c4003882f05c620a4124808f08d60034287833f06f6012c04382eb012e01d4310895104e21282025c82d04d2143c1718829049211ac21185f10c422544098827101c2217c02980dd023219ec1ca847b08e60ecc2048199009503864168269049211ac2118399122e0c6c06e811300a6093a06ec82d04a20c6a011c023033608aa047c82f08d620b4006882700aa092419f8357011e021c175809500ea0874070408f801a001c417882d104e09a4211899f056211ac18d83b9073101b62fe863d0c29007e4d2865f08c222d45698a2c800f20c43fa808f0a1e2adc416800704d21cdc205811b0de62d544d2865f14f2002c057882f1722117419f8205003e2a34444861b08ea20dc29e8b3f071e29844f38c3d14be037441686f317222d5455b89a50cbe29e4057800d011e001c287801f1112186c59f89e714be09a4417833f0492214c15a82b7071e30f4411840b14c2002c23a88370a7a0814235811b072a117441887f50e6e157460e8c0d041a082c1038af702da01b406b8137145a2e9418d89b913d60f4c1ce81ed11fe21140b184a481bb27c40db827115d626bc51683fb08c22e6454085311179007e0de8830800f2e4453c89a514561184540865f015e14cc0fa89cb151a2a542bd8ab713be24bc4148831011e143c3a5800b08ea20dc29e87370b4a2b04311823f03ea20c4414808f15821fd451589a50b3e290434e8b9114f21184540865f015e14cc4e58a8d152a15ec55b89df125e20bc19f800b08ea20dc29e882d0aba2e9400389a50cbe29e40578a2b08c214cc0058a8103ea272c23a8837172214f45468a950af62adc4ef892f001a20bc19f8ba50fc620b420f88291062023c28786230b4a181432387370b3e290434e874b04d2157460e8c0d0d821c340fb8aab051e22f437e86ff17321e0c5d687f308e2007c2bd8a8d14f227cc34c8229060e174200fc9c50ef225b44fa81291842304423e82351005001e5e6828f117a2e6406e8bad000e1fcc4bc801f138a27cc34c86df09b626e433685470a821b5a11fcc3d09162e9414b88310c0a191c28786c10e1a048455582d30aee08fc2604297979a22f406e423f89ee14fc34b42358f5a2afa114c8310fea1b7c52789b90bca136c568823483db15ec4ef88bd17322eb43f987e308e229e449089e3152606964e284d30349073e53c8a2b073a07b206ecc0d0fc6124c60e80dd173222845d681ce83eb023c4188621105107b62bd89de839707b445141bd8bfa18f430a401f981a30744fa87e30ef2124c11f8b050036007c6088a59070506960d2869882df18ac4b5415d94f226ec0ae408f811e20c20afca790afa08a20aec1bf15022a540fa89de811f023c41741378816046c416835704d2087402a8137031e07bc09284a5115a10b40ae88a311ae082c44987750cee2b44156842711fd04de18d81371249037e0db8662811f1fd4416882706ae09a406f8737187a00340b78c1d181a0924235833f011e046c45b840b08ba28e44118853072a298409f82b7156e057c0db89af01360bbc5c88ad9145a2e940de415f823611ac1ca882706ae087402a88a306ca27c418d820b02be0f4c19e842715c9023e19f87f5105a209c1ab82690e6e20a404781b704e226bc04d408f867e20b44138357001a087402a81cb00e2023c06b8087016e0384089809505ed072e006882d104e015406f873706ae0a5c134833f039628ac61e816f183a30340d28a59174a2adc5c881bc85ef126c17b4297905a09a415c88f9133909c60db85a4839720b456e840f14c104de4168497063604dc14b41bd905a269432f8a79015e2224005861b08ea20dc5aa857b151a26ec0df8a81152a277c50c8271167e2d1c45e81bd0fc6209c5cc8bad0fe611c440c87cd06ea1f3c2478c3513ea2a4c4b683c30ef211641c440df801a041c416841f07fa09ac413821d00aa0d5c093853b057220bc124846b067e01e40e5831b0232037c57241cb905e072c168807c847f307460689f5103a2c146088c21119204a43e88c2d185e0dd43c487cf000608fc2d140df904e0d5c10e805507e60f8c06f85bf105d05be413882d0fee17f439b816f0a32146c4d78357064d05be006882706421cdc205882d0de617f445b811b0fee2d544d2865f14f202bc4de89af105e2e4422e835707a2053c43d89a3156e169461e862d02de290451683cd007e1a7454085330fca15f411489e5100a2864138892f117a2e6436083fa87a30034190882d105e092420583d087f720bc60e8c0d179a0cfc17789ec87a32a7c237882f0bfa1cdc3fb89af15d620543328269067e18b4429807d0c0d0e7e1ab8814871f20bc2ac829086cb19e44b280e086431fdc413882d105217f419085fd15d50c861ab83210e6e26bc193c815105d0c862fe851b0b4900360068830822f0f6408b400d801a143c41586410066167c414840b023609a4417833f13ee29842b588c10c3206dc1cf4291905e092419f845d06f61c720fbc62b0a3216bc4c1400d83ee003441482e3105d03c6301860500b100360198827001a0a441ab8269105607dc31583fb090e258450485a50c3a247c1128a2111b210ac1ae882f04d2209c124833f04f601e44ce8a61039617c4078429183ee) (q (ReplayFast.packedGroup 6 0x3be08d828908f203ba0d4c70b0b0d05c60d48170839b073434242898492102c1448822839b18a441885f70e6e1fd441789af03fa07341cf844f104d073641885f70e6e1fd4094882f067e0cec4d689af049211a42a6892b00fa20b416e899d11e207341ca42f1892e1c62177c16502d21ecc33a805914250b8e2658058859f228416742e18daa163212bc33f04ad0b3e2498979059d0b2616f89c3183a276c1e582c884af09a44ba41f984ae07e2088c7b50e4a044216fca6b103a099c1ba87cf04f2259c14742d38dd20e12136c5d704da297c12888a112f2105c40c826706ea1f3c13c8a6b112e2eb45228b3f0dd10b3e4fa8859059107165a981c48593099c13c8a1c858b2e4452242b78ad60b144bb42ad8e96169453f8a1084bf2e9412f429f9056290445b82ca83430bf418681a0837b06f441842978cbe22d41c64291986e1f42147cc37089509f661b85a284f330d4225427598263082136cb490fa5099e61e87cc84cb2a743f1425f90121f8a128c53d0fc5093e54e880c849b296c5cd423f841a185a10fc243049d082e147821e8277082c09d42338bf21602006c00d046d00a620c8028825304a4418422987aa20c200ac65901b100460088014823f047c415420b82de2272103c16f14821af444e882b0afa23dc1ce41ff90621f7c3f6855083ef1e9c29541e7936e079a0f6c7a103d907d604c86808013209c320850f10621cb446f80091302134438a868b0d221e841f484f705be15320b6cba506b5056e41484bd02b505ae0b6816b13e107b63d78998839f00144c887f50126097a0d5c21d12a2209a0d0c4a90dfa1bea0cfc8310d8e1ccc2b8419b88ce01e4484419984ea156206ac23d01a90646026850882df099c1c64167816e194c182415f8c160c6a0aec9a5104e26e42ae86de828f290441588270aba003209dc7fb116e073a06ec83101ba1c3a09bc8310e5a1c3a080c1011061013e00e804e80e3049403840ef9586059c4f840e784fe171c20f85c115a21daa06ec8e10a9d0356168827c81972e4403d40958e6e095a043c7250b9101ee3bd87e880eb29dc3f94071822a051a032c87105e204ec17640298852107c2f140278afe17fa003c0071061008e34880ca801b26944dc82e70cb1001e0138023000e0034417824905c620a42b280db067e1c54287862102622544138874b0b4a282427684f70cba0164000866f11b201ec13a899d05260a2c50682b300520b243554027983a008c2ae8b3f000e003460689a50cbe29e400580af105e2e442358249067e009c61e87370f6601c454688890af61fc45d287150cea1fd4277825705b204cc04380650fea1ecc39b882f08d615943c982770d16141c11983df135e267403e86a9063623c44c44065905228b408d88b7081601d406e8461072a26e44f58003121a2a041eb87870dbe0e740af8657098e1b8c3198a41044a2d1c153853d0d0e1f8c45086d300ca11c45cc8bad152627d440e8ab709222f344aa86c1127e223c00c8a0c810f1fd43d98737105e0cfc124845d105215943c982770d16141c119819080e3001c3d9882f067e092401180ef0e2a19d426682db0d22067c357882513ad009e417833f0492036c011800707fa09cc4348293071e20a4038873d0e3a0ca4013850f012a1c543a5850709da0fc43fa86750f660cc4136829f0d1607e2038c27307fa20bc19f824908d6245451786cb010e1c5417583030499008e011807105c620ba038c0710046209c003800d00eb1fd450a873d0816046c417829108d609241ca82d9088601d41ec83d702660874313882f067e092423588f10bde01f436580de80eb1fdc53d8129119901c6011845d105d013e00c81fe80470034003882900ea18ac413882f08d6092406d833f043a008c1b388a510be0f7c4848395009e25d4145811d0b6600a40cc40239052003403a800700e22824413821d105e18ac011882f067e036c12485fd0ff205bc48f88d9135e0e4406a8300804704c4011882f08d60e6419f80db0492209c1c8839b02260f1c48484d5133a037c2f7402391b2103448f874512a610bc02c84cf097620a42d585ad084a04740114071905e0cfc124846b104e0ff41b0813704e628bc48a8113043a0b4424d874704f2013c03840759052039c03a873d000e282442788270c06199423488d90dba2f3461e8c1d167e269432f8a79001602bc51584610a661fc455b861b0c6630343fa8a7b0cc6169c546882f172225840ae833f133a14f41ab82ef0355039e3fa80750e7a04a4003867506da209c1b5874704e60ff4006882f01b611ac124833f11061c745538329009e02541f383f10886095c10e8ae509321f5c0f58133059e169c02c84b2812b1fd409485190d821c2432687050d120d4c2a482e104ca1bec37f844680eb20a400380750e6e282423488d9109e180c1958663105e0cfc26a4075801a001c13983fd104e20bc2358249067e0e44517891509aa044c04382d109360bac3a3804f012a0c0c03a80e706be09320ccc88707760ec455c4191935e0c0206dc82f0492036a09bc361124d04a630286c90e1d046619f849b066901c6038830f00f9008e235813104e2068406b85f10046246a08bc6030c2d03be39b831714f6141a070c5551171037608d818f022d017e0c8820701dd012e0a586cc800f001c006882d0846) (ReplayFast.packedGroup 6 0x240e680070e4a000c013862b0bfa2b141e7400380121fdc5e68015039a001c39289a50cbe29e4057800b105228b42308533105e2e4455b88a90bfa186c21c882b148226bc34e83a7153e04a43f087df043a295c047863f1376000c2fe8725130223343ad8202800720b441b86f300aa0d5c1cf83bd090e3074001873b061615bc09d829f174a09b201fc5930c89000e3fe8bbb05c2000a00ac831104e002427f81cd000e18f42878647153e152c3ef873b0fb500260048015039a047c0034015906220a40548015043a002441781cd000e1c9436087f501be00fc41680550a92156c382822908de260c07f810906ae03bc09288d70f2503be416849704d20b1c154867708521dd43a4879c807f002434680ee802b07340048007023e02a441488b7145a073453c8a8d134a26e4413855d02de21e42bd8009022200543718b3f0cbe02bc44480f7000e2e44153803f0e4a156c382822913062904077818b105a2d5452589c50de6032a01fc00910620734003803f104e1444156411f8e4a156c38287ea807f07342bd89a50cbe29e40578889151a26e4413855d02de21e407b800b08ea002408880150dc620040548829145a22dc01f8229167e2e4452086d1054e062c37482d304be01d420b403f815220a445b8a2d039a29e454689a51372209c2ae816f10f215ec0048111002a1b8c00387250ab608a43828b3f172229044c1818b01de2714169882d16aa1dec379803f156e05b2065cba50195034616280748197093403a8bad06e1012e1a28c1c801302a40e6857b134a197c53c80af11122a34003872500162f3400487a71062012c5d280cb0de609a402a835708ae2d543cd89010f6a2b740fa8b91148221e407b8475106e2cfc4f38a5f04ca2adc4ef88bb148a01d45d68979082e03440e680071722032c379857b134a197c53c80af11122a3441881f510f203dc004804b04d2115c5aa8b3f13ce297c054821d0e4a1e9c3cd805506ae240415482b9156e277c45d8a4500ea2e940058475106e09945e68979082e2eb446b803f024a2202068ca2b0d3a03440e6804b0152032c02a8357000e0024418826908ae1e9c392890115ba0aa415c856b0f36179c60e8ad704a6059c0f3896101bd034616f807b034a225a065c1cd1062001c00484571059012e025882d174a1bcc4d2865f039a29e40578889001615ec54689b9104e15740b7887901ee11d441b8b55000e00243d38bcd0e4a175c59f89e70f361ed45c88a41028e297c12886e31176291403a8979082e03442bd80cb138a2adc4f940d1807e206c515826706ea1f3c55b827913e613844e281850ef213cc4e382f50f85012e41881cd000e115c004c1cd015220a4417833f000e1c94004821d142a20c4096882d04d21fd402581b70ca615344d786db047a214c03e8497024a235c3ae879a80970024096882d06ae02a402a8269039a20a44188a15043a20bc19f80070e4a012c096882d0de607342bd89a50cbe29e40578889151a28b4230887901ee2cfc5aa89e7015220a45c88a5f001611d43198ba504ca20bc004821d116e0cfc5e68ab713be22ec5228075175a25e420b803f112e032c1248a070132271426c80d10d31012e1cf833102320afc0a5812b10b6043c23781cb0212012c0a185e903de1294038811f02c2074c0a2816315c2247417484150679050e13482f10bdd04b605481cd105220c40048a15105e01e410e833f000e1c943d987f5025203bc13b86910d16016432d84f706ba169c206854d0db60c543548749025a08f416c867d028601f40e1883304560e8c1d58842828715ac0988109063607a41d4807081df2254418404b84d220bc20589f6801307342bd89a50cbe29e40578889151a28b4230887901ee002c23a8b3f0c6620a45e6815d0dc61b445c882a7001220b45aa86f31176097c522807512f2105c01f807b138a2adc4f9403f84d220bc19f82490816281c53080ee801302a40e68829106229e454689a5145a118443c857b02ba1b8c59f865f015e222407b8b91054e1b44413850f0aba26e400584750c6622dc5e680070012290434386e905a6097c03a8979082e00fc03d8ab7035d00fe0548831105e0cfc16f824908d6066406d840b0236307401f81430096217c10f89ef063503c61e988fe807f07340038457007e064c228881f01e211fa088c1cd000e26944f5811105cd07d60e68007134a118414b8111945a044452041bb84aa231a0d7cb3f14de271422b8a2c815320ac11481cd000e20ac41887250b921fd405481b70eba1e2a054c1cd0af6269432f8a79015e2224546838d10f203dc415800717221c943da88310f6e06ec4dd80a90dc624bc01986f3167e1b4400584750c662e9413281af105e24642e4840d067e29845e6882913ee28b451f8ab713e61ba45228075175a25e420b80ef112e01ec0fa83c3097e10ea0ddc1cd1056001c3da88310f6e20a43928033105e24642e4840d13ee0cfc53086410a1e1864106811b13e106be0e68033105e001c41587b51062246439285c9081a0cfc5308bcd0f6e20a44fb8a3f134a28b434e857b0cbe29e40578889151a0e3443c80f7001611d459f86330de6209c11b850f0c821b8c36881af00122e4417a8b55037622ec1278a4500ea25e420b80ef112e2e945d640ef839a15ac19f82df183a03bc13d81990ca5)))) (q (q (ReplayFast.packedGroup 6 0x1c140518571105e06dc237833f0212018420f8103083e053c360840500c61a2427b82bd14c21984419831b10a6049415082bb031a022c2c441038206107c1398357024e252402a821d05722262081c2bd14c20c6c4198105024a040c271882682070624112861880c3001c41887270fea1b042b8846f105e012449e81b712fe042419f80a30e0a1464019814f080a09cc41680630d1213dc08180010cc20184145803902e2001c417833f080a09cc418882d0d8224f403184f70cc20a2c01c87270fea028c38286890cea1c2424d87b3099207e20b8c6a902e220bc19f828b008a0184354831b020a0da40bc41718636209c092821d09f212da045c943104d00ce0248033000e20bc04580d5099224f40db88310fea1b04393855108de0cfc2028273057a29842b588710102219418a80310359022e003882f009224f40db88310fea1b04393855108de04243f0833f0c0a180c28c882b035200cc202827302e205ec33982bd14c219ac3a888c70ad6022a0b8c007105e012449e81b710621fd436087270aa211bc084833f006609cc0b8820d0cd505c64188007127a13dc024882b0c0a1fd436087270aa21f84237882f067e07fc30181b70a3200cc2028273038620c402480330faa09cc41781af02d2059428c882b02e206b41ab86f10352001c39387f50c3218dc43788c70cee0a9402b89951251070e30c8637038604240e482bd14c219ac3a6852883871bec0f684a8835f20ac0248033083209cc0038831127a1c9c3fa86c1105e06dc0148551067e11bc08481af093a070c0e98007106224f427b882b0c0a1b043fa87270aa21f840ff86030a3206a430c8637039a076437e81ed1079076641880070d821fd439385510fc207fc41586fb03da12a20e9c20d0cd5073637881c9045d070e02480330832001c417893d036e20c436087f50e4e154423781090fc20cfc1a086050c06146441581a9083a1014139817b0ce6298433582b70ea2231c045c20d10e21a8c24a808b0a5906be02480330832001c417893d036e20c436087f50e4e15442378109067e0d0428c841d105610141398a610cd60adc10688710116088c0ee86f1035e19cc3a880ea835f181430184f7097221aa0d6c827009200cc4158273000e20c43b686c1105e104419f846f021219ac10684e2834b107c57e419d8fbe20c20ccc6c11061064e360841083232b74251418b80c620c20c1c049006505fe0c8831a82331e9c4ab410190621fe41d340ab90620b3420840a390621b3c302870e80db01b4415863b0bfa2302036c5fd0ff2028403680030e6e26bc22940a18a3a0122036c0a10bfa040404480a100da209c2fe87f90156028c23786c10a9d0406003893c814701542fe821d014618ec30a40a3847e028a055c0a10d821fe42fe80a10a461494217870e814301b4050851b104e0d5c40a86cb13790286036882706ae028400180ad102a1b2c4de40a180da209c1ab827f083e01542fe87f9015617f442580070202258453885a515e602844148945031e10140bb40ab84fe0d5c05680ab11aa258408c89af01ba042c39e892680db143c0364159881a1e9c584815882eb2cfc37984771009009e0df882b147e1c840134163841a1872004ca6b103a099c004837482bb20bc120872882b320a41468497022a15e40ac81d8800f012400340678092001c42688290c56058a024c82f0316146c3428003067e20c43fa806702ba209c0ba83fd06c209240c98489090a144c28a85f7095e12d44d7878b095a01f419984030c02137408e83ad074a0f140bf882b0092086c0ce818283270574413819282bb143c0c540678332000c41887f50316146c139815d105a144c28a85f7095e0694256899b135e12d44b0886306be20ac03381ad02ba1ecc41641ad82ea092419f807d00060ff4139815d105a19d4352891511060fbc1f284310cfd06960c588310bee1a14001851b09320b5c331417590621fd40ba41998316143c41341938d0a0cfc41885f7000609cc19782d70cc5062e41885f70c52185a0b8c00304d61c243448885099e275415d80f882cf209c28788da82c720a424e88c70baa19cc0d6415d90620574227882682c306d40b8415d905e20c42fb86290fea1cdc34289af03fa0e7a020c82904120104433414b88a620bc16b88310bee198a0a3c80b059d05162dd85b70ee5050e52586f3148904ee2038ad480131f3c13c8009051d04b65d280991475009e547802681a328ac4918829114203445dc8bbb09a622ec37588b9070d04460018131076a239a07fc829097a16a2077c071063502a63d980a880b3016442440a99092282402c408f84921c7422a400b84ea2074148800b06e9005640e801480130024458401584ea0a4422f800b8f9e09f461887c50013175c6064003839a001c001872508d1000e00481cd000e25fc00488310fee000c25f81cd000e1c944d2865f14f202bc5e6882f002a02a455b88a9137a2a7c2fe808f079e04a45208b9105ae1f843ef81f51376002c29987e511820874416861b0c6a18fc379835700aa0e7c41b866503fa20a4516873b077a1a741858c1d004e200c2b7829f174a09b2054c831001222a4415408f8a1e01b4004403f94ea0aa2001c00300120734003897e804f077c4034003800620c2005c7b30ffa1c943cd87930d22016401f82328007) (ReplayFast.packedGroup 6 0x291445d89df10f20b0c01089c7183a150c0a34021924625f40df81311372087415885ee803b20bc168815c8013000c004844108a5002604580871056000c41780a10112030c1a68103179a20a41468277156e20b43798b5502ea2cfc53c8123148206b45158b91039a2a34444857b0c36279c52f801d016602b44dc81bf151e21e44ef88bb04be291403a8979082e0024235882e801300d401080091276114c12485dd120e30741888125012e0d12010cb9100f6271434c84f3097e04b200ec82f08d6047c061882d0142022c417800310520a3413b8121003a021c41580a10116000c41780c3020606b40e6811f024220b43798b91167e2d5455b81231112186c4f38a5f151a29e4520857b174a03440ba8251179a25e420b8829051a09dc3d3890114560834107823f0c320894010808b1052047c043882b0142000c41780c3035a0484416828d0f4e2404029803f023e000c11f808b105220bc044834d041a186402181c903520a34194817104b6093c17c81ad0c4615d424586e504920baa021c1ad15b500fe49d80ec804300fc010882d06ae01542a0854705020902010c9b9037e21e44ef88bb148a2eb4010835506a2012c00180650486010c09d837e8097012c15c82e48097000c050856b0b96044c2ee4021979a028400186ef03da04dc04c805d112e0084025800880bb000c2b58124807f20b40508827007e0d5c4a086ee803b01dc00e805c80ef20b40508089016201dc1cb4137905a0ae42f04121811609c4414411f8076198a01ac1b10069040e414828d00321bd401d84ab026d0176044846b03a20e4c02e403f905a09a4413835700aa00fa062c5210031030e045826d1051021e04588290f4e021a060c1d90326253400c40ab91fe11940fd408b829620bc001820901120502032c003069a090c39788eb051620b2026c82f048604f438c403d87ba0fb453040358b06194a00dc8470bb900664b9803d105a0064003819903222bac2ad81a5095606dc4c189a1130a20bc13a8343105209a4045834f04aa030c4674019905e25cc01e882d03320644575855b034a04840db8983006a156c0d2898315d606dc0c88973007a20b400c833f00ca006c00c803d105a125c0cc855b034a260c0d0897303fe092c1348103023e27fc11a882b0f6220f4026853b06ae188c413406584d220a40198003141e08240ac8794806b030401980350686000a01ac46f033200cc001887d141e02ac4158065006a126a060c1990ab606944c181a112e607fc090824b105218ac3d389ff046a1ec441e80bf04b21afa05fc79911a61d84388408b84d6001c49c834d0416030201ec1790116052c01e8aeb036e0664108814b15d6022c01e81b70472052c575808b007a15ac0f78829038606dc0cc80c504f220bc14480bf03a908e6413821d04710846415824d042221cc237812082f31a34045870903321bec3ea82450cea12ac0bc424d8116052c575803d036e066412682250c320834439846f024109360a58aeb011600f40db8239904e02b4417845312760c4c461831a83df1a3401981e2807b029c01e408b8006001c0458891105103161268565105e1a3438481990df61f5404480c5047e030c13e817104f219bc38081ef04720c7451b40c5854e031401b82aa818b20bc044868d0e12066437d87d5018a0c8c229424d9122001a01ec2ad007a20b41268869105d0ab64168003000e060c448843484ab15a447141698b161dfc39288e882cb05940b482551056147c139882f067e167c41484050e2a0bba155c14b105e022450585dc82ff20b4135817e83430c2418581a08347068c0d3848310610aa60a5866a807f00fc4164299893a001a054c007015220c2088c1111055098613088308233046441841cd85320e9a0d2c1a50e0907160e6850c8287050c0e242a78a1e09c2150c7e5106d009e5158026824729040508a790245052e0a58048853f012453c89a50cbe02ba036c06d106105ee0bd883085331fe44184291888a20c20e7c1cf1061025604a8830822f045c418428f8a0e20c2146ca1110610a2e4c0883085131fd4418403b807620c213eca09106108b6116883084f722a441842798cba20c213ac545106109b622b883084cf218c41840eb81d620c212ac8cd1061094e2cc8830849f1edc418424d911620c2125c78f1061090614c883083c7078c4184237926e20c2119c2d91061018e031883082930524418422b89f220c2114c6311061088e3b4883084371204418420392d220c20fec961106107e63a5883083eb1cd441841ef849620c20f6c94b106107a63a5883083cf13b441841dd89ca20c20ecc7431061074e3638830839b1cfc41841c98f9620c20e1c605106106be3938830835b1cb441841a98fc220c20d2c7411061064e3a2883080ff180c4184041814e09cc1fe84df068e052c414820910da010403f81b313f106360d8810c82c720ac171868b0c0a193a076c82d104e09dc1ab818c80df000c076831b00de230c11281628323052c024418d8322038a0bdc7f50f7e192a0bcc90705561b820b8c4f7106104960d88ae28233180c293403390622a444178033041202240a041058236187a081c7250231028e0d28ad0811700cc418893d0d82018c27b8661089101860c98830806701240038273080a20c439387f50d8200cc0a78519127a)) (q (ReplayFast.packedGroup 6 0xb2009c007035e12ac0cf81710a990036003882f000a20ac0d784ab0006004c017826b083e00ec01a833f001a2d54221809504660a1c01584c715660a8c19b82bf135e1d24111400d800a20bc001802f04d620ac19f841f001a053c06d81731399003655b802f105e012401d86f314f20a7c3ec803f1112007c2bd80f708ea15740028a41151a000c1358035001a1b8c4008a19002e015c5e68979082e2e944dc8013183a26944148a2b00b62ee45dd86e705fe136c0218a6b002a2cfc0c2405b9052001c3d38049054e000c01f80050c5628ac017882f00762e945c8801f0af615745208a79151a09ac01a800d0dc62adc4f98143175a1bcc14f87d9111203dc23a88011432005c02b8bcd12f2105c4dc833f0a1e004c60e81af134a225c53583fd049211ac00a8257013e1f0c08e87650ef2035c15f80f501c217aa02bc049053e00fc444801f0af603dc2ae8005148229e4546882f000600bc135803b006a00343718b91125e01d40a18ab713e5010e5c88049007e15ec00f89df14f226940028a410d3a1a640a18a8d0aba03d43bd8b3f02d900be416850f000e004c0d782330f0200bc41481e9015100be0018405105e0cfc1398005105611ac08d8693107e036c1d74013800a20ac0018013105a09cc231802b800a20ac001814f105218ac054850f022d004e002882b007e04c4001841b105e0124135850f007603a406a802b00da07a405482a70356004c017815702aa0f8c553849b069602044e4806b071617d41d483bf042e010c285817d107500be2268002802700ec003882f0006001441580d5007e01b40d580770f4e0a9c315833f04d600d428781310836004c24c805b154e1fbc2208437031200bc4d481cf00ae056c08e8197011901de001826b105e0014415803f029e16d4264811100261fba036c005000609ac41589b1105100ae287820d0056089430c402b841a001c4178003000a20ac06a833f007609ac01a850f007e04c420d806d105e000c002882b01aa09ac01d80350262106c015850f041a045c001803f000a20ac074882f067e00ec13581310366020416a89c900d60e2c1df8473076a136410b84a107f21ac40f881c710520bb4054824302fd00ae55387ef0056062400784c911de03f405c8401042602ea036c0130932016c55387ef088210dc0c4802f099206c44d481cf00ae20a408e81610f4e065c07f8324806b00140018731002300440f540058c8200140db88c0800b000c2cf8829105e0cfc002882d080a1904287806d0c3208343c28a61055215ac57a40058c82143c25580070f8205a400282530caa154c27e81af0cea099c01a84ab000e1f040b4800504a6195409c81af0532086c33a876b09a205ec320850f0972059430c85b915121ad4278403583ce0c643a88738800b001435686410a1e00142ab855309fa059c2cf8829000613243e084d10e2a19d4417806d00ee059c3e0882f00061ae411380f9007200d42e9831880ef1a9403b850f023101de18c80350063054c0184035800201e418a40058956001c3e08169027219d40d7884d064a1ddc2c88005030600d434d826301d605941474035800a19d425587c1000e06bc09c884d0eee164403b89e8800b12ac00387c102d204e419280050006167c21a856b105e190428786191052053c106803515ea0c6a03bc1631061016602c883080df2154418406d80de000a01fc50f0379007e03689bb009229e44d2865f007e28b400f89bb12062a3200fc01f10f100fe03b804914f226942308879013220ac52088b7007d007e00f897c80ef01b44dd804914f22694515846110f2240c546406d809229e40038003134a01dc413807b105e025c4e889cf01e614dc2b68567109a01b404b856d000e274403b8827139e159c426807b000609cc0248a79035e12ac04c8879111a06fc0518a2d118e08b4050406d905228ac4e0872110f2077c5468a8f0b2a28fc043882d024e01b418d40a1904e285400184c90152286a04cca8d06de29c204bc07b009229e44d2839d02de28b443c8a8d0c56080a045c00302a605440cd882e810f001c0d784ab0ae501ee03b8827009229e44d28a41040e0a5c43c8a8d10560874001836f0ada001c4e889cf0ace213413980a3035e12ac06e83cf00f6001c0d783cf06de164c304837d0c2901ee3b7841b026201ec0018273019203340fe407b91f620a42b18ac880ef012453c89a50aba081c1ce859f1459017602e82ea80df09dc135890a80cb03c40fd405d81f60e82013c0271051012e1be82c0808709c4063403f8d3a077a00bcba5002d00ee2908018806b20a408a8a96802f005c132402197222e941284009814220bc0018343001211ac010882d049200d40898125007609dc0f1403b807625cc46c403b827e0e5201ac82f0006008441685dd01ca25cc46c40218042052c00184530d8a20bc01a80df127500d601f8021000620bc1a6846b011200ec00c80350df21c04072403b804203140108003105e010c01f845308d6000c0a5801906460c4c37c803b0e02137c03740438042000c18e8452807f0304010c00308a620bc5d28441001211ac0018bcd181a022c515892310522e4459f814b014e1bcc53c80af12e6198c4de81b700fe070c546888912760534427857b16aa2adc0ba861b1016279c2498a5f114225e41648897175a) (q (ReplayFast.packedGroup 6 0x5c41be8025000620bc0028827002e01e4005832906ee12141ac8013067e09cc0988029080a013415b885d004e09ba014c007105218ac01085bd11a500960c180d5042a132400f88288047001c0d784ab000609cc0028827105e003c0f087c102d219d4005854d118206a4112863700460d7c1ab8183026217042de85c5010e1a943c087490ea614bc34186b7076e0d8c38c804f01dd008e001827300260014413882f067e001c0d784ab095a01e4005809b066a185c2d280b7041a20a41bb840509921d1c10f80d5047a060c03e843502bd005e1b78a70801f003c1b7863b1181003e4178003001620b406a8005104e0d5c20c86bb0792004c19f8273000e06bc25580790ad6005c00288270006002c35d83c9009215ac1ac882f067e004c139882d06ae026c06a8419000e003c264812f036220a40f280270c560ea423982a5055e008c15a8339073e12145028061082617bc2378024802f085414188af036e009a009c82f0016000c0028827000e06bc255844105aa0b442b8846f00521f0441780170306004c4148007045a007a014c82d07921aec20c8357002620a431580dd020206dc2b58027050600a428c80188053000c139882d000a209c00586bb079201242b5835906ae1064007812f00de0ea41df8473054a0abc011832d090a23fc10c80250bdd009e0028827077e2bea012c10b085a03f40eb4023800a209c06980cf096d007e00381af095604a402c40138016000c00984c90935005e417800b000a209c00b8a15003e04ac24d401f800620bc16882d5000a209c50a837710b9005e001882f05aa0b44553800b0f8219d400381af095611042b88005104e20a4462862b001a1ddc2dc890f008a1e340fb89a8801b20a425580070f8205a433a81a9033a1d243a9829d14021e62005c00b105e19d4003801f095600144138079035e231c3c0823704ce008c0f38329001a183c2db801711a500360058675000e12ac41782670046074c0f384cf06fa000c139833f03c206bc463861900422a244148703080a0032011c00b0cea001c00f84ab035e231c2b887490445007e2558007035e002c33a88c704ce227c41a87490d22274a005c00b105e0014413882d06ae001c0d78023105a002c00f81b70092036c417846b0492000c1fe833f04e600144138007035e12ac3aa87650eba231c33981710652027c38e803301160814084846707ee043401e831a8047018415f898a803f20bc002882706ae001c49e898b0882198a005c82f000a209c4168357000609cc00381af0956002c009801f036e03744d7854d03fa02d4329823d0e3a1d540dd401f905a0124001800b00260014413840509121214417833f04e601e4124846b0236005c0e580650525005e0478002802b07145644013800a209c01880028017001c0d784ab105218ac1168013004a185c01488290c56001c1168b9116aa007c00289bb0046012453c8ab7004e050c5158203151a1c8451f81af095604a446280670af626940dc81b5030203d414f838d0a66186c4978a4b105a1bcc06582a11432005c03a84170026009430b86430c6e1dec60e800b000e12ac3aa819e801705c425d822f10de2cfc5e6801502da002a014c8c70ce605c40a288d280171384005402586fa184c0e24013800e08b40d784ab004214541be80130ce61d544634023800a209c4168357000609cc00381af0956028c0738127083e015409b853b118e1e040118025000612242428005104e015420f882f0092230410e81b700e2226402f80aa804b20a401085150eaa004a011c82f000a209c1ab800304e6012438b8021105210140198a1507020cb44c5849b10fe027408789f0804318ac30c401f800e007c3be877f03020014413882d06ae000c13989bb009229e40d784ab134a2adc010804914f200144dd89a5000e007c3be877f03022adc39088290af622dc4f980d904f62a32010c021147e039c093841f026e08044f98023000a209c02a8003083e26ec0248a79134a18ac30c851b04c2087454684f50dbe22645154023945a026436f4021956e00144dd804914f2001c0d789a50d7a00841e78698803f20b40018273000a26ec413804914f2001c0d784ab134a231c33b866d0ce6028c51f8ab7003e008425f85df06c615ec24b89f310ae03640348420803f19b433b882d000609cc0028827000e06bc00f4021956e00144dd804914f2001c4d286bd05961a6451681f506de18ec025401f8f7a0604159802910ad005e2588020802b00144dd804914f226944df400d8f66008a002c0051056000c083800d105e11ac12483fd04e60cfc06d850f002a053c0ab83ef154e20a424d8931108618ac4ba8ac100fa17ac33b85570a7214d40ee83730b4100560068007035e12ac00181290a1e20bc19f827308d609241fe800507d60054001800d07e2001c417833f04e60124235824907fa00144158017054e1e9c0d5887510d2220c530816b013e04741d080d7014a125a00bc003001a0fac1f880db105e0cfc13980051056041c235824907fa20a421a811b002e20a4001800d07d620bc19f827308d609241fe80051056014c01280390d3e063c14a831f12b9005e1d7849b000208ec03e831b106618440bb8148802b20b416d801310d21d743b18765008a068c46581710b4e07e404f883908fe01f4354811b0c22) (ReplayFast.packedGroup 5 0xa0004413800710561904287800f008d0006004882f00f2000c1428011062a0004004882f068600dc4944003905e00241ae8003029620bc0068829035e004c0054007800e0022009c4ab0251002e408882d000b00040048041000a002c2cf882a80170024083800a802300740004005800a0022007c07f118100160028001104e003c056835704fe08641108013002220bc1a181c105aa0cb437784850e3a06340428882802700140008827015a0d5c13f83f5065a20ba008c001104e0d5c056805101c602f43d5400f800a000441380ad00e6280c1ab800f1052002413f83490022038c48880510126024438e84ab105e0d0c044846b03820b4437780830882194c1ae8113002a22cc0f681250636076c0f9848d048e28cc2f683db00b900460008009017a21a4417400f829620bc006c1050001001e00083fd105e24d4003400b80360002003c9630001001628c80188007044c1b689268003000c0028827001620ac00381af09560004094882f067e09cc1f0800d105218ac3d38079001e1ecc02c801106ba1cac2bf8231013e011411e878c801f000c0028827001620ac000821d07ea20bc19f8273105a0a6c1ab831f11a2166a006c00b105600144138a15000600041fa83f107d61224242882f067e01e410e885b0c221a8418a849b047a09bc1798135063610f417d8187032a04cc1e08505105a0a42000c00100060014413800b105620bc19f8273105210140198a15065e126c0068379102d0036414800304e600cc006882d0f6600144138007035e12ac417833f065e11042b8821b0e92088c3314001800600144138273105e0cfc007832f0882198c3158001105a004603f81c3000e1ecc02c400f8a320062000c003000a209c005882b105e0cfc1398007035e12ac1ab841f00aa08740068033115e0184237800f00020b4411e817100fa062c46981370b9e29ca007c199001620ac0028827043a000c41780790e620d5c2cb8747154e1c8c115829a801b002c0018005104e1cc441782730021002e0078007035e12ac001812903c2002c0cc80330a3201840d280630d1207fc41481a90452068431587590a0602fa005c82f000a209c03c800b000612ac00380170002074c0cf800d000609cc0098005104e20bc19f800f0002069c3e0800b042a132400f8828801b060c098800d142a0ddc42e400d8306003c25580070f8205a433a8013105e0cfc0018273035e20a4462862b001a1ddc2e085c30042026c1af86a5114e097200bc00304e6004c0028827105e0cfc197800f0f82002c01181b700fe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000880009010000800040020000000000400200840200004a0000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000880009010000800040020000000000400200840200004a0000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000880009010000800040020000000000400200840200004a0000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 55, 58, 77, 86, 91, 101, 114, 157, 170, 187, 204, 212, 215, 231, 235, 250] 0x4000880009010000800040020000000000400200840200004a0000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j11.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
