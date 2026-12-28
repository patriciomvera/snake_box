import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x165ec4586)) (leaf 0x1d62b4558a3)) (.fork (leaf 0xaa14c22815) (leaf 0x420740c815))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1e635c69853)) (.fork (leaf 0x1021e43b869) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x17e2ec5983b)) (.fork (leaf 0xee1bc34867) (leaf 0xc758730c))) (.fork (.fork (leaf 0x10a13f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1b22644b889) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1762d4598a3)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1a232463889)) (.fork (leaf 0xfe1bc35867) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1ea3545a875)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x148689510)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17aeee2a4)) (leaf 0x1de2bc5588f)) (.fork (leaf 0xba16c2984b) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021fc3783f) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1d61b435863) (leaf 0x124818))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1f63dc79873)) (.fork (leaf 0x17a2744d81d) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x16e2cc53897)) (.fork (leaf 0xe61ac33863) (leaf 0x11b806))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1ea394718a5)) (.fork (leaf 0x16626c49883) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1de37c6784f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x20238460881)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 51 7 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 57 7 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x16fed829e)) (leaf 0x1da2f45682d)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1be3646b8c7)) (.fork (leaf 0xf61cc3585b) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xd219c32849) (leaf 0xcf597242))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x17627c4d893) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ea2e45a835)) (.fork (leaf 0x1021842f859) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1be33c4f85f)) (.fork (leaf 0x15e27c4780f) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d636c6584b)) (.fork (leaf 0xee1d439853) (leaf 0x129822))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1822844f821) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1887092ac)) (leaf 0x1822c4578ad)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1be36c6585b)) (.fork (leaf 0x18628c41803) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xfa1b43584d) (leaf 0x12681c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1822e45b8b5)) (.fork (leaf 0xda1a432845) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1da3ac7186b)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xea1942a835) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622a453889) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 54 6 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(inc h 61 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x14e86c)) (leaf 0x1d62bc5588b)) (.fork (leaf 0x1aa1d42c855) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1b23544a855)) (.fork (leaf 0xfa1ec3983b) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1da3ac728ad)) (.fork (leaf 0x13e2744d88b) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1be17c2d84f) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19e2444788b) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1b633c658c3)) (.fork (leaf 0x1de1bc3384f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1c22844f89d) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x181efc2a8)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0x1b617c2d84b) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1c23646a899)) (.fork (leaf 0x2022043c841) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x202304588a1)) (.fork (leaf 0x1d61ec3582b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1e638c59873)) (.fork (leaf 0x1ba2844e81d) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ee2dc53837)) (.fork (leaf 0xda19431825) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1da39462865)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1c2344678c9)) (.fork (leaf 0x1ea1d439865) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xc214427811) (leaf 0x6704e)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15b6af55c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 59 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1518f2)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0x1b21e42c855) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x102a03) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1d21e434867) (leaf 0x123816))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x2023c4688b1)) (.fork (leaf 0x11219b) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1ee2e45b8b3)) (.fork (leaf 0xe619c32863) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e6394718c3)) (.fork (leaf 0x16228448889) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1be33c6584f)) (.fork (leaf 0x1e61cc31853) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x2023f47d8dd)) (.fork (leaf 0x10e1a1) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x2b5)) (leaf 0x1822c4568a9)) (.fork (leaf 0xfa1742d84d) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x13623445883) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ae324638c3)) (.fork (leaf 0xfa1b42682d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1be2844f81f) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1722dc54839)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f63ac7186b)) (.fork (leaf 0x16e27c4b893) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1e6354698c3)) (.fork (leaf 0xee1cc33837) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x15222414809)) (.fork (leaf 0x1d22e454889) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(pinD h 56 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(bitC h 12 1 2 (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 91 [92, 89, 123] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(start h 2 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x168eca29a)) (leaf 0x1762bc558a3)) (.fork (leaf 0x1aa1742c855) (leaf 0xea1541a815))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ba3646a855)) (.fork (leaf 0x1021e42c839) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1762cc4d83b)) (.fork (leaf 0xee1bc33863) (leaf 0x120890))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1b22844c889) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e62d459893)) (.fork (leaf 0xc217c2d81f) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1c237c6b89f)) (.fork (leaf 0x15a2744888d) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b232462889)) (.fork (leaf 0xde1ac2782f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x17e6f52a6)) (leaf 0x1de2bc5382f)) (.fork (leaf 0xbe16c2984b) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1b235c64859)) (.fork (leaf 0x2022043f841) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1d61bc3584b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ee2dc59837)) (.fork (leaf 0xe619c31823) (leaf 0xb956b236))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1da3a4728c5)) (.fork (leaf 0x16a2644a893) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfa1d439865) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x87)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 52 6 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 58 7 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x172ede2a0)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0x1b21842c855) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x720d412815) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xf61ac2d83b) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xe21a433829) (leaf 0xd159b244))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023c4778ed)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1021842c821) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x202384688a1)) (.fork (leaf 0x16224447889) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x1de3446788f)) (.fork (leaf 0x1e61dc39853) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x14227448821) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x18bf102ae)) (leaf 0x1822c4578a9)) (.fork (leaf 0xc21742d84d) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1b634c4d85b)) (.fork (leaf 0x15226444809) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ca354648c5)) (.fork (leaf 0xfa1b43284d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1722dc5a839)) (.fork (leaf 0x1ca1d436865) (leaf 0x11e88c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1ae2644b893) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ae35469853)) (.fork (leaf 0xf21dc39837) (leaf 0x12e82c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x14620c11803)) (.fork (leaf 0x1722a452889) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 55 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 62 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x16ced229c)) (leaf 0x1da2c4568a5)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xea1941a825))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfe1ec3985b) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xcd593242))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b62744d893) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e62ec59893)) (.fork (leaf 0x1be17c2781f) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1be35c6785f)) (.fork (leaf 0x15e27c4788b) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1d633c6588b)) (.fork (leaf 0x108a0f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x14227c4c821) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1857032aa)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1be3746d85b)) (.fork (leaf 0x14622c41803) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x19631c61883)) (.fork (leaf 0xe21b43584d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ba2744681d) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xca18c22825) (leaf 0x11d80a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1c234467851)) (.fork (leaf 0xf21d42a835) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2102202402803004)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 53 7 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 60 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1776e75cc)) (leaf 0x17e2c45782f)) (.fork (leaf 0x104159) (leaf 0x20230440841))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021fc3b86f) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1d21a432849) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1722dc53837)) (.fork (leaf 0xd619431843) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1e63ac71863)) (.fork (leaf 0x12e25449883) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1de33c6388f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x2023fc78881)) (.fork (leaf 0x1c629c51883) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x2bd)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x19623c45883) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0xe21bc3584f) (leaf 0x12789e))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1be27c4d81f) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x17e2f45d83b)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11f88e))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1b635c69893)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x103153) (leaf 0x13a2340e80d)) (.fork (leaf 0x15e2b45588b) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(prev h 56 7 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨(bitC h 43 0 1 (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 91 [92, 83, 27] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(start h 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1686c929a)) (leaf 0x1d62ec568ab)) (.fork (leaf 0x1aa1d42a853) (leaf 0xba1540e815))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1e636c69893)) (.fork (leaf 0x1021e43b839) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xee1a433827) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1b22644a889) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xfa1742681d) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x15a2444688b) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d232463889)) (.fork (leaf 0xde1ac3382f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1538f6)) (leaf 0x1de2bc5388f)) (.fork (leaf 0x1b61742d853) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1c23646b859)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1d61bc35863) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1422744a88d) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x16e2cc53837)) (.fork (leaf 0xd619c31823) (leaf 0xb8569236))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1ca38c62865)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xf21d439865) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x85)) (.fork (leaf 0x16a2b4528a3) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 52 5 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(pinD h 58 1 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x150870)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0xc21642a849) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ee3646b897)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1822f45689d)) (.fork (leaf 0x1d21a433865) (leaf 0x122894))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1de3ac678af)) (.fork (leaf 0x17627c4d88b) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ea2f45a835)) (.fork (leaf 0x1021842f821) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x2023846e8d1)) (.fork (leaf 0x12223c46889) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1a233c6588f)) (.fork (leaf 0x1e61d439853) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1422744c821) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x15787e)) (leaf 0x1e22c4578ad)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1be36c4d85b)) (.fork (leaf 0x15224444809) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ca324628c3)) (.fork (leaf 0xe21b43284d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1722dc5a899)) (.fork (leaf 0xea1a432845) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f63b47586b)) (.fork (leaf 0x13e2644b893) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ea1d432835) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb615429843) (leaf 0x11620c05803)) (.fork (leaf 0x1d22a453889) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 55 0 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x16bed029c)) (leaf 0x1d62ec558a3)) (.fork (leaf 0x1aa15422815) (leaf 0xda19416825))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfa1ec3583b) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1822f45d8ad)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x121812))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e62dc59893)) (.fork (leaf 0x1be17c2d81f) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19e27c4888f) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d636c678cb)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1822844f899) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1558fa)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0x1b616c2984b) (leaf 0x20238440861))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1f23646a899)) (.fork (leaf 0x20220430841) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x18e31461883)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17a2744a81d) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xea19431845) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ca31452865)) (.fork (leaf 0x16a2744c895) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1a233c64851)) (.fork (leaf 0xf21d432855) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xc214426849) (leaf 0x6b056)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 53 5 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x176ee65ca)) (leaf 0x1622bc5382f)) (.fork (leaf 0x2b03603c0590ac15024018) (leaf 0x17a2ec1e83b))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021f43d86d) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1822fc5b89f)) (.fork (leaf 0xf21a432849) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x107145) (leaf 0x1f63d4798e3)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x17e2e45b897)) (.fork (leaf 0xce19431823) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1a22c448889) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x19e32c4784f)) (.fork (leaf 0x1e61cc29833) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16629451883) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x2b9)) (leaf 0x1822c456891)) (.fork (leaf 0x1ba1742d84d) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1c23746d89d)) (.fork (leaf 0x13623c45883) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ae33c638c3)) (.fork (leaf 0x10216d) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x13e26c4781f) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1f22e45b839)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x1b635c698c3)) (.fork (leaf 0xfe1dc33837) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 56 6 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨(low h 44 [43, 42, 36, 60, 12, 108] (by decide)),(cycle h [29, 30, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 91 [92, 95, 75] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(start h 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1696cb29a)) (leaf 0x1762bc5588b)) (.fork (leaf 0x1aa1642a845) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea3646a895)) (.fork (leaf 0xfa1ec3986b) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1762ac4d83b)) (.fork (leaf 0xce18c23827) (leaf 0xca58d240))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1762dc59893)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x104139) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13e2444788b) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1d234464889)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x14227c4e891) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1548f8)) (leaf 0x17e2bc4782f)) (.fork (leaf 0x1b617c2d853) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f23646b859)) (.fork (leaf 0x2022043e841) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x2023045e8a1)) (.fork (leaf 0x1d61ec35863) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1e638c698b3)) (.fork (leaf 0x1ba2f45089d) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xd219431845) (leaf 0xba56d236))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x16a2744a893) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xea1cc32855) (leaf 0x12c828))) (.fork (.fork (leaf 0xc214427849) (leaf 0x4f01e)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 52 7 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x173ee02a0)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0x1b21642a849) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1f61ec3583b) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x17a2b44e83d)) (.fork (leaf 0xf21a433849) (leaf 0xd259d338))) (.fork (.fork (leaf 0xca15424845) (leaf 0x2023c4768d1)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1722dc598a7)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1d6394718c3)) (.fork (leaf 0x14224446889) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x19e32c6384f)) (.fork (leaf 0x1e61ec39863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x10ea1b)) (.fork (leaf 0x1c22844e821) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x18ff1862e)) (leaf 0x1622bc54831)) (.fork (leaf 0xba16c2a84d) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1922a444809) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x10f1c5)) (.fork (leaf 0xda1942682d) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1be2844f89b) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1822e45b839)) (.fork (leaf 0x1ca1d432845) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfe1dc39867) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x12222408809)) (.fork (leaf 0x1722c454889) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 55 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 91 [92, 89, 83] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(prev h 63 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x14f8ee)) (leaf 0x17a2b45282d)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x720d419825) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x17a2ec5689d)) (.fork (leaf 0xe21a433865) (leaf 0xce595242))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1e23bc758af)) (.fork (leaf 0x1b62744d88b) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0x10415f) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x19e2bc4788b) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1d636c658c3)) (.fork (leaf 0x1021c437851) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1c22844f891) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x15687c)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1f63746d85b)) (.fork (leaf 0x14624c41803) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c631c61883)) (.fork (leaf 0xda1ac3284d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1ca19431825) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1de3b47586b)) (.fork (leaf 0x1aa2744a815) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e234467851)) (.fork (leaf 0xfa1d432835) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x2402803004003004)) (.fork (leaf 0x16e2bc53827) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 90 [92, 82, 122] (by decide))⟩,⟨(bitC h 46 0 1 (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(pinD h 61 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1528f4)) (leaf 0x1622bc4782f)) (.fork (leaf 0xf617c2e85b) (leaf 0xda19426845))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021fc3b83f) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1d61bc3686b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3cc71873)) (.fork (leaf 0x13a26c4681d) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x17e2dc59897)) (.fork (leaf 0xe619431843) (leaf 0xb6565234))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1d239471865)) (.fork (leaf 0x13625c49883) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x19e31c4784f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x2023e460881)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x63e)) (leaf 0x16e2d459893)) (.fork (leaf 0xfa1742a84d) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1fa3746d89d)) (.fork (leaf 0x19626c45883) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1101c7)) (.fork (leaf 0xe21bc3382f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x10413f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1422644b889) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1e635c698c3)) (.fork (leaf 0x10c177) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15e2b45582b) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 91 [89, 95, 75] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(finish h)⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x14d86a)) (leaf 0x1762b45588b)) (.fork (leaf 0x1aa15429845) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1e636c698c3)) (.fork (leaf 0x1021e43b859) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xee1a433847) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1422644a889) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1762d459893)) (.fork (leaf 0xfa1742a81d) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ba3544e85d)) (.fork (leaf 0x13a2444688b) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b232463889)) (.fork (leaf 0xde1ac3384f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x153876)) (leaf 0x17e2bc5382f)) (.fork (leaf 0xf61742d853) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1c23646b899)) (.fork (leaf 0x1021fc2f83f) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1d61b43582b) (leaf 0x124898))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1ba2744d81d) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ee2dc598a7)) (.fork (leaf 0xd619c31843) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1a626c49883) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1be33c4784f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 52 0 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 91 [89, 83, 123] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1706d929e)) (leaf 0x1da2b44682d)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xf61cc3583b) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1822f45a8ad)) (.fork (leaf 0xd219c32829) (leaf 0x122814))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1b627c4d893) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x17a2d44a835)) (.fork (leaf 0x1021842f851) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x2023846e8d9)) (.fork (leaf 0x19e2bc4780f) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1a233c658c7)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1298a2))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1f63cc758db)) (.fork (leaf 0x1c22844f821) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x188f0a2ac)) (leaf 0x1622bc56891)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1f637c6d85b)) (.fork (leaf 0x13224444809) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1aa324628c3)) (.fork (leaf 0xda1ac2682d) (leaf 0x12689c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xda1a432825) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f63b4758cb)) (.fork (leaf 0x111195) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ea1d432855) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722a453889) (leaf 0x14b8e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 54 7 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 90 [94, 74, 26] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 61 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x14e8ec)) (leaf 0x1d62bc5582b)) (.fork (leaf 0x1aa1742a815) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ea3746a895)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1822f45d8b5)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x17627c4e89b) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x16e2cc51833)) (.fork (leaf 0xfe17c2d81f) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1be36c6789f)) (.fork (leaf 0x15e27c4888f) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1d633c658c3)) (.fork (leaf 0x1de1bc3382f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x112a23)) (.fork (leaf 0x14227c4e821) (leaf 0x14be9051e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x15587a)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1b235464859)) (.fork (leaf 0x20220438841) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1d61ac2582b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13a2544681d) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1ca1b432863) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ea39452865)) (.fork (leaf 0x1aa25449815) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1e2344678c9)) (.fork (leaf 0xea1cc2a835) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe214427811) (leaf 0x6a054)) (.fork (leaf 0x1ca2b452825) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 89 [91, 81, 25] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 60 0 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x176ee62a2)) (leaf 0x1de2c4578a7)) (.fork (leaf 0x1b21642a819) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x104a07) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1822fc5b8af)) (.fork (leaf 0xe21a432849) (leaf 0x123896))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1422744d81d) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1722dc59837)) (.fork (leaf 0xce19431843) (leaf 0x11a804))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1e6394718a3)) (.fork (leaf 0x1a228448889) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1de33c6584f)) (.fork (leaf 0x1e61cc31833) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x2023f47a8dd)) (.fork (leaf 0x14e29451883) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x2b7)) (leaf 0x1e22c4568a9)) (.fork (leaf 0xba16c2681d) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1c23746d8d5)) (.fork (leaf 0x19623445883) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ae33c648c7)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1be27c4d88f) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1722dc4c839)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xc4581300))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1d638c658ab)) (.fork (leaf 0x1ae27c4b893) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1e635469893)) (.fork (leaf 0x1ee1dc39867) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x19222424809)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 56 6 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 91 [92, 89, 27] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(start h 3 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x168eca592)) (leaf 0x1d62bc558a3)) (.fork (leaf 0xb215422815) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f62ec5983b)) (.fork (leaf 0xee19c31847) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1b22e44c889) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1762dc598a3)) (.fork (leaf 0xc217c2781f) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x102139) (leaf 0x1c237c6789f)) (.fork (leaf 0x15a2744680d) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b234464889)) (.fork (leaf 0xfe1bc3384f) (leaf 0x128820))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x14227c4e899) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x154878)) (leaf 0x1de2fc5788f)) (.fork (leaf 0xf617c2d853) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1f23646b899)) (.fork (leaf 0x2022043e879) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1d61bc3582b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f63cc59873)) (.fork (leaf 0x1422744681d) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x17e2dc4b837)) (.fork (leaf 0x1c61cc33863) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1aa2644a893) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1d439835) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x4e01c)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 52 6 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1736df2a0)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0xf21642a849) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1f61ec3585b) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1d21c434867) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023c4778d1)) (.fork (leaf 0x1b62ec4d893) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x17e2e45b8b3)) (.fork (leaf 0x10218428821) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1a224447889) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x19e32c6388f)) (.fork (leaf 0x1e61dc39833) (leaf 0xeadce252))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1822844e821) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x18c7112ae)) (leaf 0x1e22c4578a9)) (.fork (leaf 0xc21742d81d) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f636c6585b)) (.fork (leaf 0x19226444809) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xfa1b43282d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x14227c4d897) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1ca1b432825) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1de3ac7186b)) (.fork (leaf 0x16e27c4c897) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1b6354698c3)) (.fork (leaf 0xf21dc33837) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x18620c21803)) (.fork (leaf 0x1d22a452889) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 55 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 91 [92, 89, 95] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 62 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x14f86e)) (leaf 0x1da2c45682d)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xde19c17827))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1762744d88b) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19e27c4788b) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1d633c6584b)) (.fork (leaf 0x1021c437869) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1822844f891) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x185703604)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ba36c6585b)) (.fork (leaf 0x18622c41803) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1a631c61883)) (.fork (leaf 0xfa1b435865) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1ca19431845) (leaf 0x11d88a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1aa2d44e895) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e234467891)) (.fork (leaf 0xfa1d432855) (leaf 0x12d82a))) (.fork (.fork (leaf 0xc214426811) (leaf 0x610a212422843084)) (.fork (leaf 0x16e2bc538a3) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 90 [92, 94, 122] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(prev h 60 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x152874)) (leaf 0x1de2c45788f)) (.fork (leaf 0x108159) (leaf 0xba15426845))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021fc3b85f) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1d21a432829) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1ba2744d88d) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x17e2dc598a7)) (.fork (leaf 0xd619431823) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1d2394718a5)) (.fork (leaf 0x16625449883) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1de33c6384f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x2023fc60881)) (.fork (leaf 0x1662ac51883) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x2bf)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xc21742a81d) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x15626c45883) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x10d1c7)) (.fork (leaf 0xe21bc3384f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x17a2ec5983b)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc658523e))) (.fork (.fork (leaf 0x10113f) (leaf 0x1f63ac5586b)) (.fork (leaf 0x13225c4a889) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1b635c69853)) (.fork (leaf 0x104177) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb215429815) (leaf 0xda1341680d)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨(bitC h 43 0 3 (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 91 [89, 95, 83] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(start h 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 0 (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1686c9590)) (leaf 0x1d62b45588b)) (.fork (leaf 0x1aa15429815) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1021e434859) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1762cc5583b)) (.fork (leaf 0xd219c23827) (leaf 0x120810))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1722844c889) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1e62d4598a3)) (.fork (leaf 0xc217c2d84f) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x15a2744688b) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1a232462889)) (.fork (leaf 0x1de1bc35867) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17def42a6)) (leaf 0x15e29c4782f)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f23646b8c9)) (.fork (leaf 0x2022043f879) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1d61ec3786b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1422744a81d) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x16e2cc4b837)) (.fork (leaf 0xe619c31843) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x13a2644a893) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf21d439835) (leaf 0xf15db256))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 52 5 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 58 6 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1508f0)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0xc21642a819) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ae34c63897)) (.fork (leaf 0x1f61ec3985b) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x17a2d45689d)) (.fork (leaf 0xe21a433849) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1de33c5786f)) (.fork (leaf 0x1b627c4d88b) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ea2d452835)) (.fork (leaf 0x1021842c851) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x2023846c8a1)) (.fork (leaf 0x14224447889) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1a233c6384f)) (.fork (leaf 0xee1cc31853) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1822844e891) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1578fe)) (leaf 0x1622bc56831)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1b634c6585b)) (.fork (leaf 0x19224444809) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ca354628c3)) (.fork (leaf 0xe21b42682d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xea1a432825) (leaf 0x11e80c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1da3ac6586b)) (.fork (leaf 0x16e2644b893) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ae35469893)) (.fork (leaf 0xf21dc39867) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x12620c09803)) (.fork (leaf 0x1622a452889) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(pinD h 55 1 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x16c6d129c)) (leaf 0x1d62ec5588b)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x15a29416825))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1822f45d89d)) (.fork (leaf 0x398370680ce18823026) (leaf 0x121892))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1762744d893) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e62ec598a3)) (.fork (leaf 0xfe17c2781f) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1be35c6789f)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1b633c6588b)) (.fork (leaf 0x10116f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1c22844f899) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x184f022aa)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x1b61ec2d853) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1b23544c859)) (.fork (leaf 0x12622c41803) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1c631461883)) (.fork (leaf 0xe21b435865) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ba2744a81d) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1ca1d432863) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1aa2744c895) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1c234467891)) (.fork (leaf 0xf21d432835) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xe214426849) (leaf 0x79072)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 53 6 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(inc h 60 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1776e72a2)) (leaf 0x1de2fc588af)) (.fork (leaf 0x2b03603c0600b21582a048) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1822fc5789f)) (.fork (leaf 0xf21a432829) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f63d479873)) (.fork (leaf 0x17a2744d895) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0xe61ac32863) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1e63ac718a3)) (.fork (leaf 0x340580a012223846010) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1be33c6384f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16629c51883) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x2bb)) (leaf 0x1e22c456891)) (.fork (leaf 0xfa1742d81d) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x15623c45883) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ae33c63847)) (.fork (leaf 0xe21bc35867) (leaf 0x12781e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x17e27c4d81f) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1f22e45a899)) (.fork (leaf 0x390360680ca18822024) (leaf 0x11f80e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1d638c5586b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ee1dc33837) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0xba1340e80d)) (.fork (leaf 0x1762bc568ab) (leaf 0x1646c1298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 56 7 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨(low h 44 [43, 42, 48, 36, 60, 108] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(start h 5 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1696cb594)) (leaf 0x1d62ec578ab)) (.fork (leaf 0xea1642a815) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ea3646a855)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xde19c23827) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x13e2744d893) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xbe16c2781f) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x15e2444788b) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xde19c2782f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1822844f89d) (leaf 0x1458da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1816fb2a8)) (leaf 0x1de2fc5782f)) (.fork (leaf 0xf617c2d84b) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1b235c4c859)) (.fork (leaf 0x2022043c861) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x2023045c8b1)) (.fork (leaf 0x1d61ac3182b) (leaf 0x12581a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1e638c69873)) (.fork (leaf 0x17a2844e81d) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x16e29c4b837)) (.fork (leaf 0xea1b432863) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1ea3b472865)) (.fork (leaf 0x1aa2744a893) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xea1cc32835) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xe214427849) (leaf 0x6604c)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 52 7 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 59 6 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x151872)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0xf21642a819) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xf21a433829) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023c4768b1)) (.fork (leaf 0x3342e84f09c1362484501a) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1722dc59897)) (.fork (leaf 0xd619c32863) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1d6394718a3)) (.fork (leaf 0x16224446889) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1be33c6588f)) (.fork (leaf 0x1e61ec39853) (leaf 0x12a824))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x110a1f)) (.fork (leaf 0x340380600a113826048020) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x2b3)) (leaf 0x1622bc48831)) (.fork (leaf 0xba16c2a81d) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1f636c4d85b)) (.fork (leaf 0x11e23445883) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x19e324638c3)) (.fork (leaf 0x1da1b43284d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1be2844f88f) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1ca19422825) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1b635469893)) (.fork (leaf 0xfe1dc39837) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1322240c809)) (.fork (leaf 0x1d22c454889) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 56 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 93, 13] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 91 [92, 89, 75] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(start h 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x16f6d729e)) (leaf 0x17a2b44682d)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xf21a433865) (leaf 0xced96242))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1e23bc678af)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1ea2e45a895)) (.fork (leaf 0x10aa13) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1fe37c6789f)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1d636c6588b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1fe3ec758db)) (.fork (leaf 0x14227c48821) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1568fc)) (leaf 0x1622bc568a9)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x18624c41803) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1a632c61883)) (.fork (leaf 0xda1ac3282d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xea1b434865) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1a233c48851)) (.fork (leaf 0xfa1d42a835) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xe214426811) (leaf 0x640a813024043084)) (.fork (leaf 0x15229c52889) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 54 5 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 90 [92, 74, 122] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17a6ed2a4)) (leaf 0x1de2c45782f)) (.fork (leaf 0x1b617c2e85b) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021fc3785f) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x17e2ec5789f)) (.fork (leaf 0xda1ac3182b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x17e2dc59837)) (.fork (leaf 0xe619431823) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1da39471865)) (.fork (leaf 0x16625c49883) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1de37c6788f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12b826))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x2023c460881)) (.fork (leaf 0x15a2a4528a3) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xba1542681d) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1c23746a89d)) (.fork (leaf 0x1962ac45883) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x19231c62889)) (.fork (leaf 0xe21bc2782f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f62f45d83b)) (.fork (leaf 0xd219c31847) (leaf 0xc758723e))) (.fork (.fork (leaf 0x10813f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1722644b889) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1e635c69893)) (.fork (leaf 0x1021e43b875) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xba15429845) (leaf 0xde13c1780f)) (.fork (leaf 0x1762b4558a3) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 57 6 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13cc27d80710a42082a0e7ca29039e28ba1c0cb8d11a50df64388875069d0dee161820505650dce15b8c3105610db65e580950586037a1b0cbd5145e2e4425885c286bb17c42db434f94720d3a1aaca7714e62f8a1a9c47308ba0d461f883f303d10cee19d8a1b069f28f410a434d8ece2f2a1a5cadd10a90cd65e7831f066a0d840f443498be217cc46c43478212042c105434597022dc42df434393c6279c0f542978db60a5c1a0c47317950cfe24a8bd5147228ca19dcbd3142e075450d4335979e2f2c18f847f03d20c8c1c64333862e0c861f483e503d10c7e5e5847f0633022c06d431786c60a4a18ac3ef07da07a2189c3c30792082a188d06d20f909fe13f8ebe861b09fc75e430b84fe3aea184c27f1d710c1e13f8eb6849f093c6ec4305849e375a181c24f1ba90bfe1278dd285fb093c6e8425b84b6372a17ac25b1b910bce12d8dc685db096c6e242e384b6370a12ec25d1b590b8612e8daa85bb09746d442b584ba369a155c25d1b490aa60058d9c84cf099c6a542a584ce3522150c2671a8d0a7e1338d4484b30964695425f84be346a14dc25f1a3109861308d0c84ab0984685425199fa094412a8cee85330944675409d97860272021cbc300850a5e36f86db050d0a564f28bd4852711b422e429190b631ac42c42879796010406d42838f361e745f140ff81fe2f3213fceb300023ad213ec08b010109ee55a8ab703d509de5d18afc83830704417402d979e0e34016839484d320b4632882a84c7348c692809b8dba026c5e9425d9b4208846d1425b9b7e1f746e042579b5e305c6d842539bb61ff46ee424f9b9a08b46e7424b9b1a362c6b08c0f1ac5002e6a7800b04ca099c6c3824b1a76352c6ad800b04ce09646c3824b1b1235bc6b88d611ac6355c6a482691a71092e6bc8d771a623034699400b84ee09ec1338d4d04ca34fc1318d2f04be348412e824f04a6095c12d824b001641ec83c8cb08017002c65f424b8496333212dc25b19ad095e12b8ce484a7094c67a424f849e341212ec25d1a2509ee6a78d5e84ef099c13282591ae635d46b08d631a9e356c6a58d3d04d334ac6918c071a4909461288cd9042e336a128c25119b9099e6a082271a85099612c82631a590966132826704b209541288cff1a0233e46768cef19d233740978cda84cf0984687426584be3472131c26304c20974688426384be347a130cd070006342212fcd15043a345a12ec24f04b2340a127c253049e33ca129c25704a6338a12bc25b04ae335212dc25b04ba41e483b8cae84bb002c65e425b8496332a12cc24f04aa33c2127c253049e3382129c25704a6334a12bc25704b241dc83a8cac84b3002c65d42578496332212ac24f04a2337a127c253049e3342129c25304aa41d48398caa84ab002c65c42538496331a128c24f199e0944129907120de329a129c00b196909461258cc2849f093c128907320e232a2128c00b196d093e662824b978e3302005cbc3196500260048c63001509260048c61001508f60048c5f001508ce0048c5d001508be0048c550015001e0048c39001500160028bf3000d08b60028bf1000d089e0028bef000d000e0028bed000d00060008beb000508860008be9000508760008be70005085e0008be5000508565e48bc517bd082e5e38bc317b907ae5e28bc917b507a65e18bc717b107965d8800a83c72cc400541dd965e002a0edcaa9001507664c6800683af262c00341d59312001a0e8c987000d073e4c18006839b260400341cb92ba000a0e4c9590005071e4a8800a8387253c00541bf8fda001a0dec7e7000d06ee3f18006836f1f8400341b38fbe001a0d4c7bb000506063dc800282ff1ecc001417d8e16001a0bdc709000d05e6383800682ef1c0c00341758e02001a0b9c6ff000d05c637e800682df1bec003416d8d82000a0b5c6bf000505a635e800282c71ad4003415f8d62001a0adc6af000d0546356800682931aac00341418d52001a09fc6a7000d04f63528006827719ec00141398cee000a09bc675000504d63388002825f19bc0014129800e19b40024127800e19ac0024123800e19a40024121800e199c0024117800e19940024113800e198c00241078006198400040f98006197c00040f58006197400040f38006196c00040ed8006196400040d98006195c00040d78012194400540d58012193c00540d38c860022068c6410011033631e8008819318e400440c78c0a0022062c6010011030e2ce80088183166c00440bf8956002205ec4a9001102ee25380088173129400440b78946002205ac353000902ce1a88004815b0d3c00240a986960012052c349000901fe1a3800480fb0d14002407b8616002203cc309001101de183800880eb0c14004407383020012038c17b000901be0bc800480db04dc000406b826a0002034c0c50009019e061800480cb03040024063817e0012030c0bd0009017e05d800480bb02e4002405b816e0012028c0b50009013e0598004809701ec000404780e20012016c06f000900ae0358004805300b4000402780520002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xaca309c4710492158430986368b7716fc62985ba8c8f170461885ba839f073c5ea441988322f4a322c00112c1190e11e8b968c8300144c7463f849218da06fc0df179518f63ae8bca8c77089c3864639943a2f4a31aca2b17a9187e5198bd48c3b28645e940ab870a2f1c055461b80020c6a30bca1b17a5185600186b6895b08840a14417882e2f4a20ec41d17a510862108bd2845f08bc256460b845a1fca304c21d0101036e06d8bca81bb03745e540e181c22f2a1c6c38d179d00be10b802e87170e2c5e74183845a060a2cfc2330b3d181e11087bc861f001c1874395872a2f3a1c9c393179d0e3e1c78bce8c0b09245da4603945e2f52300ca2917a917fe0048bb681fb03f45e645fd8f062f322fdc21d0d8917e63be8bcc8a5b1e145e645278efe2f3216ec0090c890a86293852d17c101060208bce84c30b741508d951b2e36346c5824b0bf20a846ca824b1b1636346cb87931af235f46b38d4f04c117e65e581111aee35f46b38d4f04c10a8615085f90bf60a846a782611ad2354414f853904c60a6c12a855b0532339c5fc8ce88bf70a846b18d671a9e09822fccd611ace353c13045f783f217d617382b88be73de42328f7a813b2f2c04d809c8bd738344338e0e820304045e645e394a229545f145db808e082a2adc55b19f515062a090408bb3150481f42a18542360a131c2631a4d14e629c8d348baf0d8c1b38b2515f914d610185348bab090c60c82468ba311cc5e745b382aa01cc12243cb9e4e0f2c7944535843a0fa429a45af9cba23a472f45ad9ef228fc7bd45a79cba23b472f40a5979e0e34052838e8b4721bc0f982150b430014105459d9d320bc474b459b9cd639746198e5e87230e445e7459381b62f2a1a0c341050d16461a885c28b1f2c44289458d8c4a0ae22c5c461188a116a2c4cb2509522bf22c3c32f0bc213ca2bfca3b146e2f8a071cbcb01c62fdc06f457b865e173427945798dee0e022bac801100e07aa178c2f112922f322b9c2c9055d15be16482af0acf086c10c81e88923123c2488bcd05531bdc3be426583260aba12ec815102e07aa12dc4b70aba13ca12cc2170d01095e408880b03d5093e4f789eb03d5002e12b8567049e096c12f8dbd04ba002c6a782591aae0aa41258d6a80170aa412582651ade36140058d9e8acf094c6f342579bf237dc2b382571bd1159e12f8db905ea0c14170c2531bc9097e17085670542361412f82651ae1159e6cd82a11b0235dc6bc8d991b1a30446c542a184be35b46a7826184a2354a12fc25104b23562128c2a10ace15bc12f82610ab609422b7c2631a51159e29c8d368ab733dc3518cf88aaf3a940038ea68aa33b7c0028ee0892b2f3c77683671ddd106e20d8bcd1f5a12547d7441b9f5a106c7d7454da022122c8094541a07a174481d42a5a0ba092482f4267a0ca0024833426584b23574133853904ca34ea12cc2a50a82098c12c45418a7234e2131cd2304c62f2c04b8d248a7f2f5476889771da514ee25783828a7334c41c28d328a6f362c6c687a90f4a085229ac08d010114ce10a8227041514c6344882e8a5700041af83250635144e5828c9315fd143e555850d96222c0a285c4d50a0d142638886870d010f861f08bce8a0f26544cd845c89ff21542738163042913b65e6817502f61dfa274ca1517a5139e42881b710a9138e1f183d9041513864a187db10a1136e57f8c83160d136649f877c89af2ab455781ea89ab11cc5e744d3979a1e0425184d18f1a0852262c48f08bd02ce5e78395005a13ec27980b30989133e1a3803b01b91316038820a898718a422f44bb8ab215845f044b9923a037a255c347041600ec072420f841e068c31482e7055907f60fe80808953264c4cc81ea894f1484291820a894b2f4c50d8c8f1439128e5e6878102e21df2250c2af057230dc488449d942e2f4a24dc26f0415126604a80da892f09046018244891715bc5e743a382a60e8a241c52302a613e223ec2eb030e0dca23dc51b1836145223cc215000a0d1a235c87710ea2f8a232ca4f14920852229c5e1083100c60188bce88a328b45ea444f9c2638a2139ce5d04e6397a225cc690f0d040e0818bcc888f287c5e94445946631c45184105979a0bac08244438f8e1ef221fd0250466409a21ecc2f055d10ee0828bcc875f24741d7443788be313c22d44319e963d7a217cfb9045e3eea20fd047083d10b662885be885312dc2dc442593ee280422d43cd879a414220fc3cd209d0fe61fc8bd288372a745ea441389620e72207c5c1185a16da203c4070f05102e1588c2b0559101e6338784837b24744028829037a209a202c805174a2c12201caa10d3e0eea200c70f0d890ffe4b98a3087f7174c2de439d8be20e721fcc41d187e107a1fbcb03194a2c021f7c82907a721844328be287a33fcc2928ff4879f273c63589cc879b412c11e904c8783314c23143bb87762f321dfc899112e07aa1d8c9ff07610ef65ce8bb687771df4639877e8773225444881ea876f25d40f543b58fb607aa1d9c7fb16110ec64fe81ea875f24b410282ae875b214463e8852875705ec10a43a9904e31f441243a790320a421d2c97513890e8e27b8c3f09f10e760ff839c86770cec5e9439d8b9e16fa1cdca05112a1c643624389847a182a1c2c6f917a90ade17582b68133026436f8bd28707)) (q (ReplayFast.packedGroup 6 0x494095820a8ef3181c0f5477791ce2f8a3bacf711f0d020e041860889ff0484089814909fd05460a8813d0a4d1dce239845d06ca0d7c2b3476f840a1dba3b8cbd512e6187c0eb89ce8edf173c2dc476d8eca1dae1a786028ecf25cc4e7476597aa31c437787328ec711bc22e415b904e056c4164761961a2c4c5f1475f98ee20a23aecfeb1ff51d6e3598665079a19a4170841f06091d6628e8be08eaf239410a475585ce2f323a7c461189211723a6c7f50ff207aa39fce3d1ca11cf639c8c910d2e2c944e547398d2e2c944e443ab97aa2f3437b8603039e0eac2fe473791ca236239ac8e50dde2362398cbcd152e1cc2399cbd5069e08544b9861e8e632f3437b869f0bf11cbe36685fa8e2311bc230470f855a307c159470d8fb2238c46d470b979a1e2c37685fc8e130814383c5d30b711c1615f82db05651bf648e86fc8e072f3c2b1803f07191c0659085fe8d73084c35c46ff92321bf63fb89108df71bac3c587888df3203440481ea8dcf2c7c43288548dcb0b9415c46e3938a27240e684fe8dc3200c3ff81ea8dbf12d425981e88dbb203c5928afc871f0e3c61e83928dab246440289108da7026c5e546cb900a2c44584449997960b4424c44f182ae15b4197858718ae13c2364c3230c351b1e0198189005d1b165e582d10112036a361cbcf006e1af2360c4c9098e07a235fc09508311af65e7832f0ada0e3235dc5cd0b851ae617282c9030e0ae22c7c8050b1d1ade39085fa8d6b0dd41bb81e88cdf2ac455981ea8cc72ac4330c9750c890cc61988bce8a2f082c253815d0a2d14e67fb85388cbf3f547f4465d9faa3f92184cfc91f4a0c2232dcf7f1f2119667a98f6e8c673d4c7b446319e5a3d0a2d1cf011e2d155e7808f1c8a7f155c29f459d9cc639da2ccce631cf9154618a8e4c8a9b38e472645419c72394a17ec2fd1c5112566f68e0484a7094c6ff43079bda37fa176c29b0b3a3cba14dc29b0aa23c6214dc49505360bb41838ec8892b1254781429b8a660a6c3318e8e8a67133c3308e78899f127c32f8e64893f0c5432e8e4e862b0c5432d8e3a862b0bf432c8e2a85fb0b8c17e8e1485c7094c1718e0084fb0874009831504f9094e15582531bdd084600e801b099e2f2a040c21d0116084404043e387c627544ef83d90a6510e643681ed0b4510064ff86cd043a222437984008267127c09940b1893e02c2022c49f008906b62cc81ac862318cc21c428d8c660a32145c631051507de31881f684a30944337426384a235f4131854d1b250aae12882ab062235fa21fc43f0a81199e33385408cd710fc33546b38cce19aa358cfef20011abe7f88ffe8d5b3fbc7ff46ab9f9e3f82354cfcf1fbd1a9e7ce830c8d4b3dd47c646a19eee3e2a347cf751f151a367a58f608d173c8c79c46859e4a3ce2340cf231e7519fe7928f3a8cfb0c0c786427f9d0609fa33dce8504fd19e672d8e6e8cef396473746759cb639c2339ce311c89002e0058e208ce3002c70f466f9afa0aaa128c66f04a23552337cd511ad1099e82a8266860b414c13342f5a0aa4162170d05320b1097e12f8e088533097c703400b84be002c7054261853237c212fc66f05c20c1417a826104be36ea337c2991be919b614c8df284cf415c13343cda0920f322a0d0390a8119ae81b85408bb340d42ec4669a066176221fd00f087d199e806843e8ab7402c2ad4665a012156a29cd0070a7110be8028538861b3eac186430b9f520c2a20dcfa7085e106c7d9442f885e3efa2cecf150aa3125477f43039d9e0c0a17fcecd05fd0bce76582f28a7f3b1c1764495860e12542a88ec50a7e3b522a8c5511dc5125624a8ef084ff3a5413f42b59d260ad214fce91053d155e746829a860f198c18385571d16167474d45578aae3aa2331ce750cc3398432fce4b0cbb38dc32dce270cb3384417ecdfd05c7094c6f542ab9b22098a129c54d04a60bf41718db31b1e0aaa129c2531bbd15366bd83119aa2359212acce904a90a96673825484cf0c4413382a520c5099e133906a86230c442a682a520c115361339068887f10fc811854d203110fe21f902c8ab7156c810854d202d156e21f902a8a7314e480f854d202914e621f9028861b0c3420d8fb6861b10bc7e1430b8616106c7da430b885e3f02184c30908363ec2184c42f1f790c0e18183090a7e3b72184c5511dd50c0e24a8ef885ff0bfc181853f1db50c0e2a88ee885ff125477b42f385e60bfc29f8ed885ff154477342f3892a3bd2176c2ed05e614fc76b42f38aa23b92176c4951de509fe13f82ed0b3a3a8a176c5571d610ad618682b50b3a3a8215ac5571d5d0a7e185829f0b3a3a7a14fc5571d590a6e184829b0b3a3a7214dc5571d550a6614c830304c236dc179429984a6378a131c26305fe0bb415a8db484c7094c6f04255853e14e4131829b04aa0a642ad46578d1601045e546559f4611d47d0465395322f520fec21d014e07f2328c2c102ae0912327c21d0d961b12124c24917322ed2326c21d011202020a1c221096a05340a1453190c614c2284cb110fa620b2221c2170a110e8e11084428637148c1d1400180020c94259831a8c972a3454c846280af014c02b8b2510a10ef6110819702ca050a004c0090779192610e84008807100c5e6439b843a0e6a17cc2f105f10d365e5876118da0d3231bc2af1842) (q (ReplayFast.packedGroup 6 0x2a4c4b5ca7914e125962368bd28f4b04443d28bca92c3236463d88d682c3148c0b0851892bf1bb45ea472f90fa1bd439746cd8e321b3443e85a692bb06340c881e8915b22b45e5436786ce2f3a122c4a700c308fc030824492b739242d78e511ccd20de5e58d63106d077e0ef81c492b32a345ea449b84da126a2e1c3e70ba6170a4abc85f0fb221624aac5f103fe16ea4a9c7370f1e0eaa1c0c6f5112a0e0247ac9f513f207aa2d3c9f90dea17ea1f6ce5d1cbe169c47a8be286470fb419183570fe50a8601a838c819f043408782a1068d032e06580cf014a0d1a2cdce6d0b3639247284407880e2f324a8c02f03d11fe634e87f9129f1a1c12c41f184a21e7410a41ef83de07c45f0494d918e3f6a0b3c1670a31252e36b8214839b07341e74949870a180249bc88f12572e345af46d39276234a04bc0970da5248e4428b7116bd247e31c8331029e13ca48ac14f047d06ee0dd8856920f2f3c19780b292070b4411f4703979e11fc381430f821a0c3a480c7f71059014607f805101f923e67888f331dfa168a3f1c46f07d61d3a3c5c0db00be03720f9c9370fc507b67068e0f03da07cc10544d18f16134247bcbcf065e15741c6406f847e01bc12145158fba1452477c10d021e2f820a3c14702ba12b2476c7d11622209a475c93f0dfd10a62e6842891a315742c3483b845608a4279483784960aac40f8d769033173c051475b8ba61062353c22d042919b65e988190c390a96152875a8ccf0a9433346558caa1a9a184c83b0caa0c2229cc2a50a7110be152842e8837195420d453f906e19b2267c7810a7d0bce3c082f284ab20dc12a84cf1cf90bfe3c082fe8cfb1e0433e4299906e0a62130c83704c1097e41b825e853720dc3c082550535154641b82550aa1127e41b8255093d0bb612a88370f020bb47a1425384aa20dc1294533906e095429948cd84aa20dc2678e7685fb20dc12a82fc855720dc12a82aa849720dc12a824a862b20dc12a83151ca519ce00586728d670a94359443f854a10fa335c2a50cd5156e152855a8ccb0a9433246ab90761aaa354c83b0d510c2e32a830a861b19547cf830c919320ec7e548c790763f32462c7170e3607aa460c7170e3609ea45fc1670959150e2a1848b07ed22be48d88ae9177065c0cd81e89173082c253832b09e922ce0d181a503d122c65858b0f17c5229e298868910c6229a457c93f101e2442456c0e117ea037a054c0a9041522ae41788a798f220a2452cf2707c63ca2450cbcb08e6227e01a80da913b2f3c01a838e913739741428e5e91272f2c16180e290ef0d7c1b281e890eb1bbc2284871831a15ca36ecba50db921765e9846f07f1214e6c687931b15213e314831690971a1c4938826893b0b9c15942e384aa20dc17185eb089d0f161e283c717c110565468a7081370cc420a809b093921265e580dd180603823e9c7d317a912665e5803f08fe1262423c5cf040a125a420c8d5190a234a41ac88b112619c616186250c6d07863298a8d086d002e41b8671108237ec0f088350015210614c800a83c307846f4483b9f8a132c7e348379b5e05646d842a5964a407212ac2550cae0a9232ac655179d20d6130825e90671c8c37885fa904b014402780de8a23144428a80d10eb100ce0c880329047160c2aa4821833a067c57f472783d6095c393869904b1207e6c681111b152076237846680ab1c8c39381ea8067015401945c197462aac5af41d7971a2e442e041cd83ae073430f4033806600ba0a0c14102be149a097c135025e17e239bc5fd027e17e2375c6eb0e6d2066636844683a3075c0e8861c89a72f3410a869509a50126592869f04ae1b8a018c031009200ba40bc5850aa91926378864880132e2c0044811833a2036175840a9003122c2ba83f6864f0c9c3f947ff964a1a7c4e247f3867a186a240c7f309022f3a3f9ca8317a51fc601b802e816b02d4219820a8fdf2f3437b83ba8fdb17142e147958f2e1e545f1412b82de04aa0bcc2eb1799029e42f87d90521028e2f885c28103029c04040838146020a0b9c17302f2149a3f5cb8900111fa642f821482eb18043b8861f02ea08523f1c86110a91efe5ea8b8d0dee18020bbc2c302ed1e161e88ffa8edf258c32241778f7e1d3c230845d0ede1e1431b82af0566154c3fd8b2507ee1f8c17387e882df05dc0b785268fd32c945e6869f0ca61b8c27689c917aa1bb4301852717062e240ed87950ec11f8e592865317aa1fa45c6877f0fc5098e7f38ff884a339744788e5e8497094412582628fd3139c34f8bcd05ce2e343d947e786ca0d7c10147e581be00ac06d41e19c1a078470747e38dc61dc434b82148fc31d6427d477f8efe2f5228cc515188214623efc69f17aa2a5c37187d3947a1bb430147c19fae3f9a3dfc473179d1ef647982148ebf1d7c41547bb85c20c123dcce351c791ede3ec8859037e23723dacb4516822bf23d9c7d911b606fc42c47b182ae08fa3d7c5cf0b851e862ba877c8f3b39744798e5e8f23055c27c478f91b206ec4694009964200223c3c2df05de1d623c2cbcf08e611741b2835f0407080410181e88f07272464889ca8edb1db45ea47819d820cc4761477f8dde180c0be88d88eb3147c3ac477d8f7e181a3bdcb8d0dee15e40dd88d88eef23843bb412b89da185a04cc0990db6036a092cd8d1b16) (ReplayFast.packedGroup 6 0x15ee258857a80c710640318420853f1e0414f44cf8f02133a15ac781056919ee3c0867a84ff1e0413f429b8f020a6a176c78105d925b638a896c94f72f3c1f3846d0a0d29ae029802e94d32a4c371492b93ee24aa533c71312362442532c10701ea1a7c12b47c9955e1f22531c1550a4613e23dcce6b0b3616bc3dc4a61955e163a52cc48b157e132c27949c98d2e27223dbc7b718e21eca4e9c99713a5295e5ea89731472103252acf2713be3ca2398c73112862f32529c5cb0c7d29463f48268949f0bc43ed8290949b1f4c3994a498d2e218c42a488991122f4a523c005042929165d3888511d526164be89849483023c0724a3380e213ea4f8c6f30bf122264a5833a8cdf2f4c51c89f084e303b407a87f50f8e1f6c337426b84e209ac5f046e9802e00441a8464f8dd2193a443c887111207aa3e5c7cb11c6217c3054a3185e224e41bd473d89fe1cf2517cbcb058628b65e5810913091e0674482d71d0d097e3c0825f0ef2380a12fc25f1c351de67068e0f184e37ea337c66f0ef128ae310824187ce1d8a0d4c7990f3e085203dc23f00f609020b6c16d035207aa514c9750d3607aa513c6f70e6d0c665e5831903d10ce619c861a944b24644764a238e421c940f54a218d9e17ea50fcbd50c02325c31a4a1d8ca6116a50dcb0719022bf250cc629033a0ae2016cbcf08da0cbc0164a178ace12f42564a15859210f621e82b09427185c508c475179d095e12b88508dcb07e43724a0f92761c4c2fe4a0b85e20b9446c4a09974a097449d8a058e262442501cb250765280642f87cd105927ee329845e92ef25dc5ea49f9812a08fa4faca0117a927c64b4866c93d7229c3b6444381e6110a4eec4a90ff127662388be093af0b0c15749d19ff2156a3f7cbcd152e1fba221c5750885267672e82811cbd19e64ce899f077119d633c86751cba397c72a8c331c91272e161891f840a0ae224ec2130939231e390872504f51aae0a783bc8d53129448f430d861a1aaa179c30d0d510a7e14f82f285330a6470d478184be3872355c8c70d55106e4638fdc8607106c7bf8f9685ff0bfc3c083031e1d263e17f8f0a91930bfc784441b88362322185cf9b0615070632b81c0925b2e445ea42d785ae24b45e540e189ae0382163c015058d22be0838ab509520cc432248078e2622ba1b5c62905860674372432786d60f9419347eb93ca269a35fcbd30bc21afa3b9cc310ee51ae62ae848b100a144a353c6250d71198e4fe8662898f220c36886b686db2f2c237836c84fb003413e4323898e0c8a2d3c9d509c6277c3534495952a1faa1c7c38f179d102629f849487371b3c37a839a80d301a431241d38916074a1fec87d0b4d01a60348bd508120ff43f94801933e26740f547f38ca62a3423046b58ad215945f044458c4616e2213c71f082324e444786fc881b11145ea42cf9f320c2a0b4c69f10a101660cd8059005d04d616282bb17c101a6034899507fa102403483670c4a1172070c1eb04ae1f6c43d87c880d31024208843300c601a403383fd044e05a40708c3102690b1e36087f283a7147427d413588ba1f9c5e740e197aa089c1fe806700ba01a4031842708661044204840d02d2038411383fd00ce01a40318433082210240b489ca81c30b1c4f28b8d1336187c37a86f70c4a2f3422e846109262f345ea89750c12074c265827b1556275c21d86a30d6a09740708aab04f6132c4608135059e2f2a070c0e104b11ad61568807179e21dc03684f3164a150a0e9cbd512ea18242588bcd04ae200408282eb03a60ae41568c35111e24e436e8ba50d6a244411088c506d9200612b8b25131e2f3c2eb887706c62e94110880103d613cc34e806d13a21b8a163c2c70c4a316c2dc40e18cae1a1c07049d785e20bac592825713a71a7437149d185e20ab24c7cbcf164a0d8c4c749cb8e9e18924d6c7db0f91266e5ea89e5171a180a3eac9e50fa9263632b838c91271a1c47647c98f92181a1b0c3c50729012602487fe858f18942de404992ea01220b4c893058e224c3128361135a2f544f081690e3a0db20b4c98d02d22e34301498d97462f544f0827b134d0d86102899a858f2f2c38c871d040a2f544f0862506c231c430f82c7131a2e8c3ea498d896216e2163cbd518e218941218241131a0b1c0ac87fb0a62272c3fd8bd513c209ec4ba873303d60ee43be49cb896216e24e4c86310ad26ee5be86048fc318fc3f048ad82be04fc42d47d584f6269a3bec7d50ef90b3e45680df059e0afc16685750eb226de27a84fb02b2122c41349b18426028a4d6c2051359269e5b889a6935b0b0c12149a790fe24aa4cdc5b918b616f2449c99b14f2224c5e7499b97aa27845388ba30c5e08144cd44bd897a12fc0f4464797222e3432384b09347268c5e646838d0609622d3c6d10b4d268e02981049343123c233499b8b72316c2de498f8aea14324c6c2c10485195632a86a893173bf4782498987ba0f845f0498794f22f4a027c04f00b6090a4c2cbcb011e038a4c1cf83130323247ca841a92ff018c034824292fb017c03282428fd3218c3f4497b9276244208ac88d111607aa00fc021003e36346c58125022a2f2c4298bcc92f32dec30249718dee2f521f0cf2707c23ca21eecf291e4e0f745e7465b9e4e313479443098cb60c224b7c9fb17a91d9e546876692db)))) (q (q (ReplayFast.packedGroup 6 0xb1443a82950ff60bc40538bd5171a13fc5ea8b8d114e1db432981e1163e04fa27fc4f70f0e259c4ca8a8d09fe1db24b3c469179d21d65e6869f0fde2f5209fcb6d114e21b203dc967027e29e4240807b0a92152c2a38b270b0a1fec2618bd5052a102c32982f1171a295c053887502261db24b3c07b174a104243ac2f10fd2085434b88548943053c256441585ce0ab209fc2050a96151c09f82d7123a0aba09fc9670ff621d403d8bd513ca151429e85490a96151c2bb8581082a280452684f70a3e2c2c09f8bcf094104fe5ea8875157a01ec4b38a01149a1fec2a2853d027e14c40ac84f30b4904fe4b3887517aa2af403d8a01149a2ce40a78c19164e151c2a5853d0a8a2cc41a784f70a0227943fd83e70b2204fc4448447042e1b3c4b1827b167607aa250cb3f166e1284234813496772244303c7db0c0d2ce629e854500f6280452684f30b492cc60ac84f30b492c2e3988bd4949b01ec55e87fb13ca229c5b6886d07cd28063fd854b0a8e2c9c4ab82f11272102a4eec7fb162228024b3c5450a7a15242a58547102d252e5ea8a97149921d643a85470a960eba43acabd00f6151429e85490a8e21d45ea87fb13ca2c4450088a716da21b42e18b91143a1db243ac5cf16161eba3d3c46d120d10565d18995082901ee2a5807b0a8e0eba3b4c0d913b904fe3fd8617067628dc51d868916721da45868b130f4e04fc5f182f112820ab203dc20500f502de5ea8a3d10e901ee2a3854500f60fd42e785b880f72f5455e87fb0a8e14f42a28509114e2c44500834f0b0215dc4a587070a9201ec240898d072a209c3e38b310a92152c2a385e50b8e19b44b380b70dae2d4a598c5bf17222cec3b646d7911a2cc205bc2af098602dc09a45098b9e2c2c2df407b8ff62f545888a01114e0d3c25280970db61b5c10a8bcf14ae19bc3298a87152a17945bb8b7b0b7e179c284807b16a914261e9850896ab276422f4b5389521fe63fc81ea9677194c58f494b840a252c2a58547075d252e2a2853d0a8e252c2e785bf0a0213ea4a5cabd0ff62c445008b3914f215142a38bd513c20d3c546870714ae252c2524b3990c61a24414486f9bf621ba59acb6d15562e945af8b8d17a911a6244846908bd13fe27f873896672f344a1869f0fdd202e2408a7908b91f2640587db0f912cc637a8a20965f0bac2c6486f84a621ba596c34f0dae1292590c71b11160d0c5904b2b8d3a0962594c9e10ed92c86445888d0952045426b8660963f120453c845e85b70b6c15c466192ce19823ddc43f0bb21eea0a5c209029521be2f5844e8e17278438546498d9e1922436c66f11111a46436886f042906ee0df81ba8cc7259c33146839cba0a0472f415f8d22097434181ea8297052c256413f827e057c42a470787ce1c1a4b6cba3132a25b23f6c5e90fd92af655e8547045d2c5634e8850943b2a3450e4b0b8a0213ea579c9d504292bae16f8be08f770f3420f87ba8cd319a420f40c3818627645f080b708bd2b062e285e90b7d2afe2e285c917c12af629e854515d6055c55e8af3052a23045d28abf16be2e345ea4abf92122bca55ec5e516da13ca171cabd1a9e0b8a152cac1054918c655f863084ab353c55e82548d1b2afc3464431957e10c22a8cd4f157a154224fcd4f157a127a129cd4f04a514ce6a78abd0a6523366a78abd11990bf66a78abd05f9092e6a7824a889f2af42274315957a353c18a4673957a19ca005cabd001638c472343cd95820f3220fcac1083d2c1e55f8f4696072af47174afb957a38b257bcabf1e912bce48e8aeb174a223c5794af5952e0122579c80f12722442385c9950e1513f60ab85cf09f9112e22585fc95db24e44078bd515f2244438b88c50fb6095c34b89ab135e0d3c2064aeb8a8a14f40ab85cf09fa15142a38501040a16fa574c71309a21da2572c48f08b50d864ec83608eaf238c3ab4ae3829a12b201bc03714d52b860ab85cf09e52b7e54b87fe8e1729e45d4871f0829134e5d4871f12210bb65e68713152e1c2c269429b957a2afc6a7829b0c622b141764add84e6392256dce691c6a153256ccb6d012a2f4a56ac69f09461b8a569c69f164a21522ccc599053d2b4649d8acf90f21b52566c313071d05762518a68828b05740a284ac95972f3c2b6838a958b3c4432d4ac1a08624b48224abf9e7a2afc79e8bd513d23cfa55fcbd307d63cfa2cdce570b3501465e684a700a21224249875885030a14140820a957b388c1038e24957317341f385b8956711cc22e4ab181da1a7454c4883910616da27bc4fb183213da4cbc94d1fd526464c8899703d50a8623f82a095531fec1f14aa78b3a133a552c32f0b9a13ea551c71d132e1fe2550c2e70e1d1e4625b85cf0f212a7e247845e953b18943b14a9b83d623d43224a9989521e0a4b2c3f508b520de4fa89f713ca259423142ab9a9e0aac41b4a8b91923c7a3c8c55f0f212a26237846093af025c11f488398b216f2429c881110607aa155c2ab0496214c6bc4815812e025430e43e3960a325458143cf87c60f3a1dec2d711f60aba1c8c62513ad068636083bc833320543034195833206841a8418f832a063c1a8422f85820814132411982320f6c117402b8056011c1c849d988d22762542cf2709c63ca2541c29f1cce39ea2d3cf270b4e3ca24c0c2050c4a0aba3c0c9811fad) (q (ReplayFast.packedGroup 6 0x1e7444d843896bb11cc22e4b5b8b9e08142dc4ab192ea2b7a547c6f70c051ce61908ab08d2f24e44078b5a8bff2a3c5c789450bfd0bd61608203055d099e17a826682c71ce434b816288a3180c648845096b7246c26949f18ace2cea37cc93910f221aa270cbcd0d3e2a5c37c873109c2288a2e1c1ff0b8520262d7859889471a7c25146f9927e202437c8a2313e10c2e7c1830a84a3094429b415d979a24fc549815c96b3263c78f486b8fb2238c4354b5798e223720b1c16310ad277e34b89df0f050c1643c875711510b86170830483db3bf45e7887d160e3c9c79481ed0b4521ae46e8c710e1921a6434886b17c509665e686f7152e04bc12c4b55992202da383c6d90dde18ea1fdc70718b60fea5a9cc5b0b712cfe1ac89a08d8f1b1c1a94661955a198259dc2c9030e11da581c24b060d03a607480e495f73cd44b64af787ce2ac6236845c936b0fc41f98ae086bb0d441ae43fb87ce0fea12bc993095226d412b4a6780aa1cc2522c03f08e6036a121c5d3012a090a50bcbcd03521d5c34a852687df179c1f747c3955e222c3e187d703311fbe43c8a668f8f2f3434f89430fdd160e0c385828a8338d471e85410f8d283e7b98f868e0312c42e78954831338d424f8aa715ba06222e3cb8f0e010f562f385c70b7509ae13583db07a92226091811311111b5e38b86d693df28fc21145f7896217da21cc4391c190dce4ae837284af1f6c12b45c1971a170218fc323063e07a2495c3510b1519e65d18679125526de349885482bf1c6c06c815e878329e41e046ab802e004c50b41a18432004c0d04391840a0e42138c107112209c233dc4b504021aaa17fc67b05fd09fe13f82fe8cfb19ec33e43cd84fe19f217ac3cd05e90b861e682e08d1b2bdc346496d95ee3d6a14cc2991605097e12f8b02856b3a0415a48af9c322bea400c56b136d1c9e400872689730b5c25c487b93da25b2330c9e30cc11da6076876885430a845e747c981b22ac23bec72914891b465078bcc8887036422142c780220b1a307c0f9115d062e257818b0abe205a1b5c1f906d515c64f786d085b3183c16c42d38ae20b4a259c87b0f910ef610383bc864f1fd43be41c182b207020b6c4b3064d04ee09d816c95130f9c5444b39842617d2575c20d011208fa092cd8d1b162bac09248cd87ce11bc3a746d38dee1b4a30dc5cf0b710cde19b861a806f0d9401b41fd811a07f2267c93b0e6d02160508084831323342674037831200da59bc93908eb21e448843c188ea0f0458f4b359cce1662231c3e708c50f561ea849a8387070c5f1429f87ce0a4a12ac255053d2cce10982e70b192cc62e784bd0b712a860fc8aa08f63173c3d84ac7889e1502262c35909891eee17382130e1d10be332842f0f75177656385dc960f3ccc5834b2f979600fc16480dc8beb25742fa4b218e562002585c5af1ccd118e236846295e721dc3f8437192860dc2576cd8d0236362a2b5c4fb182a13d216cc56b0b920b6223bc2eb05710b6623b82d90c7d288651081ea95d700140d44ae192ba0aba2cec99510650f6620d8fea857b0af415c41ed93aa0f6426781ed12ca1672532c4bd0a5523e67938f2914aa2bca32dcb070cb623e23e3c7c704e6399a1b8c7db14c900ce1b8803295b72ad41dc864904f52b2673f82b485a7183c23882d2957b2f3c01f80d094b3385c57d48339602328457e44398872383a27ec56d09f91b46368883290fb3cc458343d587aa09aa104c209041a07a2419c87d106529362278e3e940329645804967927e05a24b2c44f0a991766217841f8bb2107a4adcf071e3521d67988b071ead1a46341800503e107b67068e0f03da089c34847c79c7e39244ad8e5115b51d9e73d829e8ebb113c71f8e50810b02143044361979e0d641b042d385a6294a39dc4bd0f5d18c62e781570ada12f427945338a66133a2fbc56d15c10a96356894d0eba0a922eecac9088d160e1608205165d152e49c80a68a93217c3e6882a8a8f2e9455586ca8a8b27543b34259944607ac34d8258805f00d401742d585aa1214529453d858617da284cb7d16f22f8a27fc1eb098f1bcc26343ef8b8e16fa11ec5a30c6104fe43d887d03d503465e784730719032622f8437142501d61568075055d031663d8854818305640ad407b827e01ec2a2853d0a8e034438d871717aa03041fa8343081e140427b87db1642135c3e381988183151c03d813f01a21c7c3898bcd0e2e2af4402871b0a960ebc5938909121e030458884d713ba2c242c2899315d9030610285470a96151429e854909ee173c06085bf019203145e78469026a13fc575858c81a3152c2a3813f040a0abc20580d10a8a15245ea8583047a0fd44f089650b7212242e38577026908f62a5854700f6102c1788abd0b0620443fd8b27027e255c5ea8205055e0b1415d80d1075e151429e85490aee142458888a7047a17942df8b910bce1db409a8a8d12cd08f64538bd5047a29e4546886d0eda174c5c885be847b2f54453870710da12045408b1f179e0e5432980c30eda08f45c783ee8b072f5459943ef94fe1cec1f7413f80f6151429e85490a96151c2bb8581027e1c7c3898bcd179e0a54234888f166a13dc28f813509fe1e1c15c8204827f04fc10244ff8bba184c5e7413f8a96151c20582f1157a16142c185450a7a152459382af05ae) (ReplayFast.packedGroup 6 0x12c44d843a5952e0e9427f4727964a2654580435b86b6208a097c0f3179a250c3938a91025d1676592859c9083250c37b884096af39547354b0f95da1a42585c4d715b91f2e3ec87ca95c72a343b64a9b963624bc5f14169964a05a2544c92f1221273e588840489a7247426941498292273a309cbcd12761bdc309468b974a1a2a3a4c6f71522073a269c80509a51d163a48745094929f649d86f70f1d28562f288be936b2c4434389b48c0b2e9c587892114fa2d9c30248318fa220c20aec69f02b925c613d8afc9047157441146bd979e11fc01f86bc80f7157403d8554917f24b45c685be8e9b27944f4861a83bf00f40ef46d1979a194c4b886d08a5f053c45f40cf819e14a429788ee8c0f1d3430349ad829e005c10485cf00c123765e68a9705512356311822e840f237410388d492f705640ab83a88fc712c43ac84f88faf0f9c35d475f93ca1f8c5e947078eae0d3c38382148e572f3437b8a9112761ca42fe4703979a1a7c54b89430dee149a338c2050ce118fe447897a8bb71e2c2ed838e859b0b3431f46cb89ae1b2a304c7db12721d5c46d455f83222852228cbd512e6287a214c45117a90dde5928a4886eb1fec3f4875e85630bc449c82b086d32f541a7897313c20f7a19ac21915c5096e311819304b6188c0c982170e4a1cb438d8bcd1796090454483750fad096e12d87210e561c5c5e68bcb04822a241ba83770fad096e12d871f17622f3a12dc25b066a188c5ea8909121a243c5e5836903d625d421485d7179d10a61208703132a0cc454d43698c0e26b40ac89f886af24b45c6835684b7096c38f8bb1179d096e5e582c904b50cd6102833517961c6c38b83e70c4609ec214433586d20cd4164871f04b50da619a872b0e5a135a19acbb1179d096e2e6855f179e11fc01f832f04b60da419a432d84e207aa0c5c09516150286314818b06c62f3a043c0870142182218dc31b0659235e1b188d696ab0d8c5594b538ace16f2593c61d0cda025c06d41618be212c40b04aa992ba15ca097c6f7025d29165ea86ef147a2e344f28b551335284e0d481308cc3264c33045bd96a616f2504c4b1065b082c253832c936b1b84413491f8d461fc2361c2c1123d16665e783630b310da65e783690d85206601881e89013298c61e8baa871b284c198838c82472f4c0898123069e279430e4407979a1c5454884068eab1a8c34f875501f90a6614c8e0d04be09846f48c251c1d10d65e98bd5147e10d20fac86703e9069e3fe81a684ab202412a42f786b20bda3d0c88f141107fe0ff88188b8713042e1431581ea1e8217ec2fd062910ee17e843a8f9f04a43e749b398a626d212bc9b304ad17064fb85c082bf03cc0af4699910a1a62479cb2515511bf638986fc91132de45e542a985522f323f7ca4517951a5e43c86968d5724ec3f745b7824e22222cac00f0d5510b6593859486af10b42db400186ae000246dcb5711b514b62968bcc850323cc14046d793ce1b5a263c9e7098d068600781a0976318841b18af684b309640f5450d8ff614325c8c04101b5177e16285de840f081c5c88b470b6d22b64568214975f2ddc5bd8be292830b5c48e82b28d332e94403456b92821252196c32d0ad5170e31085f10b8513665e686990e4a136235fcbd3065e1afa50bc091094e13da471c8e3142d1f5e5e5836d0586080c07782b88f431f5c3d04b6b8dde287a2fcc5f902221e22453c8a103d10cf648e87f7114d000619e800093f30b0c2e9820513f12c2e10285d300dd2bfe3138ba30b71059e2f8816686732e445c685b684a32dac1288aa6863b0c7419c465d84160cac1c145398cba14e24a4cbcb0076042c06e443b862a1d9a1efcbd5151a1032137c949087509b654683a484d709b4137826b07ae0f7c105425b829a096a031c063016524c649889410afd1ee671e8e570f710dce164837280bf291402f8b78862b0aac29f8e0314b238fc18a8b0b04a92b765888afe951f173c25885b892f324ec3bd4809893e2022481c089120523de5ea8a91151d16665e7846d11ed088e1188223055d15063118708889f29dc4bc4255855614fc7018a59060e113c2a08e35093e095456e8598975b2f543c7876a88eb1ca423a4bab82aa148c27a46fd927e1bf2481c15712052e5e4ba8114946728cc279442b8856108a5c8cb9117a9116e1a8845a88eb24ec23a4b958e522b42309ca910755177e2ef8612940b24ec4478a0485a32f2c1688a448c1b10c434742d58c1a0b5217bc47306a2268216ec2f705b90eae39b83aa972724643e8882c97171b641824b89925e15fa52ac2090c351b4e08a86d28f033e0c3c082629097212c0f5452d8a5a31d42934a05923a281246bc19d0c5215521fec72b07f9098e7f183d104c513fe1a184fe8caf13041f7464d91aa322446b40438cae010a106c20d0c9920ae2f685e7097515860a8814110550b562b082d4855324ec15449d58c46275222dc48f08b527560ce82eb13951a2e55589368d033c4434586811e4e3ca452a8f1f13aa23240f88a479cce0ad2140c8f1148e0a025c2c4cb15f91f3e08b87cf06092e06486890f15f909665e6893b04b12de601f847301b92dd637b88d8969f2e943ea4b49969e2d2457e4b739e6a1a32165c2cb0c7d062655385af03112dae0c485510b5e2a9a500ca0115f92d9610d870e8873))) (q (ReplayFast.packedGroup 6 0xfae48c87d1162220f20a1ca27179904f65e7803f08fe0cbc35e8c43159504e609c813d17a22f2c0a18b3b1799050e34a813982862f2c09c8b3b1799050e48c8b110fa220f209ccbcb0272246458887d1107904e65e98bd5179e1734258847f0d7a050c6348beb10f224ec37b88bf0dd629f410a8973039e18d41f58465084104de09c8137122130365d28aab0fd513fe33084fe832b12c40ca8c0895e72bcc3604c0b869e10a2604c5850aba1552480c35103091ce625887388b47168c7ab43c9979e0d641e48bc8907b20f4480473987ce17344d84017802e005443b873882eb123c0ba46c986be1b222e0cb6f0b810b762f6849305b9301e58887d10b1e298455686e092db2f4c23f808b18091a6e782896c89ff1a6c27f47819eda1e02526c4b7179e15741b185a09097293456346e18dc2212a4b6c9f112d92c6e58d8b0d160110865e9832f0b9a1082602cbd3065e173420c496f927a24bc284495992b225ba601c4cb1026153c57e4c01894e22ba421cdfb0ce6094c4214bff893e2d7a59fc3e708da2cfa5fec2731505193e32787e897f717b42f38be08eb702543ad40e381c62f3a5abcb571c6a1ee2104c20907f52fe63128bec8a971fdc2a5429b860e25945538f11047a169c14d4817833a205a2d0cbcf17a6173423685a097ef3c1c2ab45ef8bde2f525b9cbcd15221ca4513c93b144d2b161b18b5c950b2a145e7468d96e62b143464bf5979e082c1898bc988e62f22150c32f06ca0a825f9c1e90dbe053c2c34bf18bd62c0c4b2496d95f625b4562cac51e350b5e16b8919055d210e2f58a4c8c9b2364421864c94b309ec36e48af895e13da127cbd3049e12923bcc359179d0aae1558a59115e1de4183464b8ca6192c629845e97df2f5437b8b0697db0bac1564235846a08ec06d46e591760b0c3724793979a036c07287130f26112a5f5c62506ca0d440c245ef951a05222f4c5e90bde0f125e8c80514492f2601d838e978f24945f14bb9958e2a0c3b3841d84e609d2054c41d0fca02a25d9cbd316fe18722acc5590269178e2f187e8960f2f5454b8a1e94270c1c4b242759c92259206bc275071103565e680d701aa284a27ac4f9187a13d24c7ce51148d05765e6872902b9092e1258a59115e1de4581467397be2e2213fc67304fd25b679b896c8d1b3cdc346467f931e19fa4f8c98f1e412326464867e856b39a415a47679cd21d9a14cc2991c81221e14c8e4280170a64005425f84be39022a6c25f1c85102612f800a85c70b8c2a642ab8556102229fc2ab0a7d092e1258408900f221c40349cf8e2a2eca4dac0d91369184e3098bd4923f04fc58348818c4a2f1a304c365123d0bf6440860884ab0bf412a4427974e109a0b8c17117a927164e28bd48ebf0d645e8474982ca2ee2297c74917a907ee0fd852e8da3123c36844bf9556273a19ac4bf06690da60948368862b27dc3af41ff820e0c520c2c4b103fd057e076815e828706140a1464f93ce193a225c44b179918ee377863a8c9327cc32446f180222f2235bc6f1111a1ada4d6c00f135905760ae8bcc918f2f9c3128b3b13e20fc43b9463f974a231c31f472f93fe1cba13fc67504fd2eee1f288b295c30b245dd427f95c209fa261c36309852fa6407859c8fff25d43ff44439332110a5f3c03503362f961b28a6a97bf092c29f4bdd97a60c8435f4bdb89ae163a5eccba51556163a221c69b08852d5e72485af16ad2e565d48b94880f0e143c98406900f09ec583449190f224fc38984910c4e201a248c45f09222f5251ecbd307ce1afa24fc9e517a90c661b28318828705940a14189893e062218cc46f06be00fc18c43ff87fe2f52231c385125a10a20fec3e903f905c651e8171085105d61ac8462816b02d420b4149829205d22d0cbcf17a60cbc1f3806284df03fc329826e8a73005400682091205126e00f8aed0b4214da039c073092d107e29c841e8043008400c82c30936023c0fc85d4899f2f3451184ce9513010401f8826938b1bdc5488600930f08142dd491390f2244c54441498292271231dc6d911ca28f431d465b8cb621f24b7c99512de0f9c4c38a7097af1c7c156429380260034190829295d3246c36d8ae8960f07ac3e286068b4721f45838ac50b452f4623989a08d7f2f4c23f86be9793005419286308c932254324445397a60234229446588ca2f522aac3630c42155244fcbcb012a11fc161889e9393292463d89c8978f123c1f38466978b0b8431682668b4f36346c5801f0f4a169a5e1cb1104d116e61fa89e50b712f06195820a977f061c4064b75971a2dd254fc47306b22a7a15bc187056d2ef65558512948318a44084109821229025ddc19308792e266fd85eb16f12b863dc8ac894230b04570492191b624f45c447778eee28442e342bd85be0af22c0c5770b022f82437c86f0a99214e72485328dff214c37f4917922e24845f14bb98fba24e44284bb78d0e22aa342c5cf096216fa33fc67f0d0a2b1478f4bb58fb61b4a183c2ab060d1bee34f89430df52ece34f89431526265437dc6fb0dc52eae37b8a970f1124ae19886388f9f246c36d8b7f0f9d0e9626384a9074900de01b892a92d727844b54b799c0629625b3cbcf164f21dc239845c88b7188c22d4a11927a1dda223c44714222c9a504c021004600742e68a088bb7037405285da9047) (q (ReplayFast.packedGroup 6 0xdc5e98bcf065e01645ea83f913ee173427d852114660d1c5c682eb08fe22140858a170706105c20c805d089a0402085cbcd05d62f54001804d021604144b983850eae1932219c2d505c10fe63128bd30962081455c43499fae0d22048cbd3012210cc1fc42a58d1e1dd432a82a488970bb47fd82e10cca0b521a4cfd306921e1433282d505c210fc1e8835a88373f5c1a444099dfa23221f5c9750f7d0c0e7c1830286d3106c7f6435b929a1aba1a4c94d1fd90d067b886a4866b102433b4319881219d2005c00b0ce90bb681886b285bb40c433542d5a06219a2143c0970bf509be38f895884bb0c645e540f381e626d2112c87f0b81087e30c82dc84131d6c5e941fb97922f3a097c0d901da04ba07ac0f5020e181a0ecc4af06b5075638d880283330f943644195896a07ea0b2c18d0669057e090836882b726640af40f197a6227c078408187d20202087cba517aa23043978acf1332043a09cc4af024f161446b410f909a200a078c67b17b9016631280f107e20fcc37280588183000c32e88b909160302078c18500b32f3c0938bd501e2016408788c7024d043e087862508e604e454b86f7127621e4496834914fa114417688e3165d049e0938bce828708143424139840a1a12093c139024e2f5402c80f1021e1894239814307e21a145ea86f71276159c01a8225043e1e4a0a1c45d11060d941af85668273049c5ea805901e2201449d8879125a29f439a8a9712321bdc49d8b0708a225d410a8151099e05043e2882e824f03c4312805917aa043c093413792761c4c3c6410f900a24645d2863f0fd5042e5e6810b009a09ba078c059179a2f3c078810f0c4a049e5f380cb0cf60d42087cbd50dae246443c8ba50fd62d3c363884d026d04362e782eb17ce08144e585bd032e0d42078c625006e2f345e78805123228bc25885cf101211cc5f382c30cf60d4c4a488770cba129c0448c3d06822002071c3651349032e1028a8e80b32f3c312810d029e068201bc62500b22f3c01f8473006e032c5ea870b01c624ec37b8713118e0b240a180950f25038e0658bd5006e1c2c02c8bcf118e2f32068c23b01c500de5e780d100b2032c5ea8661059211cc01f87ef111200dc24c8235044a18945ea8a97019630343308139028616f40678a2313d21e643cf87c314ae085201bc93b00b20b244448bd5152e1bdc08880f10c4a04e43c487291446088401b40d180b2160c5e640cb819603445d48be881a3189402c86a7179e2f540658bd307ce11bc02c887908c21d8c329835f06ca03440878bcf118e0162087cbcd12761bdc087868b171a263c0ea89ff13fa236409c825d11ce238406783eb165e1e8c458410f979e2f4c1f3876306ca0d7c10440d197a60f9c2f28b6f16a5033e5e686f70a59016631280cb0c8a20140678a250082043c1f983f10ef2016445d81e902ca165427784eb01a1043e3a78473179d033e25880cb17aa033c08781270dae301a093c625021e049c4028a25008211bc04a82c30b25049e5e7891916221f44402815b144a2f542398b7f008208d414385b9024e0c144b48a391765049e02082c30131043e31280cb17a60f9c5ec8708819f21e458889190fa220140ad8bd50c5e043c5bf8661032a131c54b86f7019e1b6c44986e111520c1426b81d90331033e49d8bd50dee2a5c48c8b110fa220140ad8b7f024e198451280410272033c5118bcf0bf211cc4244195979e2f345f3862f175206520ecc8b708a1033e54b8aaf0f8608544b4897315ae07640678c93138d06560658bd905aa0d7c33d819485ab19ec1a9419586a22952087c62f01962f4c1f38bd90e1104365e983e712da2c9a067ca971399032e1b5862101962f3422581430e522f3c2398363032a1172065c5830fa224642c282dd08ea2dfc3158bd5179e11cc1b1880516222e4c544815b104e049c27489190fa22dfc0938bcf06c611cc260887913c22a342278369042a1d5c182822d0f9e06dc439892105aa212414b840d021e043406780cb12ee20ac28d44e9958a192c4f48a570fd111d64ea8bd308972f34315844b06c62f3a225c919100a11d4515414397a62dfc5e6893b17aa1bdc54b88dd0286112c09c87470e961d443e78ae9069e13a2315c62b179d049e0938b8a8c572ea43158ac5032919164078ba916222e4c41f883907c620cc5568aaf133e2c8437f44018dea18020eaca970e261004442891b12f22e3437b893b0f421cd43c689fd156a25d44c98215146a0754322411b979a013408d81048e5f2304397827a931f24f424a478d8d2a1e345d5494f9c9216bc4c748039006253a46bc55d11ad14a62948be089d325a427447a99b1a1ea46c54145899205124d4c80f164a20ca41ec35f107904a62e781290cb9269600b8208907b00fc2b6832501a11ce631287388d8f201446086c68dd7203c59b46c7956e09ec254894e8cb73c1c78d865a8d7b173c40441298b9e298a08bce5f11e23972089c113022e23e200dc127025223e200cc01900362a1231acefd0d3513fe05883008273081409c4287844a087c14343eb974a2ef2152c2cf20620a9209cc13912321f44588883c82732f2c5e7813907d618d401f84730d462f5427f82210d8e1b1443b463597962f3459d89190fa22c4441e4421934a26a441943eb87d62f2c2108b3b179910863948ba915a1) (ReplayFast.packedGroup 6 0x38d443e81ed0032044c348429384a62a0c132c7a9161d09462ae801f15da2f0460041e1805a07845e5823d8ff62c944e4899517462a8c4f68bd502be29145c685ff0736085413d80a7161224cc5898b0d0afe0f7c2148975117a0c9c0f542398b5a1a845078655059e083e7e983d106b63f8c4cb8ffb1ec608e20f0cbcb03c21f1c5ea41e197aa2c940168bcb03c218a4132820483c3078422183710c922a5c25487ff03d507866bc802d0b5a17ac7c78fd31ac214fc71a825f089e39cc13f87b9159210240048f4d08623c4471e8dfb1bd20c1c5dc86350d4219545e78efd1e0a3c6c0dd8f57141e0b3c1e88fd31fc61ab44cb8f6307a23fec7f186291f1e3f4c7398f6d13063f5c13182050ab610fc5e2841f061218cc0be8415041e06140d2835083773c4411e40098012078455581ba83c30784312423d8cb621f42d3818883c300240168bcb03c229e44f6899517462c945518a1b04f61c645388a8d17a907f63aa83ac83c300240fe8bcf0ff62c940f041fd97961f1c5ea41e188da0cbc2f0820514f612c41f383f70d76162c24581d30bda179c24481350fc20b7c159417d9ac20c1c7248e3512ca3c445e5829b022e1e7447c823d02430944090847480132f545e587c7179e2f540168bcb00d20c5c5e5802d179e01a45ea89e50c520d8c0f0846d109e07f417a829307ca22cc20582f102fa002218bc39b04e20c5c4c8866280d311b41b186290bc21574257832f00f6241c0d281a300d2024c190842281c7038c57b43bd8c4a2bda0f6cf111dfa113c71e8e5115063c1478d8dfb10fa07b42d3825287671f345e1402d805a2f4c102862507f506ee3128b2514f61432016c1bb005a0e5200dc65b10fa2a9c089801b03e10ec66fd8d611bd20c1c2f58e3512ca2f545e58499024209446bc871512861e321cacb25155626545d18b1107650cb658887fb16090bd623683630c52064c261884f08160f9407b87f105e906ee1968b25005a2c443fd8aab160a18bc2868367179e2f4c57b417d97aa264c4cc87fb164a09c44e483b9171a12a437a8401039e10a44b089ab02fa06ec10a433395aa2f320fec1f90c5210540fe8bbb08b90cb65e78bd31761052625486fa80132f545c68b2515562c443fd8a0306ee00243b880a7173208540a486ef0efe25d421483b9077a292c52183d3176d0c5e551832c816b1a741dc40b38a6e0b8a016c02d0c4a115a016cbcf005a0ec45e9402d862e00b444c8897016a2f2c5e780bb13222f2c3fb891d17a612bc46881590a62157419785e108da0d8c4c6882f10be0e54059822717aa08545928544816b2f4c5e783b1062e00b45e580bb062e00b43fb8bcb123a2f4c5e7832f08da17842ae8363095e161c4c6880902b2053c4bd882f10be0d8c2ae846d065e18a421b833317aa194c10b83bf15ce25d405a43b18bc213c20b5c69d03a902ee3fb88971132323448485890ed209ea05ac3cf072900b605d8b2517a62f3c19783170bc22f2c3fd83b1132a2e8c55183f704ee28045c2848b16862d3413d8155029e13ec10e816b08da21dc01680b3012602d421443b18c4a2f3c5e9831701760cbc23683e90ff62c9444a889109520fdc2458895112212a43fd8b2517aa22446458459042e0d941dc83b103c225d43008149117a029a22cc01717e502ee3148bcf01762f2a132c2c104c90c5e312831708af08145e985e107ce16f21d3c4b707ce150207ac7fb164a24e420887171182162420280f50fb60e9a18bc3170c49114e5e9846d08ae1164087442787ce061218bc317164a1fec5e98bcf065e178423683e9084e26545d183f714022e14245814f10ee1682213cbd3065e11b41f487fb164a109c1b3836506be0fdc2458bf2884f2f4c14f43e997a60fa42294317862e170c5e94317979e15745e9832f0bc22f2c25a84270fee152c49c831706c611b44fa8bd5164a07845c689c90efe08544b9861f08ca105c2578093016512d65e58bcf017715745e9832f06c6177c2368bd50f8e0e545e9802d0bc212bc457853b00c6024c1f483e5082e22cc05d878708151266553847503e214bc6bc44759c6a2a9c587818888a3189406544399c92394454184391771113e29f8b8885430a845e7444b95562b72219c71912d510be38e896a88032f545c684008833400c22542cd8b920b32181cb9b06050a0e141821487f3400c33243699fae197c1b48ffd07f10ff649a894717c50b762ad82dc87f3274416ec2dd08650e0e592850c86ab2f544f08be30afe2e1c47b410b9fc63d8c31a8775059e0c347ab8f6d02150d26178895283cf079c2cf430394ee24a44dd4297859e18d43ba42398f0210ba0cec98b0d19042e4c183d907a2042a087cb110916018a086c6330605042e356844a806f00dc33840599fa60d2201bc03709620162078c93d0b8d01660ce8c09179d00de02c8b9501e201645ea8bcd0e1600dc5178bce806f03c402c8bd507fa2ea401b872d0faa2f3c5e6810b08ae0432085c0f100b22f541fe8ba9006e1cb43ea8625019500de5e68bd501e201645e78879006e2784258899517522a344028b1b12321b545388913127a29cc53b857f06aa1ddc4b78b870c8614942e7847309ea056445482c3101208e414b84ab06562002078c3f900b21df4078873917a503c6258805907f22e9c5e7810b0d72043c078410b979a))))) (q (q (q (ReplayFast.packedGroup 6 0x37a42f580b50ff60c1c5dc8b59033a027c4e789e11af23d8c0af868f03e21c041fd84b11c923d3445f863507621dd432d82f31eae3db41858efd00b20a6c086409f9e22358429f8e3504be113c3dc80191ce62b2471e8dfb00122f5401e8de9060e17ac5dc8b5904fe10240ce9003005a16b47e982051f1e3d8c1fd83d11e9a18d47f182a4807b08143788a1107e6032a00ccbcf031e00b45e58bd50dae00643138621135229842544019807a152c0c78bcb067a2f543e3802d00121c2c08e8d610a7e38d412f844f0f720c6401e85eb1bf637a41838e3d158e070c17f818f17aa00245e587c7005a1c2c0718f4d0dae05246bc8f8f067a16b48018efd003209545768691166a04644b24019881210c47b1868f1e2238d40858f050cb63c6c43e80190b4e1c0404f411d86c61304071834f1796081423486570b9e157406586850e9a22fc1f883f30bda1db445986530aaa01ec58f857709de129409a89d682331c04724409f8d22214a01ec00917962f54016870b05a600f41b18563098218843e382050cae064c23482bd013b16042aa403d8c4a12c40048bcb17aa1f1c01686d7029235e41318265040a063c385880f01c6358472482d3127237ec01e82531b1a362c3d4854b0f5a04743d5811f0f4a08542e786850e9a22fc5fd876d0cde08cc54a8bae807b002410283d5058238d46b0844f1c7a39441698b2517961f1c01685cf02ae15b454786850e9a1ec445f806107e20fcc2f68097013a257404f8957062209e459a80b50d2207c41a7801d007a25cc4b4833f0c7210d40e28481023207ba13cc5eb12c909960048bcb17aa1f1c016870b04c61b5c0a48d791c9209940718f4d1ac214fc71a825f089e1ee418c8efd0cfa38f4728868108620b4c7c790030b5a3c447828f1b0c6a1a8410282c1021621f42e781570d0a19447938f2907ba0f8403084e304f22fea132ce351ac2113c71e8e510a7e097c3dc8bcb148e0ad4132886e84c700243804149901e2c943898a9706e20522128c2c10be9063e0c78bce83db27243b6418f979600b40048bd503da18847b187c7096e16b42e78fd31e2238d46b0844f1c7a14fc12f87b9063237ec3858f8f17620f441ce88091e9a39241288e511fc6098c00481ed0c4212dc2ae85cf0f2208140c742639bd217ac2a580b5060e070c452896505fe1024218868f0caa1ab411c86350eea0b3c4cb8ffb05ba098c7eb89831eda3d5c43e8f1b1dfa3c1211cce35166a09540f88d79040a25cc45f8bee831f16fc2de8501031e15520f6cbcf0c4a38d46b0844f1c7a00245e58bd5005a1c2c3808e491ca2173c258880907a23d8c3e38f8f200616b47e98f110a7e097c3dc83191bf6038c7a68fe303ba37a42f5854b060e22940e182ff081210c41528afb1dfa2a2a0eec6f10962173c065898707e612c42e7815705a613d4282895d02ca1b0c43b84690f0d070e523841d0569065633782148227272410a40fd9bd217ac50940578cb63d5a004c0b51796002402b8ba51182104202bcbcb02262f2c0048ba5101e28145e58009111e24e45d2880f164a00b402b8bd5148a279436b8b8d0ad61edc10a873316be0d3c4b9833f16c62da4214838501fa264c3b740fd950e24e44078b25032a1a8c34e89af01fa07ac58487db149e07740e188da832b24e44078b2510a221543ed8a99118a078c48b891082271f1c5ea4057911e24e45d2880f03f20b9c5ea8a4513ca2e3425885cf0c4a17c42a580f5069e08540ca842912e60cfc2c88385119e015c07e4009801202d659287fb139100260048bcd005a2f2c324823880130a4c0f6862f179600b455082c1164a044c5b6800917aa27943378661040a0abc387881305e2291410a87b7016a139a149c29302262aac5928bcb005a2db400482710ff6143425489f317aa2e3433786f5085229141a787e907650a4e46a81ed05260a5417887fb06ed0a56316840b10262bbc4e44293801200b45ea8bcb02262db45e78363052a19bc5c681ed0c5a0a4c58f8a450ca61ccc3f487cd05ea0bc43fd80a685eb102c4098bc285272db414a866f171a16dc43687e90ff609a63e687d9014e09a44a2893316322c5c2bf84290bba22d430541ed82262aac0898271005a2db45ea89e5171a2d7c44a8aab09522c4450141e195560cb20cac1a30329044e08986248377265417a4113979600b40f081bb02262c944a1864906e212a40f64239964a0dc4254894317aa291457a41ed964a1fec569881b07ed044e0dd8e731c6a35842278e3d1bf62f2c5e68d79154239247288293037607b40f08d6100123d34016853f1c6a097c22787b91ce62b2431a8f11179a2a847248f8f20063f4c13f840908622f3c77e8f051e36044c7ab823885270a4c21c41bb83da3e3c0f08b252006358429f8e3504be113c739827f0f722b2420480091e9a10c40168e3d1bf637a42f587fb060e2ee431a81bb1e223bf47828f1b179e3f4c2e784b117aa3d8c40485ad06821dd432a82cf041e3d5c43e894312ae22920ddcf1103c23bf471a8d61089e38f42f58e731bf637a41838bb91e0a3c6c0048f4d0a7e097c3dc8ac90c6a2f3c0f68f8f20063f4c13f8409086200b45e68d7903763d5c11cc23917a90bd6546839b085e09ea0f6c1e1005a27b45e58995174629e45928aa3143609ec38c8a71151a2f52089cd79179a) (ReplayFast.packedGroup 6 0xaec1628050800f13dc28f867b179a0d442c8845d0bda140c4ec852b000e07a42bf808508c604a4026802b020901761be857e805b12c45e98bcf08da00f419785e1003619ec43b802d179e2f2c00f80590d722304208402d805a018c0498321082e019c02e89a280b32e9400fcbcd0036007c160847c803f18940348bcd1dfa2f3c00d880d003e006c5e68a4100d22f2c02c8bd4803f3e3c5ea80170b5a3d340858f631bd22f342478f1109263f4c6b0853f1c6a007c73983cd04be0aac3dc8ac9119210c43478655003620340cd8a41200619ec2e7820509620d4405185910c6e39242f382bb058a02cc4c48f050d363c6c3ba887d059e3d5c107410b80362f3c5e6880d033619ec2c58350802f2f540cb819b0bc20cbc00b832108da22ec085808d13dd01a600d8bcf17a619ec034803d10ee0ef205dc14f040212b2034cbcf179a006c08c80bb132a01a42658b25143501a601e867b10ee2f4c236832f0bc22f34034819b0ffa0c84087872680d32f4c2f0832f00d2203208cca41179902ee5e9862f01762e8c0cd8197002e00f40f4411797aa2a5c4fe83ea807b2f4c197803c821b1d6427a410b97aa11b419085350fe60e144cd40fd8e9a22fc3008b97175903d64fb8b8d11ed02760c382c102ae15b40ef809c816738d46bc824b1c7a39445e68d6101662a0c3b380050d062bb417140e385820ada059c24b1c7a35845e58e5115061d9c08b80b28197188c40840bb8c5e203204ec2c102ae173c10284bd0c6201845e081550b6613d200dc01b0c4901a63fd84530e4d00b63d38bce803f097c18c401b80122f2c00d802d003d012e10283fa805b2f3c1978069005a00f623683e8805b05b45e7859903b2157401e401f979e007c00d800903b2032c0d181a506a1007e5e9802d0ff6007a016cbcb005a2f4c11e402d8012006c5e68bcf06de07640d181a508b5007e5ea8b8d13ca250c5928a97148a2724053873280372f2c5ea87c7179e002459f801f003608145e78e730b9e2f548018fd317a63d342d6802d13c20f442588413151e22fc7248fe3009638d46b0844f1c7a394429f825f04fe1ee45648efd119210c47b1868f00122f3c1e580bb0ece3c1434d877505e61ab417682e105aa19947fd899706163db47ab887d0762155a016cd610a7e38d412f844f003e39cc13f87b915923bf44648f4d08622f545e985ad00122f3c00d90031fa638f46fd8f8f06b23d8c572804b1bd217ac1838bb90d360f447f182a4803f006c00f83e70b9e08142de401f805a2f2c5ea8bd3003e1c2a016cbcb17aa1f1a00fce351ac2113c71e801f1c9239445ea8bd30b5a3d3429f825f0f720c6477e867d179e203c00d85cf20063f4c6fd8bcb1f1e3f8c1e884b11ec608140ee874d117e17ac6f480bb056a232421882a50d362cd444d8b251392027411c401f8826006e00d8bcb17aa1f1a00dc009179e006c59f8bd280372f2c00d8bd500b1006e7e98f8f17aa00245e58bcf02ea2f4c2d68f631e9a358429f8e3504be113c3dc83191dfa19f471e801f1c923944247858b01c602ec15a88c908621a3c32a8de90ff617ac1ac842507962e348018dfb164a006c4e48e730ece3c1434d8775059e083c7ab887d0aae00b45538d79022e252a071c04b0035007e00f842717a5007e5e58bd5003e016201ec02517e5007e5e58bd50f8e00242478bd50ff62e345e7835902ea20dc5e9801f12862c944e480a71295007e7e98f8f17aa00245e58bcf02ea2f4c2d68f631e9a358429f8e3504be113c3dc83191dfa19f413985eb1c7a37ec247858b0dd20fcc01e8de9060e2b1c52388c908621a3c32a8359106e0f2c5c690031af2007c5e5801a803f39cc5dc8f050d361dd4167820f1eae21f42ab8189003e027205dcdfb01f902762e784b110121fec6c68aed02e204a445c820b091605640028a5080b32e8c3fd8b25132a2a34551843312e100f60fc8250805b38d46b0830712ca04845e5401b974a223c07a4019974a02ec37e40098c4a2f2c5ea87c70036002401e8bd5003223540168bcb013a29e44f0815f016a13045e7820507f60d8c02c83f307e222cc1d780e2813b0064004801b11aa081401e8bd50cae13045e5802d179e2ec41b18469013a0814260874c813b01641f983f1116626041568075058a0bbc25d809c81c7277404fcb2d0429016605a87fb06722874405876d10be09a200dcbd5007a358429f8e3504be113c3dc80191ce62b2413f8009040a00b471e8dfb179601646f485eb016a2c443fd83071772006c53c859d154623cc5cd8b9f09ae2abc36783fb049e28dc51d834f10d20eca00dc5ad1ec63c445ac8409033a1a3c5e785eb20063e3c0718f4d02161c047248e3512ca006c78d8efd1e0901660048019040a0b044d980ca807b00f45e7404b840a1bc41608a1100961ec201ecbcb17aa1f1c01685ad0012173c7e98d610a7e38d412f844f003239cc13f87b9159210241028f111c7a37ec01e83a7045e12dc2228f4d1ec637a43a688bf07e20fcc59287fb08621a3c2f589c9060e22cc5dc8415055a18d472482f10eea25944ab82f30eda252c5468d791dfa3e3c23a817d07a20b3c32d8f590cb218cc1ad898306120da201ecbd500322f2c3e3802d0b5a00242e78fd31ac214fc71a825f089e39cc13f87b9159210241028f111c7a37ec8018b25007a)) (q (ReplayFast.packedGroup 6 0x1764ab87cb05e21494159823109e9014e015820517a62f2c02980b5164a18945ea806700ba127c5228b6d032901765e58053016a00ac1028b250c4a2f5403387fb162201741fa845080bb01ec1f883f3142201740048927023223b203dcbcb00f62f545e98bcf0b1616f4329848f0bca1db4004886d171e2e1c4938119150229fc059405d97962f545e98bcf091e0d6458f886d00ba2ddc5bd8a57152a2a1c4e183d3012501ee5ea8bd314f2057c4f0805c80cf1fec3e6895710be0bc43878bc280bb027c5e94053805608145e58bd317aa038c17586251282102c0cf8053179e00b42c5865308a2127c5c689dd13d5014e029802b17460814016845080a700ac17586250816067c10280cb1622144c0168aab08a100ae7a68bd31ac214fc5e78bcb100a2f547b185ad0dae1c2c0158627174a014c00384b10b9e1c042d788791012392419a8205121e241422889870e9a22fc1f883f30bda1cd477e80f31bf6113c05a854b0bd61da4062854d16ae08541a7849b114a35e433e89731086253c72888c9086201743808d610a7e2f3c00384b10b9e261c2f6845107e20fcc079844f0a9a2d5c10283d517962f4c36d83d11fa617dc4ae856d06620af431c8f8f1e9a3f8c5e78bcb09023bf426286811e2210c45458afb054a400c261855509120b2c2c0405d9bd2154459a810520062be4578876f123d014e0158bcb17a62f5436b88050cc2243c485876909ae014c0f5402b97962f4c5ea802b093e04745c680070216248a015cbcb17a62f543858f63100a3f8c6b0853f179e019c7e9800707a212c42e787010db61aac4048d79040a189422889870e9a22fc1f883f30bda03cc22780b50a9615345ab876d069e126c45286531086253c015836311662c7c495807a8057358429f844f0a9a2d5c72485af066a2f2c05a8efd0cfa2a1c3298bd30a960d3c49c8b25100a1b6c385805d0dae2f3c80180fd06b2095c4e180c9163e2c6c42a8b7d10c200aa079c625040a173c25882eb0cf622ec43b858d08d20b1415d82310219019e5e58bd317aa1c2c36b8bcf040a189407983630cae11a40908067164a05ac36540f397962f4c5ea8625040a1b5c402891d0b1e298408f8bdb099612a42c1821702b603cc0ea883302b21f345618abb084226e44df81a1069e19041a8821506722daa090c3630982189410282eb0b0a205c50c821f0ab1047e03389a8823b127c5558b6d174a24da08dc4b114aa103c192852b0a0613f208ccbd3069e2dfc33787450e0d042e48d88c10dd504161e88fd317a616b47a68fe31f1e3d8c31a82a481fb2f4c3858f8f0b5a3d34788840908620a9457d8efd151501765d0805c81eb0d0c078c8c51441038645981d8818b2c9434f878d09ce252a060c38d0c3902ce1e988308127031442b406990c221942f140679326266449c80e104ae0022031cb250ff609c4254850e80bb2a540784059974606ec5b88ba3171a2ffa029c7db074501460bd87db1159013638a817917ad00ae5e9857f005500f610a80318dde23944b0402b8a12185a00fc8f10f79006e07a8bd4800f08145ea801f000e00ac3128a97000e173c25886f71796110c380801b127604dc07e401b8036001c5478bcb005a1f1a00fcbd50c4a2f3c003802b0036173c25885bb0bda0f545e58bcd151e00b448e870b179a00b440283f107e612c42e7867b05d6007c45d887706a211a4535847700a60aec162813500a21ad43f1857d09f607041bf81e6805b0fc41f988bb17f100ae5e983e708a100665d4826e800f00ac5e5800700362f3c09c80188057001c015801b179e04e40168bd513ca2a5c5e584430c92045c5c686f715b6295c1dc857503d610a45ff851303fe28ec51b8b69140e2834586834f09a20ff4344863d092a2f1a016c02b17aa27940038a9700362f2c6528b99173a18bc221867b0c92291408b8b8d0dee295c2ba81eb077210a40ff8a3b146e1ccc268846b0d2a1a2430a89db0afe0ff449283bb101a2efc0cd882f02fe15e4480402b9796006c5e78007005604e400c402b80562f4c39c402b89622f3c00d867b000e2f2c312811708860ee401e8bd5152e2f4c0158bd50dee2e3438a89f7138a25dc0cc88bb101a0d24205402b90ee0a7a00fc67b117621dc40c4007800e006c5e68582800f12c400d8bcb179e007c02c802d0cf6001c43b821d024e20141b38b1b06ca1f9c6228bd513ca24745e6888f171a263c2e7802b118209ec488815b0d0e24bc1a6862506a216443f980850eda06f42458b13025215fc231811a80572f3c40285d6800f00b45e5801b179e007c02c8bd513ca1c2c093867b100a24744478b8d0dae263c2e7802b11822adc13d89110952085c0ad8687125e2c6c102862515ee0d440188a1d06621db40de848b1626074c003403193ca189459e83510cda202c51d8a370afe1d84124402b803e2f2c00d8bcf00b200b45ea85cf131e27943858127100a2f3417586b90a2618941028b13161a00ac00f805900362f3c5e5802d024e2f544478b8d0dae173c5e688050a262c3458982050c4a263c4f2870b05d62474026819b00a62f94018858d070e0aec162845f08ba014432985a908f613d44bb81c100ba187a026cbcf064a2f343128bd50b9e202400d81270cf607a41a88085143a03043b681ff0b1100ae27b81d3000e066c02980310b1a) (q (ReplayFast.packedGroup 6 0x2dfc4768a8901920b0c1c88235032a16e45d989690609034610280d080bb057c2398ab308be0fd402e40d1804e2f4c01b803d179e020601b87fb164a27245ea834f08e62acc22f83f50ca61d94301899b125a1a1202ec65314ad00f65e98bd50ff62c944e4815b125a2e34342402797aa00dc3fd8b25139211bc1f3802700ba1ce425885cd0c8e02045ea887f02fa00f2040cab90432086c43b8bce80bb0d8c5e74027840a00dc53d8b2501fe12c45ea824101a20f9c23787f30ff627241ab802707ce1fec287805c804f2ae42e6887f004e020207fc205006e13045ea824107ce1fec59289c906ae056c02e8395149903465928bcd06e204aa062c72911d502062378bd5164a0fdc3b8848b042a0a841138031120e020436f402793ee068200ac1bb006e1fec59289c9037a00541b3899509aa142c22f83f50ca61db449682050d09005609a81bb037a012c7a680370ff62c944e48bd50be63d8c2d78fe31e2237ec6f482611712043444380271f1e00540dd81bd009600dc59284b10ff627245ea834f0fa22dfc07f83f50ba203143fd8b2513922f541a789430d3e1bdc54b894b02d21b9c37183ff171e2e1c45b88c30c761b640ce8929115103165e682c3040a03145ea86ef0c761b642148111094a22fc3a880d0818b08544b4866f102a2ecc03a88a311d900567e983d1018a11441fa81051af2104c7248119148e0bfc204860d0caa1ab404682e105aa01144cb82cf0eea18d454182051ce621e4342892d1dfa00c45458014820b00dc3fd8b251392252c496814281ff06ec22840579e9a2b2417f84090c1a18d43ba8965154e015c1e88104804f00dc59284b117aa1fec4e4814902b6057c5e6892d0e0e04440e183f1089a1a1414e8567004e03fa0e1cbd502b624b420741bd8376012c5e941bb826a00dc5e7847310fe1fec59289c917aa2e340c78031042a00144b9817d17a62dc424f815b069e1ccc5f784290ca61fcc5e683850dea117c1f985b10b4a018c1b3887700da150c27984f906620de42918447068e0a3c080417d97aa2c941f38a7b0fe62d240be418f97aa2e343fd8b2513921ce45e9849f069e1db42148653070a232c46781fc826b06940d1813506a2153c5ad4135979e068c0d2855317aa00dc59287fb06a60e544e48b8d02b62932095cbcd0e62063c34f8a6d04d901565e6869f026a297c095405197aa2f343988051022e1fd402a405197aa27dc5c68bcd0e061cc408b894300360484297805100a906864fa8762833f27dc2f740e18c4603820cec795050506663748325058d065604b875300e9063e5338bcc82fb25cc0e6406793a6019a0bdcde917e105e624285690c220b320bac92d0d0904de0c6813682cb0c8c5e6803f059211fc0c6819112ba0c7c045827d080e03920b1cb250e7a31ec0b140e7811609f407380e482b72a34594414d90c626da0a4c94300a601343fd8b250d3e2b4c4e4815f024207cc37387e90e0e1e5c1aa413f96b2005209ccb6506e504de0b2814d0fba07144338858805b270c016410b9606042a09acbcd1526128a093cb8d0a5d04864a180a6802b3f4c47c83d10029047e10282ae823319cc6fd8de90bd62c0c3ae400b8532002a086c8870015042e4258bfd04ea1d9a082c2cf1eda0c344c186ad07b2106207ec36508b903ce5fb85a280af3c4402b40b389620d1203dc3d100f5024e178893f0e1d01ee3e08ff90d6202cc049807b04cd038e5d1812f0fa9032e3ab82150fb2237a064c6890d0e249c5e984b313ba0d0c08c40c58e022d5a00acafb0029027e04f8afb0eea0b3c186895b10ea3db44c183d90d62023417082d507a20112003c00717961f1c5ea40158d5a1dd404682cf05c2265c02282d48023004400a8a6481673ff41fc40459ff60fe2021c0450085027e78389f08127400c2ec408da0060bb203dd0030ccd01d65c88bca80b313245794053973e01d2026cb13060500ae41e8bce802f0bfc2044009959209fc20440078c4a00ac5e78b3f0c4a014c0158bcf179601345d88af707ce11b41b38bd5171a001c43f87f3065e249c00485cd0962208c59287fb00620fdc5a4877109161fa42bd8aa5038214941c587cb13be0852004caab0705001e029804d179e18940158af706be11b41f380070012005c5d88bd8802f203445d808d002e3012026c05317962e8c026887f17aa089436680590ff62a8c4038a4d04f6041c2c4404d932a014c5d186251796001c0048aab040a2f544fb8a8d162220840268bed14e21814447854709a6263c53a8a9b16c22e0c5af4075964617fa033cbd5151a1dc42f7821512ea04fc018405d8ba616f2029c625005608141fd402d93822142015cf4d17a6358429f8bcf179600ac739820500a6001c25885cf0db620243128bd50e9a22fc02e802b0c4a014c2e784b1000e08145e782eb0cf618dc15682c5057608c40cd84f50a3a019c02984b1000e00ac102862517962f4c5ea874d005a2e8c0dd89a6805b08140168a8e80cf00b42c8858b09122fea02ecdfb089e02d459287fb0bd6153418c805d069e126c4a5876d085235e43298a8d0dde1bd4421858b042a166c1f883f31592284417f8de9087619fc218806716e219b406481d112c60d643e4880680cf2f3c2c583f1040a0fcc2e780070d0a04142f6900306c622cc261855d08d201d411184710fc5) (ReplayFast.packedGroup 6 0x14e5e780071012176c01d804d8d7204a2025c5cf0a7100e60388072806f2f4c2378208806737ec0bd402b8dea302a013c2e10c5e099a00dc2df061d00063128037179e0d64000803f08e600ac5ea801b004e1be41f883f312ba0f9c5e982c907920e3c025834f0066006c43c803700722a7c5d480c4807300dc1e184b106b2000401f847300560fc41f9895d17aa006c164869316e6117c24883a107320e7c3c5851712a100ce5e6803305ee2a7c2b381450d2e00e2025c037179e0d64000856d157a0cc425882c908e600ac1f38bd3007e02641fa801b1766111c31c85e5090600e41e087510da1012644481a9019d009e00082c900560fc41f9895d04260ae41748b39179a009c00d803705b2058405d8699007100ae01b802b0e9e11cc5e7402b80562f4c02489e117a90126000803700361a5c1648bcf007211cc01f83590ebe22241168467071e2f543958031090e12341e3812d157e191a01ccbcf00be0122018cbcd0e52184a015c037027a000200dc2050036000416489b308a1006e00082c9009a2f5400d8bd5000200dc0258bd316e20b2410982b305d21c1418a804d179e11cc01f835901320b6401583c9071e15b41e28aa9078617a455e80c10b8a1fb4041820b147e133406b401b80362f3c01b84730ebe1d3c5e6857101c5006e5ea803717a6233411285cd08de0004164804d02da12c401c8bd5006e2f4c466822509620004504887f062a2e342e6846f00620b24026894310821bdc093801b16ea1f74065809111d2000c253820b063614640a981830b5606c42b94039979a00cc09c856f0ace25740738087007206e418d404b919a0b2421e87bb042605945e74049979e11cc01f8359159900f63ee8510806f012c5ea80490df200dc0258049000200f41f38bd307ea014c1b384d5132a264c4cc845f179e194c02e80b5006e2f5459284e110f20b243b282fd0e0e03c4088888880a70004025803d006e2f540348b251272203c39e805307e20fcc4ae83e717a60fd41648bcf08e600fc04c80810bca15b4045845f00ba015432986a30c121db42b38059117d02061648bcf17a600fc1a780371272203c5928447066215b40408abc811715b401f82c9010304dc43b405397aa0f9c5e982c90032057c383811111122f3a024c001007a0fc41f9895d07ce2f4c5ea80370096203c59282c9167201245e689990d3e259c3ed83a4807b012c5ea803d030a1be201ecbcf006e2c94285804b101e2f5400082c900a600f45e9808112721cf40348473007e1dcc07e8b551566162c1af87f30b1a019c07780e504762d4a024c80f164a084c59982b9179a0bc434f8967152e2b7c2638049066605bc4ba8173121223f451185f102fe02cc4544081979e00dc025850b17aa014c000819303222c9440789390e7a00f45e984730fe6019c08d4069964a2f3455884e080cf2f545c68b490ed900f65e780370096142c23787f300ce0004164803d0e2200fc3b9858d01de0254072403d901e2c945e6803d12ce2b7c12d872517021c840c083b680cf1c4454e804b00020b240c682a7179e11bc01f825d10ee1f1c13e808b01d1014e5ea850b006e012c4078b2500020b240ae8a8d00a62f4c385816302be1c1c0888889179d014e0258bd5151a00dc407850b164a057400082c908de014c5d48bd5151a203c5928193054e300c3eb8ab90b9a24b4442817d136200c40b1821480a72ccc43c893902c61734323805313ee08142de404b8002012c1f983f1040a2aa202acb2510aa2f4c5ea873d0f060d3c383821503c6076c06081c702e22e3c284404b8962012c5ad405397aa21ac546803100cd012e02580010592204c08f404b806e2c9400082c9009a142c02987b5009621fc02a870d16922f5439e8735042a25cc0cf84b102ed0156178837a80a700040c982c9023d01362da89b280970004109855f10e20134000821310e2157c1a8850b006e1eec5e680930ff62b845928b490f6a012a026c3510be2220a025cbcd0d3e2f5454b86e30dda13b42144015979a2f4c4f68a93002900f65e6893f0665005634f8b25132a01545344001800200dc3fd80a70a960bc41bd4001807a00045e98015179e0d641028080807b000401b82050079000600a88cd002a2f3c1ac846f00022f541f38881103a2f3409786530e7212c42e6832f03ae21043ed88f50fb62f545e686f7128604bc02987fb0756271447b8a6d0e4629bc0f581cb15fa136c58e88451626043c293834f0f3615fa000c01506de2f3c0688bd5179e0054064804b01c22f4c0268bd513c200dc029801509821fec4a186f7152207640d281a306a20bdc0008567067223dc29787d3069e01a4349815106960dd2070cbcd0ebe0fcc1f880e081a32acc1f983f101c103265e780c9179e11cc1b788cd11022e8c1128bcd025e29342b887d481932f4c239836f033203840068013043a0fcc1a989a101c502ee2f884b10b762b045e7835908e60f1444e835d02ce147426f84e506c1009e15f82da802b08145e78037164a03441b384b10ff627245ea802717a60d3c00a847306ca032407f82c307221d342e782b110f222fc40487df00621db42148bcd042a194c3f98385000a0d441a380bb02061a8c3a441059ac614ca07fc037031e104a064c473002a0b5c01b8b2509621fec4e48bd5004e2f4c1a78b110fa2)))) (q (q (ReplayFast.packedGroup 6 0x1ebc2f385ed17aa11442e782c3179e1afc239875f02f2047424f86bd0a0e1fcc402802b0cf600b40448aeb0956056400e8129091615944778074805b11cc161807310ee0c74559820b0e160842015c80517aa058c02c401b97aa002422886250ce20dec17887fb179e1afc239875f0a0e2c943f9873d12ae019a00cc0090c4a0612004c009179d005e4968b8d0d0900262588008801700e40aa84f480131894004837b05e2002c01683f107e61ff445d8bd507ce2f4c1fa82050b9e22fc0434009801600241f883f300020b0c2e7807111420062005c00900020814161800b0b9e01ba005c00907e20fcc01688bb0c4a2c943fe8001040a0b0c00b800900160fc41f9802d1176189459284730ffa0f9c5e983f50002081416185cf00e2024401489fa802f0dec1788957114a005c43b806d0b9e08fa00bc4730c4a020c22f400b87e20fcc01688b30c4a2c94239895d0ffa2f541f38bd30002081416185a5047e01bc0ac806d06a221dc4538217004a117c08480e5095603bc00280a506f625042458405105a2d44460864f04f5002601683f107e61ff445d88b317aa0f9c5e983f5001208b435e800b00aa2c944e4802b00c5002e3128a3107ce2f4c004822d17aa00b41f883f312ba1ff445d88b3164a000410289c9069e18941f786bd1c6a002c1f38bd3001208b45ea802d07e20fcc3fe88bb164a27241a7847307ea18941b3899508d2117c3298493149208b45ea820505861db4206892d117e25dc4d585cb0456215442888670a2a006c294400b964a2c441f383f5012e12940178a9f1e223e3c5ea8bd30cc226741168dfb053237a413085eb16f21ee400585ad1ec63d3440f88330a1a3f8c0f28aaf0b9e25542df8e49125a1cfc3ef842900ae291c6bc86ef0dea39cc00b803311f207ac3068b3502d6041404f406b95562e8c33c844a8013000404b8e3507e20fcc01688bb12ba37a43fe88b317aa0f9c5e98f4d07ea0814161862500d60d9c43b845506b208840368f8f164a00241f883f3005a22cc0358b2510ee01b422483670002023c23987fd17aa0f9c5e983f5040a0b0c31282a3010216945d28bd907ee1b7424b8b1b1172122c5898b51167a20ec01d82110662026c4a08743088e24c44884081805a0a8c1f883f311762c943fe8bd507ce2f4c1fa82050c4a022c49c80a713922a5c1a78081085224b4342408b964a02445e940099ce60dec24e82f11c922924053834f00120f9c5e98bd5069e2c94110808f012e11cc1fa85a507ee143c3da8067092e122c45c8429192220ec35482110dea183c3a187f88013002441984a51fc6079402b892d0d09015e5ea8bd30cc22c9452480a7069e37ec14c82610bd62de43dc800b0b5a3d8c3ef876d085235e45438a950dea2c0c02f81eb00ae1a7437383ec80132c945248bd5014e0d3c7b185ad1bf60a6413085eb16f21ee4004860d15923c447e985cf0caa22fc3ef84291af21bbc7f1805f027d02061c286ef08f20402035c5cf07e20fcc01688bb11661894102847300d60dec0408b250ca61ff41f38bd307ea024c25f808b0b7d024e1f883f3005a22ec312820508e601ac1bd8081164a194c3fe83e717a60fd4048809300060162049c625040a0fd41f38bd307e20fcc01688bb12ba1ff4035837b116611cc04780810ca6123c592809102f2124c226820b117204a4253832b00da08a42b28351004a0b0c2d4839300fa02b428d8389085a030c2cb801b03ee07d202cc939014e01643b640918d0a022e4968939014e07b2040c9390b9e117c3fe8bd507ce2f4c1fa88bf010d01ae0478a8508e600b41f883f30ffa22cc45d8bd507ce2f4c1fa82050586189417882df05de020c22f806b046e22fc043406b811e025c23980811622122c52981290b9e01aa043cbd5164a029c4e48ae28107000471a83f107e600b445d8dfb053225746f482610bd62de43dc82a31ce62b241738e4905e2002c3fe88b317aa0f9c5e985ad1ec63d341fa86250ca6113424780fb1f1e3c4400b8d7900ba2c9405389c90eda1834019805f03e22e345538fe3013d02065ea8bd308be2c9405389c9005e056c50a833a805f297452d8b00805b0fcc102802f001e1b0401684a080eb11cc16184b915120392016c7dd0c4a272c1758391179e203c239802d05e201d45ea865308be2a3203ac2910c4a2f541f38bd307ea0814431885f0eda24b45c6868480d71f8c1ed81fa805b1894102839113960bac01783f3001e1b0417883e717a60fd403587fb164a2f542e784a1117e1f743a48291005a26f452b80b70fd101ae1f38bd3010218941fa8391005e0fcc00786c106ce11040358363179d01ae0008205028e08844e582eb0a7a0bc45ea82c313521fec592873d0cc2242c48788ff0f6e0d3c0418429117e01d43ee806b0e92236c34e81eb01ea0a1c3f28281048d01d63308221029612b40ac823716220ea403a816b01e9020e11086ef0dea08540f5800516560d1c020816b109102061f9802f001e1b0431289cb05d614f410285cf029e12843ee808106ce18944e582f107222f541c0808306c62f3a041ca590ff62c9458a40818d0a141427a8bce805f0fcc0178877179d00be1a8862513962f3c1c88473006a00bc07580f71092006422f4073917611da038c203122a07a202fc24b1bf617ac0854059971a2f5202acb8d17a9) (q (ReplayFast.packedGroup 6 0x2424001801102b222e2012c00500122f345ea86f7000e00041618205011e17541428a0b111e26b4011801d08a20d4410b81eb12ea2fba011c009179a2f54172800501da041c3ed86d2802312c45ea8bcd14fa1bdc2e78a9712a62eb400887130006122c4c28128803f00245e68bd505ca1bdc17880070002173c002801d040a0b0c31281570f62018404b801f042e2a5c258874d117e1adc3008975022a1b4c0f58953175a06045e7890f0006013200fc007000208142e78903013a2f3a002c009000a1f1c5ea401580ee093402d80ab09fe0be2008cbd50ac21daa002c015000a0fcc0038001040a189433887fb06f60bc41c882c300122f342e78bcf08e605e44c28025179e00141f983f1000e0e44161801100da08a44534011800e000410282c30b9e001431283f50ce21fec1bd82f1003a00245e6823f004e001c312837b040a2f3c0bc8015000a0fc41f98aa907ea006c00e8009179a16c42d4801105d209ac2398b1117aa19c43fd837b05e22c94287814d003e25a455584731622143c0f083e306ce2d0422f86530fa61fa4569401f86ce00cc011838e8023005400e80050b5216c4003862506f608145ea83f50022006c33887fb05e200245e6802912d22c940f0814d1696007c5ba402996da025c019812314721fa45694025908e055403684ef09ba13ac1a88877004a03741cb8079017e011c10583d700fa05a45fd803c804f0ddc09081751295008e1a780410a91005600a800700023f4c0088f4d000a3d8c00e8bd50b5a39cc71a80091aee2f7c12f86710ce61ee4564827f07e2189410283f3155237a402f867f0c1a006c01184b1000a005400385cf0c4a0fd433887fb06f60bc400e8987125a021a011cf8f0caa2f542d68f631fc60f44356808d004e0b540228297132d005600386710012014400285b1000e00042e78fd300223d347b1801d17aa16b47398e35001235dc5ef825f0ce219cc3dc8ac904fe0fc4312820507e62aa46f4805f0cfe18346b187fb179a3e3c32a8bcf00163bf434d8775059e00547b689830836001c7e9862507ea006c33887fb06f60bc400e8009179a05a45698377036e252c7f18b4100f500566fd805f0bd603cc0c48121024900165e78007004600140008391040a0b0c01485cf108e26140aa806d08a21894003847308ba004400d86710ff60dec1788009002a00dc0034015802a141c5928b3d04ed00de189847317ea227419581e9097a0cda014c007000a000410282c301121752011c005000e11cc00d867107220b0c004802906be008c01b800700020e440368846806f21dc5f581a7041a06bc41280b10155008e01f86c512b90016312800708e6000400482c3040a006c01b808900aa001401d80dd008e07ea002c0070002189423980090586081400d80370112015422e85cf130a1fec02b800708e618940028023000200241618205003600dc04485cf130a19c43fd837b05e22f3402180070c4a19c43fd837b05e200245e6886315a5010e021885f15a5015e10585cf003a006c10286250b7a12c435e8bd516da01aa02ac007040a189433887fb06f60bc41c8801d00122f341b3835900521cec5988b25125a127c3ef404386f6119c06980770ce20e4400f818505f20c0417d813305160a2406380d50e76009442440378b9e26141bd807708e619c43fd82f107222f3411f806f0fca037c16888a100da082c0d38005035e06ac099828d15a6217c43181a901aa007c098828901722fac2334011800e0004312837b0ce20e4400d8205058600245e683e70ba627e42378243012a062c036807700221894102801d00122f3401b83fb10f500461b680db0fca25f401281b50416069c00281af035604cc021828d0652108c21580bd00fe04c4008879f114e007c106824d051100de003846f07ce189433887fb06f60bc40048bcd0482233423083670ca6100c592869f12be1b8a00ec007147a2f3a00dc00700020814161801b003a2f4c1f385d308de090c04a818b06da00dc03280a880732f3437b803909b20ed201ccbcd0dee1364369402f911e1dea016c5cf0c361ebc051892d111e29f200ec00700720fc41f988b3072200245e68bd507ea12dc2e7802f0d3e00b400e82050c4a2c9440784e7117e252a01cc4b70b9e00245e6802f0d3e00b400e82050c4a186c3d7849f125a028c5ea894b0dee1cc43bd87d9022e081c09d81bf10b500ce40a85e515b216fa017c00706d600245e684c117aa2a5c37b8671005a007410286250b9e1d3445f8bad17de2424446888b14522372016c007000200b43388003003a08141618009179a2f5437b802f014200b2017c695152e23740a08151121a23f4015882f1052056424585cf096e091427c402d8ff6218c0048bcd003a2b4a015c73702a223f4455401d800e00245e686250031006e0048bd50f8d0066178893f06f500260038001040a0b0c00c8009010a26b400d8877179d006e0008019011e002410282c30b9e25fc42e8451093e2f5425886250a1601841138a1d14ae1fec3f48bcf08e62d74516810915fe25ac3a081c08033006c4ea801907221ff43128a31014e002410284b70c3601545e78bd50d7e2b1459289c902b5006600c80090c4a081400d84b70c3601544ea8a31111e2f3c35f8363101e01745928a450f66044a00dc01b0002081400486250962) (ReplayFast.packedGroup 4 0x2e005800f0c4a001c1028bd5002e00245e68005003a00e44f184b1005a00c45b3400b8c4a001c1028bd5002e00245e680030032001400e8b31093e00bc018800b06ce1de4034400b95662f3a001cbd5000a001c1028009179a189400189cb032e066c1a8800b0022087406c80f90de61c84598873b077e24b400f8625000e000c4e581970336240200fca7d12760eac54b40118c4a001c00189cb032e066c480800b0c4a001c00189cb032e066c1a88bd5000a08140048bcd1276005c00f8625000e00041028bd5002e00140048bcd1276002c00189cb032e066c1a88187100a173c00e82c315d605645f789750a16096441a8011179d007e598802f00622f3c43b8ab28017189400380031396065c0cd83510b9e0074102849f0b79000e2e7801d040a189400183f5093e16f2001c625040a2f54172801700122f3437b82f1000a000c446872112a62a5a001c00500122f345ea82e50dee0bc400188d31212008c54b8601055228a2001c01f00122f345ea82e50dee0bc40028805000e00042e782050586189401284b10cf6000c0048bcd17aa2a5a001cbcf08e6002c001802d14fa06dc0d983f306a223ec484882f105a21dc01a85fd0e96122c2ed4003800e000410285cf0962002c0048bcd17aa1bdc3018005100a007416183ab069e))) (q (ReplayFast.packedGroup 3 0x724005890b1615002e5e68bd50dee073c4a98bad0f1e1c4c3498141009200aa001cbcd17aa1bdc2678115175900060048bcd000e0004161801d000a000c3128019001600842098bd5040a12c43a68ba5096220142e7837702d22b4c0db8bcf129611cc5a38b450dfa1ae42eb8052801b041c5da400b800618940048bcd000e08145ea801700160fd40028805003a2a5c3e986f7039e1fa400c8ad2801718940038001040a0024001801b0b9e0b0c005800d00260224106804b0baa013c05580af035a069c4e58015019a12c42c8400b8c4a001c1028bd5002e00245e686f70032001400e8a970016279c390888d12a5) (q (ReplayFast.packedGroup 1 0x1400e8bd50002047420984b10c4a006c002801d17aa000408e8007040a16f41fa8009179a2f3c54b86f709b21fec00c82c3117e003450f800301f2) (ReplayFast.packedGroup 0 0x5cf0c4a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x840000090000080a00000000000000800a0084000000820000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x840000090000080a00000000000000800a0084000000820000004000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x840000090000080a00000000000000800a0084000000820000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 53, 59, 86, 91, 101, 103, 115, 173, 175, 183, 204, 207, 230, 235] 0x840000090000080a00000000000000800a0084000000820000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j6.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
