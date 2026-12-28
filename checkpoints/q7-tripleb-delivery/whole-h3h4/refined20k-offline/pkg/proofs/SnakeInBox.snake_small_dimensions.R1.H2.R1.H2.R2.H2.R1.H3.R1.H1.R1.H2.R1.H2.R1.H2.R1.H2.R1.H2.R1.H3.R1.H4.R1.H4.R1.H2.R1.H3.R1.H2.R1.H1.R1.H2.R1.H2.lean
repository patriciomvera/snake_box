import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d232462889)) (.fork (leaf 0x10615d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1762744d81b) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfa1d432835) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1be36c678cb)) (leaf 0x15e29c4782f)))) (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1a233c48851)) (.fork (leaf 0x1ce1dc37867) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xee15c1b817)) (.fork (leaf 0x10e1a1) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x19a2744680d) (leaf 0x13f84e))) (.fork (.fork (leaf 0xc214426811) (leaf 0xcdd94242)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1de37c688cf)) (.fork (leaf 0xd219431825) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x5d03a)) (.fork (leaf 0x17e2844f88f) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x12622c41803) (leaf 0x13b846))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11d88a)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xda1ac3284d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xda1ac32863)) (.fork (leaf 0x1762b45588b) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1da3345686d)) (.fork (leaf 0x13a2644a893) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xdc5b124a)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 8 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 12 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1da344668c5)) (.fork (leaf 0x1021842e859) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17a2744a88d) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1021f43d875) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xb5d64234)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf21a432849) (leaf 0x107607262))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1622b41882d)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1d239c72869)) (.fork (leaf 0x14224447889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xd55a3246)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1ca1b432825) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x12222408809)) (.fork (leaf 0x14227c4e899) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ea3b472865)) (.fork (leaf 0x13623c45883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc658523e)) (leaf 0x17e2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1bc3582f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1da394568a5)) (leaf 0x17a2b44682d))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x12781e)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 6 3 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x19e3346584b)) (.fork (leaf 0xfe17c2d84f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1422744d895) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1c23746a89d)) (.fork (leaf 0x1021e43b869) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xb1d5c2b6)) (leaf 0x3b85f0b015e2a85308e)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d21a433865) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x15a29416825)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x15e27c4788b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xd1d9c244)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1de33c6584f)) (.fork (leaf 0xda1a432845) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x2402803004003004)) (.fork (leaf 0x1be27c4781f) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e6394718c3)) (.fork (leaf 0x19224444809) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xc2d7e23c)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b235c4b857)) (.fork (leaf 0xda1942682d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x105145) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x15a2ac4682d) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1fe3bc678af)) (.fork (leaf 0x13e2644b893) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xdf5b724c)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 0 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xd619431843) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x2022043e879) (leaf 0x13a844))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xb9d6c236)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1aa34c62895)) (.fork (leaf 0xf61bc35863) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x10210418821) (leaf 0xbe15c27847)) (.fork (leaf 0x1722a452889) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d239c54869)) (.fork (leaf 0x1a22c448889) (leaf 0x13d673282))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xd8daa248)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1e2344678cd)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1c22844e899) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x15a2744688b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc9d8c240)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1b23544c859)) (.fork (leaf 0x1021c437869) (leaf 0x114e22442))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ee3cc5b8b3)) (leaf 0x1622bc558a7))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13e2744d88b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xe3dc037e)) (leaf 0x38c358670c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 14 6 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xc217c2d81f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xee19c2b837) (leaf 0x1378be))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3cc728e3)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1e234466891)) (.fork (leaf 0xe21a433865) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1422741081d)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee39c53867)) (.fork (leaf 0x19e2444788b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x122814)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1de3446784f)) (.fork (leaf 0xca18c22825) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x7506a)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x108121) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x18624c41803) (leaf 0x12964b276))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xc0d7a2f2)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xda1ac2682d) (leaf 0x10e615266))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762bc5582b) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1aa25449815) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xdd5b324a)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 3 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 12 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1a23344684d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021fc3783f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xba14426845) (leaf 0xb7d68236)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1e636c698c3)) (.fork (leaf 0x1d21a432829) (leaf 0x10960b264))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1722d41c835)) (.fork (leaf 0x15229c52889) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x16224446889) (leaf 0x13be70280))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x124818)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x7a0b40e80d)) (.fork (leaf 0x14227c4e821) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1962ac45883) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc7d8830e)) (leaf 0x3703005c8b61682a04c038)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1f23646a8c9)) (.fork (leaf 0xde19c2782f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x17e2ec578ab)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e638c698b3)) (.fork (leaf 0x1422644a889) (leaf 0x144858))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xe2dbe37a)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 6 6 (by decide))⟩,(low h 92 [91, 90, 96, 84, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 14 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b633c6588b)) (.fork (leaf 0x1be17c2b84f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ba2744d81d) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ba3546685d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11de34270))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x11a804)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xf21a433829) (leaf 0x105e04262))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xee19c1b827)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x15e27c4780f) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x123816)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x19e31c4784f)) (.fork (leaf 0x1ca1a432845) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x11620c05803)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1da3a4728a5)) (.fork (leaf 0x11e23445883) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xc4581300)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1bc35867) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1be35c4f897)) (.fork (leaf 0x17a2c45688d) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x2023c4748d1)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x144e82286))) (.fork (.fork (leaf 0x108159) (leaf 0xe05b924c)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 5 6 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 3 (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xd619c31823) (leaf 0x12c828))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x87)) (.fork (leaf 0x14227c4d897) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1be35c6789f)) (.fork (leaf 0x2022043c841) (leaf 0x125643484))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xbcd722e2)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ea35462895)) (.fork (leaf 0xe21b435865) (leaf 0x1338b6))) (.fork (.fork (leaf 0xa611421803) (leaf 0xde1ac2784b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16625c49883) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x12589a)) (leaf 0x2023045f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1a233c64851)) (.fork (leaf 0xd219c23827) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x13a2540e815)) (.fork (leaf 0x14227448821) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee39c71867)) (.fork (leaf 0x19a2744888d) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xcbd9031e)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1be36c6985b)) (.fork (leaf 0x1021c434831) (leaf 0x1368bc))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1be35c678c7)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1b62744d893) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1288a0)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 7 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d234464889)) (.fork (leaf 0xc217c2d857) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b627c4d893) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf21dc2b837) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ea3cc6a8d3)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1a233464851)) (.fork (leaf 0x1ce19c23827) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1c629451883) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ee39c638a7)) (.fork (leaf 0x13e2444788b) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe214426811) (leaf 0xced96242)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1be3446784f)) (.fork (leaf 0xea19431845) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x6704e)) (.fork (leaf 0x17e2844f81f) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x2023846f8d9)) (.fork (leaf 0x18622c41803) (leaf 0x128649276))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xbfd782ee)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1da1b435865) (leaf 0x10de14266))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023e440879)) (.fork (leaf 0x1762bc558a3) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1e23bc738af)) (.fork (leaf 0x16a2744a893) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xdcdb224a)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 12 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1a23346284d)) (.fork (leaf 0x1021842c851) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x720d412815) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17a2744a81d) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1021fc3d85f) (leaf 0x1398c2))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xb6d66234)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d21e434865) (leaf 0x1328b4))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1de2bc3782f)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1a224447889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xd5da4346)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1ca19422825) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x15222414809)) (.fork (leaf 0x1822844f89d) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ea39462865)) (.fork (leaf 0x19623c45883) (leaf 0x13065927a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xc758723e)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1c23646a899)) (.fork (leaf 0x1de1bc3584f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1622bc568ab)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1422644b889) (leaf 0x146685286))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xe25bd24e)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [23, 55, 87, 119] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 14 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b63346588b)) (.fork (leaf 0xfe17c2d81f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f23dc798e7)) (.fork (leaf 0x13a26c4a81d) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021e43a859) (leaf 0x138840))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xb2d5e2ba)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ae35469893)) (.fork (leaf 0xe21a433829) (leaf 0x1318b2))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xd259d338)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1be33c6384f)) (.fork (leaf 0x1ca1b434865) (leaf 0x12e82c))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e639c718c3)) (.fork (leaf 0x19226444809) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xc357f2fc)) (leaf 0x17a2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ee37c6b857)) (.fork (leaf 0xe21bc3584f) (leaf 0x110619430))) (.fork (.fork (leaf 0x109145) (leaf 0x1de33c5788f)) (.fork (leaf 0x17a2c4568a5) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ae2644b893) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xdfdb824c)) (leaf 0x1ca31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 5 4 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1c61ac32863) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x85)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x2022043c871) (leaf 0x124e42274))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xbbd702de)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea3646a895)) (.fork (leaf 0xf61ac3182b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xee19c2b847)) (.fork (leaf 0x1d22c454889) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e23b4728ad)) (.fork (leaf 0x12e25449883) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xd9dac248)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1a233c66851)) (.fork (leaf 0x1ce1bc34867) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xde13c1780f)) (.fork (leaf 0x1822844e891) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1de39c718a7)) (.fork (leaf 0x19a2b44688b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe214427811) (leaf 0xcad8e240)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1021c436851) (leaf 0x115623444))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1da394668c5)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14968b288))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xe45c1380)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 14 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b633c668cb)) (.fork (leaf 0xbe16c2b84f) (leaf 0x129822))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x106a0b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xb613425843) (leaf 0xb0d5a2b2)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1a233448851)) (.fork (leaf 0xd219c32849) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x7a0d416825)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x19e27c4888f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x104151) (leaf 0xd0d9a244)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x19e32c6384f)) (.fork (leaf 0x1ca19431825) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x2102202402803004)) (.fork (leaf 0x1be27c4b88f) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ce394718c3)) (.fork (leaf 0x13224444809) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x11e80c)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1be3646b857)) (.fork (leaf 0xe21b43282d) (leaf 0x134838))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1da2c4568ab) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1de39c6786f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14267d284))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x12681c)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 0 2 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xce19431843) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x2023f4768dd)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x2022043f871) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xb8d6a236)) (leaf 0x1e22c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x104169) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x20230440841)) (.fork (leaf 0x1d22a453889) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23a473869)) (.fork (leaf 0x16228448889) (leaf 0x141852))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xd7da8248)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1a233c668c9)) (.fork (leaf 0x390360680ca18822024) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x13a2340e80d)) (.fork (leaf 0x1c22844f891) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1d239c718a7)) (.fork (leaf 0x13a2444688b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xe214427849) (leaf 0x120810)) (leaf 0x17e2f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1f23646a899)) (.fork (leaf 0x108a0f) (leaf 0x114621440))) (.fork (.fork (leaf 0x107147) (leaf 0x1ea3cc5a8b3)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b22844c889) (leaf 0x148689288))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xe35bf37c)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 14 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1da374668cb)) (.fork (leaf 0x10aa13) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17a2844e88d) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ba3544e85d)) (.fork (leaf 0xfe1ec3585b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xb4d62234)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e6354698c3)) (.fork (leaf 0xe21a432829) (leaf 0x106605262))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xda1ac1682b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d239c728c9)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xd45a1246)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1be33c4784f)) (.fork (leaf 0x1ca1d436865) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x14620c11803)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1d239462865)) (.fork (leaf 0x15623445883) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x11f80e)) (leaf 0x17e2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1f23646b8d5)) (.fork (leaf 0xde1ac3382f) (leaf 0x11161b434))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17a2c45682d) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2023c4688b1)) (.fork (leaf 0x1ae27c4b893) (leaf 0x145683286))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xe0dba24c)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1a233c6388f)) (.fork (leaf 0xea1a432863) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x5602c)) (.fork (leaf 0x1be2844f897) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fe37c6789f)) (.fork (leaf 0x20220438841) (leaf 0x126645274))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xbdd742e6)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe21b43582d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1a233c2884f)) (.fork (leaf 0x15e2b45588b) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1da394668ad)) (.fork (leaf 0x1a62cc49883) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xdbdb024a)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c234467851)) (.fork (leaf 0x1ce1a433827) (leaf 0x130830))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0xbe15c0f817)) (.fork (leaf 0x1c22844e821) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ce38c53867)) (.fork (leaf 0x19a2b44e88d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe214426849) (leaf 0x121892)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1b634c4d85b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11762726c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee39c6b8c7)) (leaf 0x17e2bc5388f))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1b62744d88b) (leaf 0x1458da))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xe65c5250)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 12 4 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 15 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b234464889)) (.fork (leaf 0x10815d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x17627c4d893) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1ea1d432835) (leaf 0x11862926c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ba36c6a8d3)) (leaf 0x17e2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e2344668c9)) (.fork (leaf 0x1ce1bc33827) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x4207c0e81b)) (.fork (leaf 0x14e29451883) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee3bc73867)) (.fork (leaf 0x19a2b44680d) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xce595242)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1be3446788f)) (.fork (leaf 0x1ca1a432863) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x6604c)) (.fork (leaf 0x1be2fc5089f) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x10d1df)) (.fork (leaf 0x14622c41803) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xbf57723a)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xda1ac3282d) (leaf 0x10d613424))) (.fork (.fork (leaf 0xca12422843) (leaf 0x2023c440871)) (.fork (leaf 0x1762b45582b) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1aa2644a893) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xdc5b1360)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 8 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 12 5 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a23346288d)) (.fork (leaf 0x1021842e821) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x13a2544681d) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1021fc3d86f) (leaf 0x139842))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb6565234)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1b635c69893)) (.fork (leaf 0xf21a432829) (leaf 0x10760740c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x16224447889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xd5da4246)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ca1d432845) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1322240c809)) (.fork (leaf 0x14227c4e891) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1da39452865)) (.fork (leaf 0x15623c45883) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc6d8623e)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1c23646a8c9)) (.fork (leaf 0xde1ac2782f) (leaf 0x13583a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1de39c578a7)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x13225c4a889) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x12789e)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b6334658c3)) (.fork (leaf 0xbe16c2781f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ba2844e89b) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c23746689d)) (.fork (leaf 0x1021e43a869) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xb255d2b8)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21a433849) (leaf 0x131832))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xea1941a825)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19e27c4788b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xd1d9c336)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x19e32c4784f)) (.fork (leaf 0xda1a432825) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x640a813024043084)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e6394718a3)) (.fork (leaf 0x15226444809) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xc357f23c)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1be35c63857)) (.fork (leaf 0xe21bc35867) (leaf 0x110619268))) (.fork (.fork (leaf 0x107145) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1da2b45582d) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x2023c4778d1)) (.fork (leaf 0x16e2644b893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xdf5b736c)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xd619431823) (leaf 0xf15db256))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1be36c6789f)) (.fork (leaf 0x2022043e841) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xba56d236)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xf61bc3582b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xde19c27847)) (.fork (leaf 0x1d22a452889) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e23b4728cd)) (.fork (leaf 0x340580a012223846010) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xd95ab248)) (leaf 0x17e2ec4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1a233c66891)) (.fork (leaf 0xde1a433827) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1422744c821) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x19a2744688b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xca58d240)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1be3746d85b)) (.fork (leaf 0x1021c437831) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ba354668c5)) (leaf 0x1de2c4578ab))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x17627c4e89b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xe45c124e)) (leaf 0x10d1c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 14 7 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x19e334658c3)) (.fork (leaf 0xc217c2b81f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee3cc738e3)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1e234466851)) (.fork (leaf 0xf21a433865) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x14227c1081f)) (.fork (leaf 0x15a2a4528a3) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x15e27c4888f) (leaf 0x13766727e))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x122894)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1a233c4784f)) (.fork (leaf 0x1ca19431845) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x79072)) (.fork (leaf 0x17e27c4b88f) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e639c728e3)) (.fork (leaf 0x18628c41803) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xc157b2f4)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1be3646b897)) (.fork (leaf 0xe21b43284d) (leaf 0x10e615428))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1622b45588d) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1de39c678af)) (.fork (leaf 0x1aa2744c895) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xdd5b3364)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 12 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x19a3144684d)) (.fork (leaf 0xd619c32863) (leaf 0x12b826))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x10ea1b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x2022043f879) (leaf 0x12263d272))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xb8569236)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1e636c69893)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x10960b414))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1622a453889) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1a224446889) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x124898)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xba1340e80d)) (.fork (leaf 0x1822844f891) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d239c718c7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13e84c))) (.fork (.fork (leaf 0xc214427849) (leaf 0xc8589310)) (leaf 0x10e1b9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1b235464859)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x11462126a))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x17a2ec5a8b3)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b22644a889) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xe35bf24e)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 6 7 (by decide))⟩,(bitC h 27 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 14 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x19a32c6284d)) (.fork (leaf 0x1be17c2b81f) (leaf 0x12a824))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1422744a81d) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1fa3746a89d)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xb4561234)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b635469893)) (.fork (leaf 0xe21a432849) (leaf 0x105e04406))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x620bc1682b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23a4738e5)) (.fork (leaf 0x19e27c4780f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x123896)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1de37c6788f)) (.fork (leaf 0xea1b432845) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x12620c09803)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1da3a472865)) (.fork (leaf 0x13623445883) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xc4d82302)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xde1ac3384f) (leaf 0x11161b268))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x14227c4e89b)) (.fork (leaf 0x1da2f4588ad) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023c4748b1)) (.fork (leaf 0x16e27c4b893) (leaf 0x144e82502))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xe05b9370)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 5 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1be344678c7)) (.fork (leaf 0xda1a432863) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x4f01e)) (.fork (leaf 0x17e2844f897) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x20220438861) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xbd5732e4)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xe21b43584d) (leaf 0x10c611266))) (.fork (.fork (leaf 0xc611421803) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1762bc568ab) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1a626c49883) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xdb5af24a)) (leaf 0x2023045e8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1c234467891)) (.fork (leaf 0x1ce1a433847) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1822844e821) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ce38c638a7)) (.fork (leaf 0x19a2b44888d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xc214426849) (leaf 0x121812)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1b634c6585b)) (.fork (leaf 0x1021c428831) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1de39c678c7)) (leaf 0x15e2ac5382f))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1762744d88b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xe5dc4250)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 12 3 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 15 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d236464889)) (.fork (leaf 0xc217c2d84f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17627c4d88b) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13783e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ee3cc6b8d3)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1c234466851)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1c62cc51883) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee39c63867)) (.fork (leaf 0x15e2444788b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xcf597242)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1de3446788f)) (.fork (leaf 0x1ca1d432863) (leaf 0x12d82a))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x6a054)) (.fork (leaf 0x1be2844f81f) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x2023846f8a1)) (.fork (leaf 0x14624c41803) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xc05792f0)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1be3646b8c7)) (.fork (leaf 0xfa1b43582d) (leaf 0x10de14426))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x2023f44087d)) (.fork (leaf 0x1762bc5588b) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1aa2744a893) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xdcdb2362)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 12 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1da374688cd)) (.fork (leaf 0x10218428821) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x2023e47a8b9)) (.fork (leaf 0x17a2744681d) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1021fc3785f) (leaf 0x12163b272))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x11b806)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1e635c69893)) (.fork (leaf 0x1d21a432849) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x720dc1a833)) (.fork (leaf 0x1ce2bc53827) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e23a473869)) (.fork (leaf 0x14224446889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xd65a5348)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x19222424809)) (.fork (leaf 0x1c22844f89d) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ca31452865)) (.fork (leaf 0x19626c45883) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc758730c)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1c23646a859)) (.fork (leaf 0x1de1bc3582f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x17a2ec568ab)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1b22644b889) (leaf 0x146685508))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xe2dbe24e)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 14 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b633c658c3)) (.fork (leaf 0xbe15c2781f) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1f23dc798d7)) (.fork (leaf 0x17a2744d81d) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021e434859) (leaf 0x1388c0))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xb355f2bc)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1b6354698c3)) (.fork (leaf 0xf21a433849) (leaf 0x105603262))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xde19c17827)) (.fork (leaf 0x15e2a4538a3) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x140850))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xd2d9e33a)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1de33c6384f)) (.fork (leaf 0xea1a432845) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e639c718a3)) (.fork (leaf 0x1922a444809) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xc3d802fe)) (leaf 0x1ea2f45a895)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe21bc3582f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ba3544e895)) (.fork (leaf 0x1622b45282d) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ae27c4c897) (leaf 0x144681286))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xdfdb836e)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 5 5 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(prev h 13 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xd619c31843) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x2022043c861) (leaf 0x125643274))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xbc5712e0)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ea3746a895)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x9611421803) (leaf 0xbe16c2784b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1a625449883) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x12581a)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1c2344678c9)) (.fork (leaf 0x1ce1dc34867) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x7a0d40e815)) (.fork (leaf 0x1c22844e891) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1de39c71867)) (.fork (leaf 0x15a2744888d) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xcb58f240)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1021c434851) (leaf 0x13683c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ea3946a8c5)) (leaf 0x17e2c45788f))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1762744d893) (leaf 0x14968b514))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x128820)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 7 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x19e3346588b)) (.fork (leaf 0xbe16c2b81f) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1021e43b875) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xd613425843) (leaf 0xb155b2b4)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xd219c32829) (leaf 0x103e00260))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xda19416825)) (.fork (leaf 0x16a2b4528a3) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19e2bc4888f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xd159b244)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1be33c6584f)) (.fork (leaf 0xea1b434865) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x610a212422843084)) (.fork (leaf 0x1be27c4b81f) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ce394718a3)) (.fork (leaf 0x15224444809) (leaf 0x13c848))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x11e88c)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ee3646b857)) (.fork (leaf 0xfa1b43284d) (leaf 0x1348b8))) (.fork (.fork (leaf 0x103145) (leaf 0x1da3345688d)) (.fork (leaf 0x1da2b4558a5) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1de39c5786f)) (.fork (leaf 0x1aa2744a815) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xdedb624c)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 0 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xce19431823) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1be36c6b89f)) (.fork (leaf 0x2022043f841) (leaf 0x12363f272))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xb956b236)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b235469895)) (.fork (leaf 0xf61b43582b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1021041e821) (leaf 0xda19426845)) (.fork (leaf 0x1622a452889) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d239c64869)) (.fork (leaf 0x1a228448889) (leaf 0x1418d2))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0xd85a9248)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1c2344678cd)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xda1341680d)) (.fork (leaf 0x1822844e899) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x19a2444688b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x120890)) (leaf 0x17a2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1f23646a859)) (.fork (leaf 0x10a16f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x17e2ec5b8b3)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x13e2744d893) (leaf 0x148689510))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xe3dc024e)) (leaf 0x1ce33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 14 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x19a32c4684d)) (.fork (leaf 0x1021842f85d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17a2844e81d) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1fa3746689d)) (.fork (leaf 0x104a07) (leaf 0x11f637270))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xb5563234)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e635469893)) (.fork (leaf 0x1d21c434865) (leaf 0x106e06262))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1d239c728a9)) (.fork (leaf 0x12223c46889) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xd4da2246)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xda19422825) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x18620c21803)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1d239452865)) (.fork (leaf 0x19623445883) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11f88e)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1bc3584f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17a2b45282d) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x145683504))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xe0dba372)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(prev h 13 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1a233c6384f)) (.fork (leaf 0xd219431845) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x5702e)) (.fork (leaf 0x14227c4b81f) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1be33c4f85f)) (.fork (leaf 0x20220430841) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x11d80a)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfa1b435865) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x20238440861)) (.fork (leaf 0x1762b4558a3) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x142854))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xdbdb035e)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e234467851)) (.fork (leaf 0x1ce19c31827) (leaf 0x1308b0))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x13e25c0f817)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x15a2744680d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xcd593242)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b632c4d85b)) (.fork (leaf 0xf21d432835) (leaf 0x11762744c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1a233c668cb)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xe65c5388)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 12 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 8 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(prev h 15 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a221d3ca0913d90e860b4826887371a8438243978d720d121cac009138e2864518438d92aa255c100438b90e621b4108434d9436292a1a4c8db06910d2e483890314ad0ca619488c10693237c10843458d42255c34443378e1e2b8c38443338242048c105432f95521d6a195c86514890ca652388bd03ca2302180c36106ce082a17fcecf1dbd09f613e8d2e85fb09f469642fb84fa34aa17cc27d1a510bde13e8d268493092462242f58492310a179c24918810bc61248c3e85df092461e424f849e30da176c24f18690bae1278c3285d3093c61842e3849e30ba12ac25518310b5612a8c1685a7095460a42d184aa304a167c25518210b360058c08858f09fc5d942c184fe2ec215ec27f175d0aee13f8bac857305f45c8425d84ba2e0215bc25d16fd09e613c8b72850709e45b8425196c60a0c1288b54856b0a0c5a842b194721fc2157ca1b0fda262a156ca3b01560a9620b8112853f1c3c56a870c853b0e440ff42998d3a1c3214bca4509b60b9c1a9428d822e28ea144cd411a860a063f782e9148909f669180011a4900be51d8113005e046201cca43067200e41a0425b97122e2c12cc5cf148d0956606821f181d093e6158c2d0d4d092e60d8a911839092661c82291875091e3008a4082132fe45fb8a89179904165f0810517c5002e0058bf317c22f8c0bf800b04ae09fc5f9810917462ecc5e2800b04fe05f45f9810917ea2f645ed8bcd17822ec41448ba082ff2edc5438bb882132f8c5f08b9914fe2e6a005c28d021209fc5da8257174e09f45cb825d170e05fc124824b049e0954123800b1dba3b6c58b400b80162c92123c2471665095612c8b3c849f09545a5424b849e2d6a124c24916d505fe12d8b78821309fc12b817d04ba09e45e48bcb176e2ee45d98ba3174a2e645cd8b9317022dcc084825104962d4c5aa8b4f168605fc5a0410996c62d745af810905010a3613f825702fa2f745ef8bcd050a2f145d98ba505132e445c48a7917150a165e68bb7150a2ee2141c283167e08645a0428384962d0a140c649147509fe5d482231755095e0be827d172905f613f828104ae09441258b6516ce2d7c5a98b55169e2d0c0be8b40850309e45ba427f84ba2e0a13ec27d04f2096c5bb427d84ba2e1213ccb6d00062dba12ecb7b04362df212dc24904ae2da2124c24f04922d62127c255049e2d2212ac25904aa2cea12cc25904b63b6c76c8b1484b7002c5914259848e2cc212bc24904a22d5a124c24f04922d1a127c255049e2ce212ac25504ae3b6476b8b1284af002c5904255848e2cba128c24904962d12124c24f04922cda127c24f04a23b5c76a8b1084a3002c58f424f848e2cb2125c249166a092c1278ed31da22c32127c00b1635092e1238b28849309241258ed51da62c3a125c00b163909265958247946e2c9a005ca33163100260048ac9001508fe0048ac7001508f60048ac5001508ee0048ac3001508ae0048abf0015001e0048aad001500160028a67000d08a60028a65000d088e0028a63000d000e0028a61000d00060008a5f0005087e0008a5d0005086e0008a5b000508660008a590005084651c8a3514a5082e51b8a3314a1080651a8a39149d07fe5198a37149907f6516800a83f7276400541f9928e002a0fbc807000d07d6402800683e7200c00341e79002001a0f2c7ff000d078e3fd800683c31fe400341df8fee001a0eec7f5000d076e3e2800283af1efc00141d58f72002a0e6c6b1000d072e3578006838f1ab400341c38d56001a0e0c687000506fe3428002837b1a0c00141bb8bda001a0dcc5eb000d06d62f480068367179400341b18b76000a0d7c5b9000506b62d88006835716bc00341a78b5a001a0d0c5ab000d067e2d480068333169c00341938b4a001a0c4c5a1000d061e2cf8006830b15a400141838ace000a0c0c55f000505fe2ad800282fb1564001417b800e155c0024179800e15540024177800e154c0024175800e15440024173800e153c002414d800e1534002414b8006152c00041498006152400041478006151c00041458006151400041418006150c000411f800615040004111801214fc005410f801214f4005410d801214e4005410b801214cc0054107801214bc00540ff8a26002207cc4f9001103ce27b800881cf13c400440df884e002206ec423001103661808004818b0bfc00240c185fa001205fc2fb000902f617c800481770bdc00240b985ea001205bc2f3000902d6178800481670bbc00240b185760002057c2b90001027615a800081330abc004409783120012045c187000902260c28004810f060c002408582fe0012041c17d000902060bd800480ff05e4002407d8296000203dc0c1000901e605f800480ef02f4002407581760012039c0b9000901c605b800480df02d4002406d81660012035c0b10009019e057800480bb022c0004057810e0002028c0850009013e041800480930204002403980fe001201bc07b000900d603c8004806701dc002402f80ea0012016c073000900ae0178000805300b40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x17c08945ef98fa1c6c63f45ed886607fa08cc119147515ae10c880f0b2a15aa14cc713053117ae19b81c30e2e08422f4c8e511da295a2f3ca49157612da2dbc5b716c10af615e8bea89fb13f475245e589fa3a8a2f1c2bd17d9096e12d8b8c8b4b16945ce45e1832a065c14e405194860114028833a8a7f09c41378a4304160b2429f83408bb702ac153825e8bab08cc54982368ba71f6c46243699b2e0da46cc45d1999a1d8c66745cf9bd223846f545c9805e082a2e2ca43067202ec19d45c38e52083c10885c1800a082a2decd0904aa341a2ddccdb19ba33346678cc1155632e22dccd9710ea3662272c8e714ad0cf619e8a42891b1eac3bb43798c161dda1acc4e5139a2912166ca43068229ac19e42c1948a0c1c20985528573237446c8a56850b0b24246846c84ff27c412bc893148d095652087ae849f1a94382424b948606640d5882c84930d64522417d843215aa08ec89b112e0802082ca3b051a29f408e41039b2e0de46cc400b849616e4124824f04ba30a412a82c10572002c0be825704fe30245fb8c0b176e0a140818bb917f218445c5410397222e940828bb9176e2fe45fb8b991736040c31c8a3a820b2ecc5d08bb1178e2f640828bee85730ae45e082cd02122f52160c2cd02120b045ec8bf10016302a2dcc5a718a5092e6338c650b72315412545b984ba309417682f505ab169c628425d85aa16e415e8bf104ba0b045ed45b9980e0af45f58be117c630145fc8a8b17ed0af612e8bd717aa0a1413cc2511779097612882b91785094615e85b90b76097413c85b704a116ee12d8b8e8b7316945cf45b78b6e28ec5af859916b916de5ae806916bd16d668a80071a2d16c66a780051aa116be6ae85af1aba0c546af45af948616bc6ae83211abd16be52288111abd16b62d68a3b1c36106c70c45ad9c32106470d45ab9cee131473c44fd89fa292a2d4cebf047e3b02163cec700123b22160c2b9178e0b1c2d2825717450ae616085a904b60ae22d4c5a51741169e6238a410d8631222d2cb99015a2e6a2d1cbf717f219e433982108b43212441f89948b3f15c4316459d8422166e111820a8b1b0b8418d82be8b13292c44c85488b0b15dc37645798d3a1c2a2b6c13b041515a6000830d0ad1159e43b85668ad30b1415f449f9cb6127c72e456790f608422b2c89f0b8e16fa1c3c38710ea290a2b1c709038606b41084561948e157c58288c28abf22ec52341c38e0a070c384455d87120dfc105452d8a1214b42adc52b0146082a296c16b0a5915666f48deb11de291a2abca4b13d62c144f9429d871e0a722aac7ab0ca5154e52283010416016c1eb40b7877202dc1df455187f2290a2a7c6c31481153633182108a7f290c136826f04e6082c1bd853f14a9152e109821503fd151e5218341007211c423480c50a8d1526502894b13e9151e043820a8a8b02d4105454384de057411b454182de097a29fca4309760df41a0453d842a023229dc4c3086211a229cc48d091e082a29bc885111a084229aca470fb6241444c8a050a5d14ce52388c115ee230a0d9ca3b0cae06cc329453186020cea297c8bd148d14b613782668a57097c13280830a5309c4105452793961c12292c6750a4719dc52b4521933e266c4cc899d042219bc3388a568a3f396c4d08e5c8a3323ac47882108a2f08c453b8234898b131452445158452123c0af82070315144e491893114ad01a6034859d1489144616f83cf0775143e33d867d14ad14362e3862c87b322ac1ec44f794821afc3a8877889e7204c1004025804a009a08bcea70a163aa2013ca410f2213ca012c027004a00dc27b811b147629ec08b44fd9d3e3a845058a46899f136c26743eb94821e441f544f789ee29043c884f289f71c34568870a89f329043d3874b0ef913de2078a3a89eb1e443bc44f394821aec2f987ab0ef513c64d189a914ad13be20189ea86af0d5c52244ed99063262275cccd04ea333a274c6b90735139e4998900899f0b9c1af411b823628ea265ca410d761e02263c8c5148d12f63f689cb07f9075e52181d703b620ba256c4ff046912ae2528a548903263c57d899288ff1afc23dc6910d1111e6745823b1d1911ce348820088c3396c72e89af1362084222fc7911481116e08e8a3a88b328ec53d811688ab36ec6e844539c4a08ac713444f9d56113a20ec41d1d69113e20e8eb2889b266c4cc8a56883324fc20c8a4487531ae435083a88897286450a8a568893290c0f381f51059111e3c885f30c5d110e52181dd03be20b2220ca190f6228c20e5c6e903961b9a21ec7e303ce07ce4c68b0b132107960dc8211148607940f9882c88771cf434441e583720792213c6bb0f421c5438644258e2a1c6452b442184761082211ce5b09223972210c4b90912134c27e441f948620bc57f882c883b3abc11e8eb0882b1a944c544118ea61d441004409871a27aa201c8a7080506c60d88200880f29043c883eb8d760faa201c8a5040110063828ae50e0d0ec61d88a4287ff1b9c57286e483cb079410843fd948a218457f885e875f1e441d743298652291a1f5c74b0efd0f963d5877a87b322a410043d7948a0d6c559835686b70d6c52243c58e96292a1dec23d0a310ede21a83b3855e292a1d8c80b0f9e20ba1d7c90d0bfe18b2185c42b096d0c16185830503fd0ea610f87430d1e) (ReplayFast.packedGroup 6 0x2a404885248eb700f40ce86468eb30c9419381fe8eaf25444a982008eab242c52342cb85961f74521474f9bee37746df8dc88e8b291c482852e8e87290435d878b0c391cfe52086c70c1e09e239dce3f1c9d0be671a8e1105f11ad66f68dfe85ef0bdc6ef46b39b8a377a358cdc51bb11abe6ce8db28d5b0a246c346ab9ae2361a2dacd711b1916be2da85ae8d53334c673469399a633b2340cca91979170e6548cc2806300c463a45bd98b631d22dbc03118dd16c662d8c6e8b570bdc35a8dda85ef0bdc3598dc685ef0ba43588db485d30adc2de8d9e856f0a242d88d8885130a2415b82e905ee34e2144c2891ae50ade2d382b70d5e33fa2d3c3050d5a33a2182c2ef0d563352177c2ef0d5232fa177c2ef0b6e32aa177c2ef0b56326a177c2cf0b4e3212167c03105de31c2018c2e3059e3172006c00f001a08640308305006116761a0894087130e2443c888106fe16722d4c721040e170a2d2ca410d8e1eac303877688771b144a7821f0d421a4c21d447f843e254c3a8847e89fb28ac3b542ed94561a02128c25105d90a0e1288be7050616a45ff42e384a20b8c2d28be888f311e427e46c388f21b0a35bc6b70d851ce672c8e688e6b395c73447339cb2399a398ce571ccd1cbe71d8e4a8e5b38ec724472b9c120bf2392cde71bf51c0e6f28dfa8dfb379c6fc46fb9bca37e2379cdbb1ba51bc66c98da88dcb36546d446e39b2a36aa370c2f31af909f6679827c8db733d413e46d39996337a368ccc919bd1b3e6658ce08d9b328465a400b8016324217ac00b191d0bb65f382e284a30bb41288bbe85db2eec5e942c79d6e0b1a16aceb71d75032e0658c78856b032c63b400b8196002c63d425d856a317a065c6cd05aa0bd417680cb04ba309a366c2b518c51b2e15a8c60858f3ae4163441d9d5a107227ece9d09f91b0e74d84fc8bcb3a642f246b99d2e179223cce7508f11ade73984788a8b39c42a245ad9cde151220dce6d08350bf670b82fc85f7385417d44539c26114c2d68e1e88a7114c71546b59b861ace6d886b19b3616f66c285b1851235ba179cd3f05e50bc669e82f085d734ec17545af9a6e0ba2144c2f70b5e16c469a82891a8916c62d88d528b5f16bc6b0427d9a0a09f2168cd0305a10aee68082ba8b6b33f415b42f78d5e0bdc2da8cfb0b7a342a2dac5b51a311abe67286ad99a21aae65d86a9994e16de64b85ab9902169e63682ef859e3162171cbfd05050b3e2d485a705de0b8c60f8bfb059d169e2d38c4a8b532f942d2cbbb179d096e5a7825a85ff2d3412d42c785fe0b1c2d48ec4858f0b1c76642ff85fe16942d48ec28b4b0b1c765447988f23a242d58e7e88f311e474945458a8a3a1c2d58e7c8a8b11e4748441b88363a142d58e7a883711e474742fd85fa16b471142fd88a638ba17dc2fb0b5a388217dc4531c590be617c85ad1c390be62298e2885e70bcc17c82891a990be62d88d5a85e716bc6b442f185e20bcc1448d4a85e716c46ac42f18b5e359a175c2eb05e20a246a442f18b62355a175c5af1ac90ba617482eb0512351a175c5b11aa90ba62d78d6284fb09f417485bd1a250ba62da8d2085a30bf416885bd1a210b462da8d1e85770bec15d85bd1a1d0aee2da8d1c856f0be415b85bd1a190ade2da8d1a856b0ad417980cb18460baa15ac5a7189d0a0e14182f105d20b4461042838b4e313212dc2bb0b4a096c15b8283056a16da20cce8106b23a0a1a0c419083628ea15fc00114860d0401c8545057d09fe281827e8a7b086c052853c829f087c0cd816d029d13966f48deb0ab21392351c001102e1fa43e4469f948e172c47288c08af31c4c2bc437994821eac1bc458d800216322c2c7170b0915961bc8a408a93086c2b2447b843e11ea046c21b01520232292c21b0a7914862a48a4a8a1b26644cd85250a4108ae11588e5129112f62fb850c888312f452243b788560eda004c00908810d1610f8344872f087c1cb46978c5e2b5c31a468d8176031423646898f6e00244e8893d1461116622c811a8753255c1d446878ef62902061c22301851a1600087c88d0708ec4ef423d847a28a2336c005101119ae42f8a448cc71df4520465f8ef2290232ec8c3148d196e45f8a46872b24c41ca465980020afa32bc8c1148d16ce00185b28cab20dc5214653906a290a328c8611489193e4318a448c97087c0a74429845610a2324c21b01190ce619c8a428c8f08640184303800a0c0a0c5c229031512de25b8a488567087c3444007800e0aca1aac355148919161a08a42867f0cfc521433b8676290a321c82d148519064178a42847f08fc517435d86ba291231fc353148918ee4f78a4a8c7327cc5254627801228c2310c9eb149518763bf8a408c3727d452545e393e2292a2dfc9ed1495045608a8a3a8227044c51d45838cb228ea24bc21b0b7d124e3298a3a85a7195c51d42bd8ef6290213cc777148105fe249849714a9012e0258a430b05032e16980cb180204245fb8bf9180619a45f18be717a209e45db82471771032e2f182bd17c62f840bf82bd17c2178c065827917a62eec15d85a504b60adc14185b7056a2d345368b4e82ff2f345e8817f04f1032e5db80cb17711846520877915d21df2302ca410f2213da18dc31b064607fa300ca4b143a1d2c2ab45f981a603440ff44478afa111a2f8ca3b054e))) (q (ReplayFast.packedGroup 6 0x25466608cd69147398c2d641ed808207b40db48038666200a294c26f0a511c1e34e89cb0e0e2ba438548319146177c24b417f824a049c0bf8332897f12fc418477992961de44c9494f948a092455883568ec7286c2904437886e1d8a4a4c595128f1af44a2c57102f9250635e856a927f24342be862e8a8314242a0493b82ae06da1f2c3e5148112ae72d8e5d093e12aa477ca43098214c2106c8ef0982290a104c209041a295249ac0a70c912356253820b135e2352498c5c500a2082a496c8b71c8924a62e58210924b183c3068200924709643a2491f82262a0c08a491d8e360cda489c5c70fa6080227aca410f5213d23c5c145023e1e2c52048ef91de290a485c28105ce23fe4ca8ae3131d23f605583be91f7016c22c48f78f1a1734316473f8e7e2902477c795008614fa3c5c78b0f52197a476c003079e082a298ca43061214c2472c15304de145a470c15b045d2356001821091a31fac34248cf92a21e02133c26714f6098a464c295045d1e0640987808a9f153c25b48c784aa1e9446342af93960aba462c8c51481231e055825e875f15f41d7473f8f4a1cfa462c7a50e85076e05581148363083c01780b70415060e0c181db0361230e6c08a451b42368c2dc8d6d0d55230650e8620841f28ec09080a10231081e63e8c7f040e083c10548bf882e22f605583b88a9b19842a648bb8b2e0b4a204c125024e2952113ca4b143a1022112c227044a11a2428c6070d82213e2c9879e87cb182c1f2483984520842395c2cb05ea1a12365ca471072196a2d7ca410bfe184220dc84f0e550be6428884f05f10bfe17f841a88a7213c229441988321b2a144c8010b5d096e20c880104b60a246c642eb90020baa178c80105e11b8640086e0856b106415a425d88320972018c25b083200c2065c41901950ade20c880104b60ada356c25b0832200435642ef8832096c17745ab84b6200420c85aa85d3096c20c880105d236ca2dbc25b083216da2d3c41904b6169a182c25b08320c1467342cf8832096c16742e38832096c17141098832096c08446cd80161b3217bc4191002096c17b46b785fe1ada23cc2ff08f11b0e17f86c28a8b0bfc2a245ad85fe16b2397c8510e5d1cb6428872c85f7213c17d42fd909e382c17e48b990a238da45bc8511c7122ce2fb85fb04010b2e1658a46916305bc32548ad83fe0a7417283b8891b1234520487b948e080444287cf0a5d16162758cda8aef16142bb871710f5229610887790fc6264244dc36308522952446c91b047d222e3f48804910f196c5798656910b227444f82009107287431dca050c7521fe51d80c9023121f6376887b95c21ba21c4cd970712366243bca43007a1e52438ca450b2e272c335486f87920f4452a486b861a0c4c0ff486994961d2c50f862090cf2fe43348bf68eef14240b8826089f329043a58a4109f21e9c573877690cb096c20c82cf09da17ba1b1c36306ca2952431c92b1201218616582590a5d025604a852e90bf29242648191096d216e0498271046d21660b1804709a206da42bca41057a1874303841090ab0da46c58d6b1ae9214e6d08da306d235ac355473985fe395441687390d8616b4424c41d0d72113c42642f59016203c100400b88320bd44298c6903e221240054853856a002a0f8c1f118a921465248e31086a38ca20ccc1b02ca307217fc4191491096e12d857f05fd20064008a46909f383c41b8e0c909b3af4163484984ba032a3f0c7e1148d211e30485910f3d2116522832b03860e2a3fec7fd13252106030883f8076191a41ec5830312124a41dc6650cce295a41ccad7098d015601280550c8d20de48e8a46906b00fc32347fd83c6262a34dc7130d360a7a31dc94b0c7519563fe865490670dbc105483189722952417c713042120b67318e650846393472847cd8f9a1a12141cc870bdd09466e48ddd1be104261288109050520ae6d088299aea362a0f8cc7d03e231fa413cde907aa37aa412ce411ca1208651d881f8156044a40ecc7d0e5231fa40dcca5195914666f485191bd520260b1846e900f131c0dc852e900b1f3c3424803813e030a400cd31059634ca3fbc48b0fed1ffe3ed89688d171a2c15947fd959e194a3fdc59714751d961598200835b37846fa4193835a064c387456382ea05340c9856280c7018c3b240e781ce29523fcce531cc51fde2448a548feb32b466047f18b2e11023f7c575040115be2b7817c8fc30d2410887d70cb91f0e3c887c28fbb14240b885da8fab06ac0d0862e8fa321fc43e8a56819b033406781fe8f971f5435147c99486132402383388f8f098c54a82648f8b08043db817c8f871aec3c147c18ea61ea43cf84108f7f09e457386628f7b272c12747bb8ae605f23dcc26f02d21dba3dbc6c70d8a08023dac19503fd1ece28687790f6315dc34b47af8cd6193c0ef85628f531b0435f82008f470cdc38c871508951e7e2ba817c8f3310bc21681fe8a4b0e440668524831b055c0c6864a8f2b0cec557833e8f1f09c405182628f0b25344a782008f031f443424767929a1d9a3bfc29b14a91df628586208ef707fc2a5814e8ef326744cf82108eeb153c27a477184aa198a3b7c267150209a23b5c311019e1d6a3b3c7d30d4517b621885ec85530a841548a548ecb00ec067818f0c8d1d8e17286588ebf07a40f6820a8a4b) (q (ReplayFast.packedGroup 6 0x1074426844f0d7216b47318e53125a38f44de4acb81e22682564c0490415194e52189170ca52b1e16285f8958b29143f18a8095871eac42b4abf953a2a5c5488a48952f103c54b8a3a957b17e451d4abb8f5628ea55bc0450a6128360ca84b70c961a9c50646f98dea1be43fe4a97881a2a5c2cb8a44956b29043a98a4a9567103c51d4ab1925a394a556c8171032080254eca9d14952aae46382bc953b2a7430d47b5832e1ed2554c6ab154b1aa414448ef9486082c02188ee809b01343164aa386120d8c52a84d506b92526105830100860d0a2fec5fd1032252254fc6b105f12a7644c8a469503165419543c187822a041e141f583be07d447f4a9b994a13ac65689509533058c54c41f783c207dc47f4a99852a216a54bc341081a29144e587e311fe07d43284a9195760fc2547c41314fb03241f843538bfe29f20a7c15b029d078e1538217000a0a043f181e3148a1034032830712f60d6c1a981d306ce1a94294876e951714a413442e385c62a265db82471771079e0ee81e711fd2a1e2408d8e950b291c48b85cd0abd20263d68a568773130c40440a983fe02a41dc4a8382c208c2171c2e30212219c5f14a7f948e24142634a7d8f220af235ec8150d79194e2b986529227291c36589130a65264e4c88afd132500de01b804f067900b601a802d067929e61648285152611c24a6c3f3129920e61e788eb107122f628488bc94ef17f43dd48bf85ce142445f4a7394821e34308455d9b2e15746cc4a718576335c6754a6d9b2e233c6cc4a6b82b211a215dc80105750a26400828885a3200416846db90021b6a13ec80104f90ade40082b68d5b200435642e990020ba24acc3e307d20ee22fac5f512b129a62fa890d120120e641c820a94cf0b6432c4a6581a6017c32347af948a24cc3d74a63949210ac126c4c3096d090612682410ba92986041820a94bf245c2be862c874f292c44c83a694bb292c450862094b70584247846e94b3173c6ea481b99b616ec2e8881a886b10d45244a538b2228924dcc58f1371294634e871d0e19274640c89d09103365c4408d98949f1cdc4624a4d9cbe398428f8e3d0e7528fe72d8e5d1362289a419cd971b32040c419470f8e1e1c3403483590c7d1bae3768acf0dd51f860ba81790fc128f63c3879314ad28e62c787170e1128de3aa89050f910ca61948a46946b024c080495384de08d2494c08708e117762ee8492865324a419448038126200a23dc95308f528ce139826d14a928c604f89a0945f09bc0b58266849329141ae8a73049128b66cb85371b3119d6055840f077108ae338822a8cdf19bc33a8460900333e43ce8cf6819720040658a2b18e5032e0658c8a945731f463f8aa318d128a66d783931b59289e72d87bf1cb928962fd87ba94471d5c3b24a1f834e0842509c5f3147510e61098439116128461178a0f954e08b2506c35909b6264a505ca4309820b1419c4a07902a15ba501c197108127fe3018607040125ee5228065082618fa0f7c1ef03d629524bac5c7092d019e4ba897b00ce030a4feca3b081e00ba4fccc870bdd27de73189f39bc2394c6fa89d5125927c64c48e4c87f70fec52149ef8f9e047434249ed9332273e6f88df30b9e375435845998e261a5437540698b3201a451d498f859619124a6c3f714a91b4e44c86d2911733341438cce8da7281444546cf8da61b3c6668ccf198a2aac65c4941920a226448041b58c5e06d431648b9939613a245bc011002e0a74170840d0771222e52585bf15e2186a397c2470cbd1cb651d829d081e02dc2e442fd85fa1cba175c2fd0e590aee15d82ea856b0ad4645480181963232397c8b70e5d114e45b8e4685e7114c6f68e0285e30bc440082f31afd211e1788d7a89030bc46bc445388a622e217dce0705f50d4e2408a451326263c4e7828106a51af635e884690b30a5442c4841818e2102405c80b11152356206830707e1220e4418a4a8f9725343e5475b949628144a589ec862f0c5c3ad438380be0e0a467c8790aba220441c48979152233a443c57512811efe25488d48e7b221c523442d885a0e3c17285688d7f1efc520468f8e7a1a3c35f82b28f2b1e545214767912e1d9a141c2830b7b10642de49eb9476027c08c49e19436186a4efca090bc5277650f85e293b71d042df49d9940a292a4ebc7db148518ee5258893143618ea4eace0505f5274e2cb870493a316543d749cd8afa15fc19c49c39126292a4e0c3630c8926e638b870a9367018408d49a994760464538811a8837106c39649a59ada35d24d1c4e310bd0e0e063818f107d0dce1b9838314a9268651d811914e6116a033c06700da08ca4cdcdf1133322e4700845293171e444b447478e8e09e24c3c12f0cd228ea1d6c3ad1ba925ee03a807b046525d60388077046518ce3188acb0c6520be38b882e8e8f1d243a382009007008400f80190a52200a4b8cbf917ee04bc4338a3a92d7283c11f4969857a2bbc32f43839b2e0ddc6cc43739b32365c1b983830d6b29142dc8a42870f365c55e8d9886ef0e1c1bb8a4485f31ad417c496794821aec3d2861c92c7290415e865f04aa2bbc13244f3902a13ca4b0ce3d1c81193e52289330b2e193a4adca3b1266124a4acc933102324244804321948209e456e861c862b0c8418a8a451022290a060c0c1041501ce11780730469) (ReplayFast.packedGroup 6 0x28244ed434b8696144a313c7ad0c4d069e0d3862a95af29043a58966959b1ee42ad4abb813e082a134c6a704d12a7e50a861a8fbf375454f47cd8fbe1f322c5c2990422162c2f547498e922b324c9c69d1362264a318cc69157506660cc863095ab27f4569c0b70a551f4e29787d3116520ae6c18a45148635b41b4882a959f24243164acd8bbe25d255dc5b715752b2e2ca817c8ca715143294ac5904e082c55fcde9079e37aa55dc4ed0bdd214e6c18a451aee362c42945138a26240255ac807071523b66f48deb104e23b428c415182ce0542555c7db0a5d2a7628585208e5328cc3b747218e421ca4108443982ae10e254dc7d30d9507de66681f7199d207e207881e952f05ac0c546f982c61ce20fcc1f90df218c2424c91710f50096012884895131ab435749ad9bd20f2c6f54189831218aa4d3c9a7135a295a542c5950e0929364d78210945321e41084a0d89e219b2432ce4d1ca2293235cc6b9089d200626f83628e73140c5028468822f045c39c41e383c62a2443246af94521aba12dc1e31512200412d46f394521bca22aca2908a900c654480308d5b2a240f186ac85df2a240f182ee8b5728a40f18a89100216aa2dbca890b6d169e54481e30b4d0c1654481e306090b3e54482ce82132a2408444ed83c613b2366c1e30d99002e0f1800b194232da17bca2903c62a2440082f6883b045c20e444f822e113a4fcca291b6d27060f18c9e9347078c64e4943945236e2485c06908b1160628185be809b1604521804d0c89160648b85810c5921363f689949093014c323404d906e01323fec94d13811ebe04f81148df320dc19c469382b2192a33fc03f01a60032236c03f14c904ae151812b13d503fe0b3864a81cf11b4073846901fe11b2174ca4307f21f2215bc1e314522a2415b86af05160ba2329c1170d862122314c16f118d16ee34982ba8b3b1a9c3824585947624cc45d40c180f2013c060455f83661eba29bc7db14fd05460a8864a85db292c44c89de851736041c38d82850f331c2dd4283871614dc52284db063a0b9c206835c83f318c4566863483ef0a2c143820a83c7324c10b8c9483a332e466285848307011419d40998132292a0c0ca41057a2aac55d4099948e026430d88850ea2290206ec471152611b204cca9d148e07d4524861b11262a5c0ba817903023a546ea83931b5a05140a08e6b1b7e37f46cc81f71bd6085c64981e71d52118472680050a3614745208ce30e821d2c3638ca5197213ac36686d104fa18a45e688b305c610640658c9f1962331466d8cef05a20bc40f1855f04b2268c34382550f5628ec0558099153a292452086c7028a050431488b303ea060c30d81810726291c4498dd502ea05e426087410e9632e45e681e313461a1c3d58a3b0df21eb43d0825505c6338c74a82191b7e37f410b80050ca615c4141862f139607e43fe859d0d4e250c3b782ed0cfe14a204cc02f0226046455f85290a56037413485050d4e07443fe8c69139631cc5228d8313f21bc464e845515361bec67582bb108e363c6d28db91b9a37846fa89d505fa1cc435b841d109a113c35c85ad1cc6394c4968e3d0baa267404c890b154519fe09a867e934729043c8465383c6338c5208741042e1d2c65c8629179a0b8c0a2814111661b1c5238a4903ea2a740c1861b0302130474a88931baa0e4c10c8dbf1bfa1a1c12a87ab0df228ec3298d6d0ae615ac1414653953a28ec06880ab09d6085c6498ca50d9a32e4368827d179a0b8c20c80cb193e32c46628cdb19de0b441788a971d2a36b40fa8a49030608646df8dfd1b3207dc6f5800509021b942b884550bda18bc37d865313961f8c2ca87fd0ca21a9c3b78a0d0a510a0e0fb8deb1b5a07d46cc84eb1926329436686d104fa10640658c9f1962331466d8cef05a20bc46c186f108aa1bec52280d1149217b43298847057633ac54d8c9d050627e462a8c73134631a2506c05b0ff304d408a46539b5a39ac52481f51b3207dc6f58ea902f205d42308e4d148a360c6c78da51b7237346f08df513aa0bf439886b7083a213422786b90b5a398c729892d1c7a267443e890b02c615a450685f883c7338c520874109d6085c6498ca50d9a1d2c65c86d104fa18a45e682e30832032c64f8cb1198a336c67782d105e205140a088b30d8e07d454e861b1d2a291c4498dd5072636b40c08e6b1b7e37f46cc81f71bd63aa40bc817508c2393448b891b122235b424086e508aa1bec013879114761a1c3d087ad09e223fc3f181e31b0631a46c78c731b4a27e46dc8c9d1b9a2a6c6f08ceb1bea0aec4ea8d7505fa362c3988da10d6e36dc20e8dc9109a37742278df10d7226642d684530ff118a652086c7153a07d452481830c362a5c0c0839307f20fc4064824714761eac34381f703ce1894314855e830b14a42ea4183862a0c7452289cb158906060f38e951ad6290c0a08dbf148e2ad454e81f51b3207dc6f58ea90726224c6ea8653062a0bd40c18181030a29146c18a85122e157c3218acf0c4a290434382550f5628ec0558a8f01922b2a567cbcd1482085c64982e31c9a05e40ba84611b5a39ac6fe874b1972338c5674653948e07d40f38652959f329436684190196327c65886cf09d6331466d86db0dc21bc422a86fb19de0b442408d8f1b4a36e46e68de11bea275417e87310d6e)))) (q (q (ReplayFast.packedGroup 6 0x16b23d9c7b30a1a172c31940678126019a4a8c16104150aee656895105750d7e1c688d0817702cc05d835e946328ec0908a308d3309bc5cb468b8d321a2a5cdc0b3017609225ccca3b082e247a4a7c367129d066e0cd81fe972f058428b487580ca104c4bd887506bd202e4aa880a972b178c58585be972728ec09089ea836328ec0648a3b054e02ac20781b095bf197c56f861c972317fc32f4b8f9496252c30042d199ae0b4258fcbf917ee04d44b88b1f16692aa62408aa891ef17ec47b4b8d80e6082a5c5c13504150b566ee8d7705a910161fa840515210d661ac8a4882fb012c0be4b899b4a1bca593cdbf0d61174655285d1164d275e2dc8d6c8c83275c320431980d229da170c31905c12e1e5228d810b722b725c2c14d0a312e0e1fc88d4970314646f84b7b96f60ca25bfca451b060da45994b7d86921c9c15c408f811e07fa5bdc7d70d952de620780c91521256e4598a728ff71fec4ad4afd9aea2bf216acd8b15f10b1e16a82c696ef1f3c3a24b758142046a5b9c0690ca12cd659a8bf88fe3291449c87f096e3245c2e14871948a1fb449c8870966f132459b4b6f8b2e06ca59bc047166d2db62ca8a2496d70a043f6867496d30c9458e875889cf182c2734b679be20bea5b2c59305f5157e5228a3b0f5624cc2af4b63908e363a3c2cdf305f51d963db87648f031e143c0820083c3078410845c38b96170a287cbf90a1e2fda21cc19508712d1e6c18a451aee2d1c6c58d6b06d22caa127c7b7040216543d2824e85d3290c18882e8909b286c4264b6194821d043c685ae96bf1a744c64b5d854e02ac2078ad286ff35b45218b2b13f2365c6cc837f0d551c7e2e3852e8e3b1c7438f8a5691ef245c2b988f696b701a438540df81be29525acc1090b612aa66c786499b4a270223cc0a50c910bfe7218e511cca16b423c82d5058e2aa417f84231cbd2d5e6b58b4693db1acc4f64b1796aa14a458b820a96ab03645a9c2db07752d466f18df4969f103c5a6c0ab13512d2e2fc85f096930fd42144b478b6a2cac4fc85b91b061aaa227ce5f089d2d1630689a6964f329417784eb15491fde01b87f6870328cc1c08b2693df00844a1c09f0a551d262fb87488b5316a463e46db9026052c4f742f18db60bc213ec27d05e11b8636d86e0883b09f437042d5883a0b52379c9430de52d0e4a18dce9383250c6e642b5856a2702065c0cb13810b4667882d0934732244d14aa3954629124e8c9d114891c3e14f870e95572aac5234aef95de28ea572cae51481201e4038a468fc305ec3f04a538d8e294a369c6d314951cae0a4814b0e550036063800c94ef205453b422b922208aa527ca4f14812146407885085630a0415845938b26291a5a0c4a109460cca528c9990d6637c24d3c90510c5246e51d840910fd23ee51d812311f515be3d08a5088db161c2b7428d934e39720c7c05b026a0a32068c313031d026e068808f8136023a182c91b12d50a261828288831f063c2364b1f894612841054a218f2e1e2422647af963e396a313ca3b130e1eba2ddca210c4d0136026833c8257335c2dd4037825628ea016c02d006e116259fc6a715cd06860d08696964f2c9c29445c391be1972276c4ed0b8509466df8250967b16b422749f99b4627e259dc25510fd2ce63d28320966f0fe41a145e597f204d45fb444f88f20bfc20e85e505aa113c1634b3597ee2bce09b8af292eb25d41004b299412292a53ecb2914751aa635482888b37396c72e84610952129c2cd499d8b461ab248fc91f147526564ce87e3132928a62078a7c91fb103c47e48a5854e044a0bac17b02ea05e4452425184a2266243cc4531ca50dfe43c837f0512081c354cb190d51230e6b68a43148a360c1b48adc9103365c6cc888114511efe3f4887083330664316438793621efa060c9f9070e230a054ca3b0156103c2848a4505ce22dc05485f900c20c7c06084589667362c59543d39bd237ac1e5c3cb07a62952598c22904152cbe67782d0960728cc581483987aa20e2596cc87134502a614e80a88b5316a463f4b2b9b4227e2594c2a705592c9e1bd8a32964b0a8400342099bd237ac56283d307960822591c36106052c865538260963f2bb472e4b1d8bf224d2546c231151a08ca58dc4ed195d274e3d589d2963313b43404b17810a098a58ac999162737c4588cde91bd6209c41c4aa98bca113a357caa90d5d2c3e3558a6d0d5d2c366bb8d8a907323c441c4b0384b217522cec59d04c52bfe3408aa495fb362c57dcddd15f336844fc8dc886df365c1b78d9890a7214c4fc4aab940a2aaa060c35b01820eea390ca4505b60d841ad420798fa31fc10382230e412bde6ee899a857733ac15d408f811e192257aca43008a0d9c19e4af382722952578c0ab0be10cfe19f8a4294df140452a42e185c219623feca43060e1ff2415c82b13f10cfe3228a6f067d169e2d3828895df0344053811295db129c254820a95d702ac51982a304c11a6e3d2869a900f1f6c502880695cf09543d288c7154e02ac13045939b9637746df89ce862f02844d4405f80be031c18b417d8b2605f2006c03d0019247e055891e8c8f00f43234a078b0e281a572c7ab091a2bac15e46ad8d5a0adc3578ae186d235aa56ec6ab0d5d2b6e3e788d083bb07840ee84c695b3290c1fc833893b7247c51d462b9496) (q (ReplayFast.packedGroup 6 0x7fc2f68692964307a40af81b6920302ac545480585ea20121a8c8a1125620641a889011212291a12fcb2104bd2efe10b862086a3183c520434f86a20d3c089479f8d821e7a5d0c40106b212da5cec06b04152e46337828c957b261c06148358022003c0348597157a20d250fc697036a287a3b8c7410f1a1dc25bdc59713960e6a4e3c0bd01b2119a004c9c7001124f64998bd8801324f40044ab3848e17cc5598a908c6b18d42bf4b6d8be62acc5f743bd84e612841de4a5b8502255436d480985ce301a247ca5b155e123a2b7c6bb053215bc40447bb901e1eea330c5f30b96245c33086378afa1e4431b427f84fe292a550c2010b221f123b4c341069e0ff215ac2b518fa032c12e8c55154231fa3b2c2750ed10b5e16b8a448cd305043b241538cd2054a5a2ca47122e2dea44ac895168929960cd8a6496732ce45204103820629124bdc97b14810d7e0a4835e92b7256c5204b3d94362f0a126c24d14912cde1c98bbe86df0dbc5224297852e2912583c4dd17410d9618483648f8717cc3e14adf972229024d3c88f134d2b6e5ce8a4093eb1b1c5b649c986222cda2e1c5c3148d16ee4e485ba85ff0bfc59e489191222b6a29bc537148d26fe5258639160e16fa4b4c9f514951e6e3628bde89c7138c524423f937e08fa0a7c433029d0c7e4b48a4080c70c7c03143058f360c12501cadf1481202e44e880a86470c8c5014749912a1d2236dc1450db527864f08a4a89df05140a58a4b143613ba603c5090775301616f84869807152c5454af195e228ea5a6cb4d1475300651d82a717e91dee1ec877a97ff0b2c233463f86ba00d431f4bf5947602ac4fe49438fca23fa022ca43008a2fd2160ca2f177a250c1604b5796ae290a5fec4c1007127164e2868297f7252c4f041998f2206625e0cbc114950bee4e782fa97eb0d9c3ca4bf38b8e13d25a3cb47149529d6522835b14ea0d725cacb9514952b0e5618a4097e329043a0895a8deb2bb447f46539cbe3a54329460784de07a40c545559476164430385548ddf1bd43774bef848e17fc1f84bed842e1d042a14beb8f221aec2bb4be98d7616625e7ca05179d258651d84170229045e74a84530ec6258408b4be7948217cc5394be58d922902205ca3b024e102c08c407f8a52082c28b807f04cd2f7e3a883448e8729043a0874297bb37cc4cc42d784920d5c02d806104160b5c0ff426b84de09aa1c2c899148d0136166804c870309bc138838106fa0e141054ab79486132400c801b156d21d61b58a3290bf073c2f346a3871a08041ec86a286370c6c43a44e389c60c2442f4bdb8d9212da535c4c314d52dd651d812116e90936271824c937729043db837885731e843d682b8846b0a3c11a47658d421d92033c2950a52019c0ae85168a77058c29d496b937625aa59ece4d1c8639444328e6516792f66406894080d701e403583be903732b40e88cc71035246635386a504bd0fee48c83fa917b0a7445e4a97841614a454b4bd78a12149421c88ac97ab0b9445e4b398f6e2ce25e9c39301920fe45df4bd189fe0ee25e7ca4b113216fa474c57d137a1bba41dc8e910752f2e2928b86862f28ec0908316851332e4144428d851a396a2ebc9390bae235a452ca3b014a22925e4c091119129960ff875914c92f1e48b84bc978b10ac29c83b8974f180c35f4b878bda2e9a31ec341015a18f451d80c9025226a255ccd6b170d0d56522835515720d6a2edc1690bb52306525874b11812f0e28580ab016d2f063a58620951b085c3a08a8c94bb292c50d8a5c977f22642078a9092d7241c4b54bbd8032006c00e82c090fb15ec43e4641948626f43204bb7945e082a1dac3b50ab5123e0b0848f08d50a5e20b829694fb292c5028bb68ef710443be40b1804e28ec03280b10ef60b8453e814f0bf11dee218877a934f20344d34bbb8d32019a3e1c7ab0f8523260b188c8977305841164bb78eae16fa5d5ca4b071a2eaa5dac15b0a2d2ece0ad81fe9763230c3584baf893612842044929925211a25d6c16108d211ac25184be816b0d5c05a863e97231e445c84b8b842e13d25a3c4110b7d0b861c782e086df0d841b74aef88aa1bea25dc92b155a2402182c9bb06090d9625d836505992b1e0b4820a86e314a41b88a3290eb280c0ff423f8f2608fa1b7c2db06b9040e5958b4706de040c0fb8aa4817720bc38840b1863a009c05d80b10ef728ec03284330bf229f21d3ca4b0e820e9a313ca4b0e8228245ca40678a52019c10540bb881a009c3bd8a3b00ca29f41538aef015604543c882471496181405d814f158d054e51d8627171502ee51d80d309c6019405d82a70596290c52f89170afa171c31788750c4e04d404e820b02a617e25d5ca1b0aad22d645a88d6829f084c0a74ba98126030a5d3c1ff0a96053a5d1c9170afa107a4bdc791174521d6521897b10ea0bd432a49dd94961d2c4ee45f5955a17d20a1c529028628ca129c5170462096452f424584a6091428b4ba39166197a48ac26f04e223ba11fc915047d24be305892f17452e962fd838c974713cc4a049df94961d044ef4afb93322bec6f84ba18322298a3b1ca4b11261d8a11fca01047d2e7e043822c973b1e442f98686849b0644126419b833a066a32ac655148509ae0b4826a8ef728ec03282a71731054e0a9877a8853049c2144b979cd6) (ReplayFast.packedGroup 6 0x2a942f78b1890cf28ec5f088670b6d30ae59681f102112df652282db011d076e51d82a703b5241e5228307120d25be4b789730e191ffe4de87fe8e3b04240138be280cb019438245758aea290a265c7910995167e46e871d16f90dd645987910b3d0dc61b883750a5121d65978c2a86e321d41b845e98bd220ba04fc2a304ee027c1324ae594821b1c5724c4f8b622c62152c065054912b652a8a3309592c8e1648b22955f11bc557846a989b32e42758cc105a121264248a4698972264525455f9476182c2af410982122cb44d18a2b16b131264628c2298431b34610427d801616f436781d104f900c646280309383369c4e04b439b4e2d0a379cda70de5211e6d28b428dc7211c3714c1d908e3642240c4810dc52fbe2408d90856b0ad46584681856a32ca065c0cb196116f60658cb28017032c00541e383c61a02171c2e30b7910661718418821304242de404f8bf2013a0e3c435038d20d65f78a4a86270c4c41a4805829620123a3c74714812ace2ff8ab2954327fc5504669829619a244ac80d11291e2e3c58a408f071aec3d087870f052dee5bd8a408313255c0c4441f8982107a4fcc9f914911b263648a4898270c946094bfb97f6292a605cc1d14751cf639e8a488f8f1f1c5254bcf979e292a24ac21309290ef627f83bc97bf05245ef471782821c5a575cc0b1495040e081882a8223043c088810b020e2baa1afc14506bd004e1c8801282db084c0b6402581a600925dfc435177d1da61ac8768960f2c1c524436586ca290a4fac80f13e9157e2af8a3a96ef291c35e811d16ee0802431c80d10c51e2e2fd878a98431b3c610427d965e09f2610cc2104f91cde39b80cb083204245f18a410d7617cc3d5879105791cde005873719621b3c671841c988b24c40b181b6918b042420c473799c610746228a41194a1cdc4624b33997213ac5994c4785920b32622ccb9001613ac36842098a0625a2102c209040608141e94c43887222b2620c94b132930fe3628ab896f71b142464ab98f562dea177c24709e90a261778288876f2ae452141c78856071c1db4c3d939626e20e3c1c71099062635082ae830f061c0c44c3b8d4211fa61cc0bf08dd30de13883868ba3272c51c829904210a262e88288857f0b1415f45c192e217942e085a2986b025c28b441f948613142be841e939f1acc4e7424f9396093a349c7b50d252986405820080db01b45304c3385b602f41dd4c0d817e11a25bfca3b04160ccc0298458963b095435f493d85961f6c17444038c1624f21afc14b08060d7a585c2470d0d27e626181910bcd262e2be81b481832dfc0608b2a8d931374606436d8d92179a047ca4506da0d72027c29d011d00d601a804f08b11d7651d80a100d626a203cca3b0156105c4d0807910111aae59589f905161aaa00ac21704aa1d742ad4013802a004c58e4543948217fc4c543a7852a150a176ca4b074e2c2c1764871871a292a18ac315063a21c2618cbf917ee25c43398a6c985f28ec207811891cf37a44738dea93bf292c44989de985b08ec5194c2b9b06291437186f115c21202614c2c90415294e1b6887482470f64113410182460104080409d813a19d2297ca47155628142974657948e158432b82cb0df128d640a8a528c83048451a452f8c8214ba613ca43008e13241fc83110b89309644c8a469377290420889ba984731a42f78c169843206c59747978a16188222ec45d08c62b622ebc8df0bad136626984d914a90d061a0893313b518c6318868080db028c03682648f1310d428589688dcb1e243cb8a568dc71b8c372828b1b1d22ee45d8a3a983f29142cb89cb0d8a1edc52289330fd22ab433545b185c616c260ec0650826276a447ca49099212da408c88f1021306e05980bd078530664b885e51662168a3dfc7bf1489305e6398b2c887f10fc72d430f861e19623e3c94b14b916763e3859c982b096429a470986b2137435d87089827290c1fc8a0a8e7b065c531465b8cb61cf43204c118546246a5fecbfd148529e653c85289667331466d4aff8c622bfa03dca451b0216e4599406d80da01ec1df4a67948a299c1ad40bb8d7602ea607ca05148d241e206836e9207241c481842494cf0c24524499f933e1a740f949958a1618e20c6c94b132905b60b6818c92a7292c3a88a5c874309bc1d048b182c2254a3fcc081036d157e52285970abd1cae4aa87e90e551b9e2818b948c6b28ec02c87f883f318d40fc44998afa1b9a0aac2c314cd03fe0aa80fe892b056c458417f82fe125424c84088ff702b405582d394761eac30587fa8367080417a89f4835706cc16981ab0421303621585e6861713041854c0b91321d6a604ca41042e0de435d4c07858a14ea456c50911592e8e1a0893315212d7e3d5825505591d1e3d28746959300840118a4506120c0416e84db0491271651d860b126606ca1ffc4851c990ca60b2816307fd095e0bc814d02ee140c19482571495235e5d18a428c830b2c17445758aea19023cfc503148e22645ca4717823e13cc3cf45878e2e161c385488993622d7a393c8890e4e27122ecc08b159115b62ec88df11ad037e02780c50ada037a5a0cb410811037e07980de94d324cc4068a6897df0e3452e4bdf9496227453e4025864e0092053ca3b014e27f25e2c07317890e0e19383829787135c2708a548d27))) (q (q (ReplayFast.packedGroup 6 0x29146348b2b06fe30c42db467198d22f3465c8ce3194a17bc013867094a736046528c9f0bde19ba377ce4314a6147c53c447f8f221aec2be89bd064225ec23f86910ddd334e58c84eb154933467218a52999f16a4666c66f15b932f65298a7988a629e264ecd81148a327415b4865858e0be44328cbc8e670be439944158fd20e344e58414996332c435c4ccb8d761e941904b0f93362f744138b0f0d611f0e3e18a3a999319f427842ff8e6a0bfa663c419184533167208cc39ca2194e4968652965b1cc4596437b9b7e2aa2181c37b06052dce10c8884862f28ec20783168fa31f445b94cbf993e27ba65ec5450d7127de4fb86b88e771adc39d4b2385b62c8a227cab11cc616b437e899b083639042298e51089d27de2d68a1313ed0f4e1e9823b09c907c60f882e2909f2c642f746098c12213a4d2cb110359211e42389a5170132ee5c48c75134b16e44d24c65947603246324b2d8d6e2d9c5964b4b8dfa2d441758b4a94f31adc53c473b8e760b1a0f8c1f1182d228e51f88a2996f377435a8af8806304240f88030996b37245ef4cb38e6a24b42118e4c9963266c2d68e41105932be72089a29957360452286f113ae120203dca431ad601ea5efc7031bba106c3688b4b8e62275435b8b2d956229e61638e630e7716b435c42f39be20bca399c73b1cc1114e229873294a7114c72a492d925a1cca4d1c92d1ca923666f18df68e07378438146d19bc237da005c00b0da11b3636686d08d9f002c36746b79d2a1ada361ce950d851ae674a86b890ab268c525459f91b2167a419c01116951dde3bb8a488ff31fe451d48059066291a1b8ca5306e10d4e1a98a408e2f29e45204669829220122d3c1470cd112562fd85a6885f10bc24a42a1828a2f7a149c60f0e2d09de42a8a12827707ac14982a1027609da02cc059020900c60188b2c9723115437e4b01906e0fe42ba49ef948635ac4f7407b9aea01ec6e447a78c161e9c35f4aab831206ca338cbe304ea2aaa146cb910ce20a324a2ca450ca22c04195446b859611aa2d3c6c11289030659585a7018107160e281b699432f4c3134aa99ad6290c5228d810b722aa2641c9b70d0527be6ba807a8eef13043644771854e1dda347ca470d1e17cc641468f9476292c50487410f1627bc3b880ab190617dc3474c8394961d043c58c8281771a7405d468f99020e34347899519410a961528a3a8e9f37543a74ca986c61e523a7c74f17023782633cdd50e0637846df8c849703211c6338b428cf32fe433c8bf6969728ec055840f169526665c08998994f0fe45144c9597f22fdc2f2867916210c361868ca68b4f2f8c2d34b1397f22fdc2f289990cf22c4a509cd81148a2d8c64a4771854e284c3b84ca7808e13441628ad899470e4c3134ca18d4e097a2d3cc310b4d327e6bb8d8b018132764eb8a8884eb333c13a8ccc9937008c010855c8d6b05340b986b4993305e40bd86b4992f006400d855c992b19244eb8c849927292426e842b13f1164e2c98998992310140f74c8f8aba2b7262dc7cf116527be4f789a2823b047462d4c8d98fa198a13bc277000d322e2768b56904328ec207882098e71aac6e44c2b98e630aa644c9b70dd131f63a08a4a904328ec153882098a332e463e430794860c1c1b38c5094cb299451d4c8796562d0a45dc5ff117521565b18854990b35d46354c7d963631f24c3cb1b09d90456114855c814328ec0508987022931ae60e8c6a99071814640ca4b110a189a4f7c89f0c4d268e1c68600921b00644f748bb91422432024c033009211623fcc7ab117503ee07a80fb0ba91aa629c89a286eb05040a283748cef05743fc466f997213ac354428d8cde118433b828c98ff2d64527c7ab17c527060e8881b149e329242ac64910aa270215dc4eb057531f66608b5789d629c24e7c9cf1331247e51d840f123d00ae5f28c7d07ca00ac0148a3b14820d4c2078255147602ac089487d81822d5a2ccc9bd0b3220bc43e821098fb29043c84c7b886a2972392cd771b06214c6c58dc91686378c39282eb1bea37dc63cc5cf1baa377263bc2550f4a09925bfca3b018e2dfa5f7cd7517dd01960348064973f0a540b184c3157706440f645d981161764105481f903e28ea34dc6bb0d352aae2d88b19154a36045228add18620ada486c90d10c52a066bb85b4882b287420a49cf939e291a046c2150119025e04b8b9e945b29144e58a8091032aec5454833922e2aaa265c4cb148117662ec80330235164e6ea85928d6b28b44408a4306d229122aec8330aba1ad263acb8918ce1bca638c5f30ee931be521820b060231461fc8c50950709bc5414c6d8a1228ba635c6491382319e1458d8a98cb28ec20988fa98c7142c1044c61947602ac0174c5f947601841564c4794860d84623427b8146141413d82648e3f291c44f871e98bb290c1b082c90679316e27987cd0401162e3d586bb0b1531660b5848698af085c4b14c538a4a07fa069ca3b01a626ca24cc9bd093129e60a381490ea625ea106c20d0702290a537c2710a7229e2526c255057928ae27f8a6e934710ac06e47dd8986058c06e8467086a140c4f04533948e0474299462d8f3a0a5431640c5818a119a3bbc0ab0fba2a9c3bb412d8f5e04b4255498d931a222452642e385c62cb44d18a2b0b613146021879492df1c644b7868297c3) (ReplayFast.packedGroup 6 0x99c1518a6f070225340c141a1948a291c52081750ea61d440888893097637f42e78d81194a2f346638cad0832032c40d8c4d197233042758a4919c629c45b186cf05e232ac65d851d0a3638f47358c691c9a0abc4e58ce71436278434e884d1ada27ec6ba81a11b162f8c0968c550bde19c40608dcb108e2d445a586fd05d6275472d849f022e12a458f899b07120bda096ca45148e29040ba8ce71ada1d4c3a88111112612ec6fe85cf1b0232945e68cc7195a1064065881b189a32e466084eb1492338c5388b630d9e0bc46558cbb0a3a146c71e8e6b18d20dfc6df88471b921bf45a88b4b0836275472d849f022e12a44d784a7163e266c1c482070b6e333435941119b0232945e68cc7195a1064065881b189a32e466084eb148229145238a4919c629c45b186cf05e232ac65d8e3d02ea085c7358c691baa04b42118509145e30a41398a49025a05d410b8a410a1228bc6148a45148e10b421580ab1b0232945e68cc7195a1064065881b189a32e466084eb19c629c45b186cf05e232ac65d851d0a3613046348163050a009c66b8be31bfa16dc088427398aa17bc3c886bb004e16c45f1866f193a35dc64f874f1b962d946ee8ce71ada09cc2ff83e9149a2e72139cdfd1b7e32f2088ca45149236fc5098e3d1b0210e428484230622085c7358ca519ce120c6b68a5304ce04446e4827306e617bc6668cde825b36046528bcd198e32b420c80cb1036313465c8cc109d629045228a4719c629c45b186cf05e232ac65d8e3d02ea39ac6348ce71ada35d46338d8b0dca29045228a47149205d467389cb0156103c28e851b09820c443a88753042e04b46fe85ff07d20f841f785f50f221aec2fe8a4d04021a8c5fa8c2f103e1fa41658ad300d225144e6833f0a0a1a5c1bb8af2825b32945e68cc7195a32e466084eb148229145238a4919c629c420c80cb103631340ba8dbf142636045b186cf05e232ac65d8ce71ada319c7268dd50a3a146c71e8e6b18d2106c159802717c60dfc2db8dc917f22fdc2f2812d17bd0ace6b68e4d1baa38f46c08a45194a294c1598dc917be377472d8e5d19ca12a44d8881d05fd1b9662a85ef004e19c4060874f05d636fc357cdd51b9237747268e3d16ca1ac455887350d6e0b1c35c85ad1cc620b472d8e5d1c8212a44d888ed05e504b609b812c8d1318c435744bb8bfe242425d41a1948a1a240d0469f9cba11844b68c3c8b530a74284842d03fe152c04d8bb682eb05d452083210d75120e2078483090a1cf445e417594822ba40ba87910e2e18442fd838c8acf1aec50289cb053230ec4c48a1508021c342ca84251226238c34f821083f7281419082a103f616fa0bac17514821aec19043ff8856286c23a820907710efe4fa89170fb6202c38f42b3994a06b43688de91bd6209c6ee88f10b5227bc6e441fb913e1eda0d0ca450fda272c2cb85f31272175c32881f50ace07ec2a682110dca06820baca41148e0ffc50281750a122b9c0b789be82eb0ffc523863b148a272c0558a41081e281457487ad132a16fc1508ae707261a9c1df8b6b02ea267c0f982b3148229141ff8a47140a265457386a715d230f2159c2110b9623c44ae895f056622cc32f8a21122215824d1cca5198e32b420c80cb1036313465c8cc109d629c44d149f7997e37224f7c66f193d268e6df8a1287ff2f545208bcd083232940658cc710361b3c6568c4d05e232ac65c8cc1148e15042ab89f714360954055825f1c7a13ac3c88d81148a338c5388b63197637540b78a490856108c2078ae90f560954735865f0b5e091c6fe881f17ea2c446df86fb1426106c0d689d5125a1adc16386b90b5a398c55889a307fe390424188bd133600a46ee85e71b9213044f749f781562f5471e8a4504aa291c2a0825f0d4e0abc7268a41179a106465280cb198e206c3678cad189a0bc46558cb9198213ac7358ce314e21e446c08b63148a32ec6ea8ae90f56095432f85af048e37f45fa8b110b361bec20d87310d6e36fc4fb82c697ab29144e58a4514822ba412a8a470156150412f86a713712a6e21681fe8a83142c2ab4511842e28bc12a8a05081e02ac5ce8393071e0a742a08219002a10442888a9a973b02ac2078bd50a822b4a4dfc7ab04aa26fc2df8393081e02ac5738bd5016e05ac2fc8bf5173a30ba2a0c0ab0a823352189c509145e10b421c842b01561304537820b0b3a013c0cb831299cb393471e8ca513aa2ac466187350bde325c3378add19c9339e3a88753101606ca672c6b117ba39044168e510d86194c1638e5b1cba1ae44d885450a321cca661ce4d1c7a2ac4588859b1336398c7208e3d1c9a166c6614a6193960e6c53045f5913217d2670c7570aad062e137818a8e3f1c7c10042ff8cde0bfa66fc6b311b2275465e85cf0dfa266c66f4cbd9baa319c358841b17ba1f7e7208cbc85ff23b41c486fd16a22b7420d89d50d662ac44cd82ff022e1f7a66fc41b022d113e46c89d517be296422749ad935a12aa144cbe314762f340d686d11bba37241448c9e985313044b885e518521aa2144cc95051133761a48b4499b7290c3ed89bd11ad336635d854299af1e4435d802706a616bc12a82170a8214b466ac5f917e9333e5368cce94f3252c46046ef835a275417e86b105f237744cd86ee86ff36046b68cc7195a33045388d751b16)) (q (ReplayFast.packedGroup 6 0xaf434b8dc90f5a1e841468b4b1bfa01cc53b8a0713f6237437b8b450dda26ac0e6823c845f32945e68cc7195a31a462a85b119c617bc64584190196206c5978a410f222b5c3378d771b7e31ac52385cf18421b8c60e8c7519721aec38b8a491cd6009c5f18a3b0a36147472684eb1c7a03041c68bab082208bc4488d8310a61c944098dc91bfa2d2c5a88e5b093e275458f81170d5a29421d7c5b70cf22c4219fc3cd077907de65c8d83194a2f3420c80cb198e206c6568c690b6213b40ba8c850d9e0bc43718d75183a31d471e80c10cde09cc0fb833e86af28ec02d803506ad07d645186b8831f051c3a68226825f04bc0c7820a826b28ec02d813512c1079e52387e511b6079c0fa866d135e1b2c06e8503058a2ecc557412f947604bc4f5438797f22fdc4b885e50ce60e1c06e8aaf059225421c3c97113260e1c4a185a283ef32945e68add03ee3264114888b133909ce6ba8102845f224c0c48272834b0a343d8859a80e715f427989411242122a02bc4c1061228ec0b18c07034a068c3da822f116201cc052825900ae00bc1d78c5d041512463c88a470b86316c4c541039b06362c081422b84561092245c4251912295a238c2471476105c12a8773091627f42c0854108e22d542954477886211da245c2471476105c12a877313fa1504619852a80eb01d444d448988260b9c45e44838726224c45f447d95da2ffa23bc2c505c1113e3d687a109c90ffe7268e3d179a27541bb8ab1056e398c2c98cc486ff27ec54f43778cf21794661434f9186168c57f41f7994a2b7464d8c970aba07dc1a743318662119a099c13314a90cd6198833508d104b6634812c822b1bf44cd841b0fbd040e6528bcd1656040c64c86310b4625c408a434f92e20ada19fcdc919bd0bfe5e6886680f305bc0b58c5f00f21cb217bcca50bde334a168cca504ea2f82159c26f0a29094628482e7081a2fd403c8c5f069e14e4456879902de121a103c5f918bd06d672d849f154a2c7c31840c18182292a0d0c2550f5628ec20780ab0bf22b520bac4eb05a1030652080c10e96332a060c0c11476009a095cdd51bba113a088c9370b7503065208175148e29140958a4702221d8c060412b99ce290a088cc69179a044462a85b1148205d40608a47060a1e445f58dd5148a36046528cc7195a1064065881b189a32e427581a116c61b3c1788cab197639ac4e58ce7025606d46b68dfd0df6338c3388a531b96211c6df86ee83fb1aec1a941118222292421c81751482142406087510ea6291452389cb03fa37f43b385890bea10443db89890a222a120fecd81194a2f346638cad0832032c40d8c4d148a291c5208a49197213ac0ba81a116c61b3c1788cab1976339c6b68c67139604442848217145e36fc5098ce30872375406087511cd61e4435d8305004e2f8c288837f14720a6415e8dc911da0e242fd86ef110a2b742908aa5143218c42b3861317f104465e68ca5197213ac0d08c69022231542d881fd19c6294a0feca471482030452289cb02ea1d8c0888beb0f220c140da812b1bfa2f346528cb909d606846738d6d1aea36046638cad0832032c40d8c4d16c61b3c1788cab1976319c6ea851f1c9a39ac3a789d505fa1cc435b82c70d7216b4731825110f106d647385590a322fa44da856e82232f346528a45148e290465c84eb02ea06846738d6d1aea36046638cad0832032c40d8c4d16c61b3c1788cab197603043b18c671baa147c7268e6b18d2338c0138be306fe1d3c0958dfd13aa0bf439886b7058e1ae42d68e6310f236fc6e481111bba060658985b682571d9c2fe8410822332946e48ddd13362f746f48deb104e1ac44788cce818329145238a4102ea03046738a42818329145238a4102ea03046738d6c818329145238a4102ea1d4c3a880c113d2044425d8dfd1c7a36046528bcd198e32b420c80cb1036313465c84eb03422d8c36782f1195632ec671812b0302268c2f78c6918aa16c43378c9f084639ac3388dcb1b7e337a0c0ca41148a291c52481750d761e443a98751018227a408889e30256085c4e5897d12aa0e3461e88b30b2a15e41a486cb05961f7423b847d030106866638cad1982338c538412d98aa17bc627412b948a291c52081750ea61d4406089e9022212ec6fe85cf13c638f45e68419194a032c663881b0d9e32b462682f1195632e466084eb1cd636046348e4d19ce25541c68d6d0f6e22cc543812d18aa17bc3c885710b622c6434b812b19760af467186710f5a294c6e5884716961a7c14681b503fa2232096ca45148e29040ba8ce71c9a1d4c3a880c113d2044425d8dfd0b9e38f45e68419194a032c663881b0d9e32b462682f1195632e466084eb1cd6338c6df8a7108aa284c1598a4102ea1d4c06089550f6e291408887ed139639344f28e5b1cba22244b6812d13a62f8a060ce3d148205d43a88753179a106465280cb198e206c3678cad189a0bc46558cb9198213ac7358a471b0229146348ce314e22d8c65d8111112612ec6fe81a1084609cc6b68d751b1603045228a47148205d408881a11492147428d8206818331542f780270ce203046e588471b7e337a159cb4b1b920dfc5f1802684e706cc3f38668840f2924215889309820c4410b89cb19ce286c3f683ff0412223c60383b90f6a122c248848908ee11f405289971232) (ReplayFast.packedGroup 6 0x2a0c281820919ba25f44bb8587071902d648b857d14821e4431785cf194a2f346638cad18d231542d88ce30bde322c20c80cb10362cbc35d83bd0cde35dc60e8cb9004e2f8c38b813519ce040c5c08dc916a2360c7358c210dc631d4060831d147601cc26d842309d638f417b879114761aec526875119ce104c1f784f3025e02d40e642f79bfa07dc4ea8d6b022a06d61b48c2915121aca05ac069016904d652086110bf62eaa039c027148e290452481b5086a180418c81351bfa1d443a984f3042e030403983ef07c60fa425882f705fd0c6652081351bfa16bc3c842f7886a22642ff891714920c7450d88bb18f6254c5df82090ea624bc2798a3b06ae224420887b7043215cc51285ed00d2026c29e80b50416096431688b0836b009c0da8a4105ee1d2c52380c1026a37f410b87530ea213cc17fca41147602ac44c85ff07d20f8c1f78a490a3614742be86bb0f2208fc1a98a4d0d2e1eb43d08b5f17ea30bc33e813900d22b4c09b89470a0a29541c6823b06fe295a17bc1351bfa29042d78790836b291c09a8dfd113229042ff83e907de01cc06081b50ea61d44279892f102228ec3a982171436245c52484c3119a234c32b82590b9611e417f895513c60e343db84c708da0b2c3eb82110fba163434e898d0f6a0bda17fc20911fe0ee461b8a8c85ef0d642f3428d84120e1a0e6c753128e1f041c68890836b290409a8dfd0b5e1e4209acdbf148e2904524851b0a3a030418e8e4d026a37541468435096210c421986011cd606d46738a471c9a290452480c1063a147428d8dbf026a375414684b1086210cc21a86011cd606d440580731396290435d879112f6187439786a10f362d7c36b8b5a836b2f3420c8ca50196331c40d8ce3165e30842758cad1972330453886e308aa03042068c691b0609dc0e682ff0bf2009c1ab8be3075e06d20e6ce3d0e06106c65c81cd1bd237ac41382d111e2214c51f8cb4839b32e471e81ad13aa2ac40e68e41133637746e482f710a50a3609a8dd51b7e291c5208a4900e6130c28d851d1c9a13ac5e68419194a032c663881b19c62cbc6108e3d018232b4013857d0d761e4451d8be3178e39ac1de8cb9198229c4371845503ce339c6c18277036a37a46f5882711e228fc5ef8dc910a62a9464a8630836b38f420c80cb198e206c5978c21195a330453886e308aa360c13b8703083606b44ea8ab10e6a073435b8e41058e266c35c8ddd0b5a372473181b510a509ce71e8bcd083232940658cc71036338c5978c210dc611546ea8d8304ee1c0c20d8b631aea09cc18c41e7948228ec055840d0c3a1cbc30882550bf6317c5fa838d0a8222dc2a5847107262b4a09aca471482292450d81e7086a155c67387511cd6224c1048bbf086610c425884b5079a32e42e78dbf122e01cc26181630a361474060831d1c9a13ac01386bb0f22124451d8be30bf2094c6b5867f0bda0a7402789070156023409a825916da122c198425399c632945e68cc7195a330453884190196206c5978d8304ee308437184551c7a09cc2308dc91cb62d2a0f3ca4109ca1d4c52388931436079c104838d0ae61d444aa88b30f6e29242818e6b09fe338c2758ca5179a331c65683cd1972330453884190196206c5978dbf19ce360c13b8c210dc611542e7851b0a3a030418e8e4d1c7a009c3c8823f14762f8c15e869708261eb41468b4b1b92214c552863112e219e42f28b3519ba13545be8b3083cf291c449891700e6058c5208a49098611a416585c3077202fc2728ce70ea6085c1e68cb90b9e36fc28d851d1c9a13ac06080270d761e4451d8be31cd611846b580ab03ce2e9409a41e780e6058c5208a49098611a419683350182009c51d84130f221aec5238893122e0b2c2e183b9017e339c10b8a1b063a02ac09a877316da17841c883ab0bce19fc0f3835506b201a42f541358afa094c34b8a4d026a14a2230ce3d179a106465280cb198e206c6718b2f184232b46608a710dc611546c182770dfa106c1398dc91696096c24f8461163e1ad434444e59482291c50d855712aa255c45986110f21122e5208ce71436245c013879106ea297c51d8411048e104c3f583570de90f363a583bd0e921b1c5d543bd8e961e94190425b9c7a2d4435989d513362ac472081cd8e6a20b439d4073948239345e68419194a032c663881b19c62cbc6108e3d018232b46348c550bde15f435d87910b62322c735871715ae1b8c3378d77183a31d4523823f00e637546df8c6b04b60e344fa85fb10a60af434b8dc90f5a0a345ef8dfd07de073212dcbcd083232940658cc71036338c5978c21195a31a462a85b10bde322c3718a410f222b5c3378d77183a31d40398dd51b7e31ac3818a47197239ac0138be31c9a13ac71e825b1482009c51d80ab047e1e4435d857d07de17fc1a9893f113229343d687a106fe30bc33e848a84b737f420d8319047e35dc3c886bb0afa17bc62a8ca518d22f3443e810304b6339c5fc8bf70642155c33e867b0f5a285424543198e9e37244ea812b1bba08be5588e5b1cba1cd425489b10d6e23b465882c6839b0c645af40739482291c11f8bcd083232940658cc71036338c5978c21195a31a462a85b10bde322c371879115ae19bc6bb8c1d18ea1aec38b8e6b0afa393471e8a1b0b9e224c6df8c6b045e05044fa85fb10a6))))) (q (q (q (ReplayFast.packedGroup 6 0x133a02bca4100e6290c0608309098200b421584db17b61c5c3c883bd148e28ec44983e10bfe2b7c03a8605149a085c25d8509058100b65e68419194a032c663881b0d9e01cc6b686e119c62cbc2408a4114861304060830914760da471e8cad1c9a00b46ea8a4709d6015c6fe8dbf08aa01e465c8cc1016a01c453884b5086210cc6338e6b0cfe0a740ff841b014a152c04d843f15ea1eba038ce6b194a38f40398d6d0182290c1b48a4119c639340168dd5148e13ac02b8dfd147636fc5e684190196331c40d8b2f0d9e1b842408455195a33045388c670836029472d8e5d094a129c24f8be304e6272c03c851b0a3a02ac20b84c1061217bc35d87910e2e079c10b810300e2115c57a87fd0b3614a415182691371040e6638cad198229c420c80cb10362cbc6ba8c850d9e1b8424084551c7a04b40818aa51bd237ac41385b511e22cac51f8dc9025502d671e8bcd0832032c663881b165e1b3c370848108aa32b46608a7118ce106c6ba8c1d1baa39345f18a3b18d2315409685ef154a16d4595874f1b9227546ee8ab106ee0ffc39a82b71cb639742c986b1136212a472088ed105a1b0c43240a5979a10640658cc710362cbc6568cc114e232146ba86cf0dc2120422a8be314761cc45ef86b71b920b1c59586b90b6a16b45528e630c622ac433c85e5134a275203cc7a5080d015e6df8e6b00e600b467184eb148629045238cd919720fbc1f084c101820c2402b85ff0d760d4c38b86050bfa2d7c3518347131d01d652184c106120b241b0864480af01cc6b68bcd083232940658cc710362cbc6568cc114e21b3c37084811aea307463a8c671baa39345f18e3d018220ac3a78dc905d61abc6ee88c3154a04b4318804517f22fdc4b886790ce628fc5888b2c805b03040398a4306d2338c5208a47079a13ac6528bcd198e32b465c8cc114e21064065881b165e35b46ba8c1d1b7e192436786e1090231d451d84130a3614742e7889314363934260830917c638f47358057086a10c42198bbf13c217e4500802d148e29044498057086a27845008a1b0aae1d443a98431147610cc2fc837f177e12c47358bcd083232940658cc710361b3c0398d6d0dc2338c5978481079a13ac6568cb9198229c46ba8c1d18ea173c0608a4306d236fc32486fd0826146c28e84c1061238f41f084bb10560d5c6e4853f16a20bac6718bcd198e32b46608a71105637242ff8e4d17c628ec35d879106a61eb40d287310d6e0b1c35c85ad1cc62ac45b386b3118602ac55289630c62141403a402d9bfa02d44e581c7055e2134353811100f218c455285b5165637245a58e5b093e10fc25384a509521ff401682a3110101e65fc8bf70b4619ec66440758a1e08ec59a40579cd601d45208a471126015c0c484bb0ea616bc3c8405780e6290c06083090982291c44983e1121201e452085ff1cd636fc1e684eb1972146c28e8a1b19c62f8c1b48e3d194a2f342f786bb0f221c5c56f8a4d042e02940b18ab70a7e015c27f8209071a0dd412c8237051e06a4654405782c6085c48485ff1476104c44984c10772015c23485e705960d64546825910c219740cc89e313260d2203acdfd1482291c2e7851d0a360f3465c84eb1b7e02d44e581891c7a2f3420c8ca50196331c40d86cf00e635b43708ce3165e12046568cc114e235d460e8c750182290c1b486491476104c4498a1b1c9a13045f185ef0d761e4438b8135042e040c03a86bb148613041848e5b00e2082422b869f15ea05342cd40759696372459585b5154a18c433c85e5051a25541c689e31166165452685790b460d2400286cb12021a9c21e40719cb63974252849f02c6085c52184c106120454022853f0f5e2a3411a807100e904561f9894d146608d2081ce3d0832032c663881b0d9e1b845978481195a33045388d75183a31d432486fd08362f8c51d8c6918aa04b455285b5165637245a5825b1cb6127c58f82b6816b38f45e68419194a032c663881b0d9e01cc6b686e119c62cbc2408cad198229c46ba8c1d18ea030452183690c921bf420d8e4d17c628ec41582531b9205dc0bc834f04b5029620c80cb198e206c3678d6d0dc22cbc2408cad198229c46ba8c1d18ea173c32486fd105637245a882eb1b0639346348c55025a2a9446186b316ce2ac408b873505e61adc2d582c712e207d203cc22304ae170c165854680e7292c03980790856292203cc0730182029403c8a48815328ec45f83910156142412a8ae702de09440544079804e136c28482e7148228ec5238079042e339c3a58a2f063a147428d80a9049205bc05a4079947602ac2848a410d761e44190872f04aa01e457340b586e2099a052ca49016a291c03980c11482009c51d84130a36147418e86bb077a1c5c3c8843902c6136c4498a1b026a298c10b8ce70346029412385fb06ae0e341048bc4814b085c3c88a5f149a096411b8bed04e20dc416b83d70492029402d82dd090a2a2a05acbcd083232940658cc71036338c5978c21195a31a462a85b10bde322c3718a410d760ef43378d77183a31d465c802717c628ec38b8791148e224c2e78073084613ac71e80c1143639ac09a8ce71b06040c6df8b811b922d4405a85ff0bf637f41c681f713aa08246b58115091e06d205acdbf14821e4435d8717026a085c50d889300e6297c12c80b50452) (q (ReplayFast.packedGroup 6 0x126c548851d12990296520802f148e10d4300402f813600b4649802d013604c42718d81014235b46528bcd17c628ec5248a41148e146c4fc84d709c2068c0188cad014a32e46608ce309d629c46ba8d8b0832032c40d8b2f1b7e32140b68045083a120422a83111cd639340178dd501a213440798a3b01560a9c2078b2b1936325c35d81d303b21c5c4808c030226085c00082ee81e7372408a8dfd01e6085c2a58c0711321b9a052ca410e961e444b3402f826202840168073148200bc524409b948200b404d8131085a28ec3b8874b0eee04bc5238775043617ec42a409b9492053421a8ce314821e4462a8a3b014235b4098802d09820c4421884330bf2026c0a68131086a39340508d6d179a1064652804501963154171881b0dc2338c5978481148201cc0168e3d1436066452380b11126173c0c585571b022efc65c8751150e029425d8d751976362c09988471bfa28ec1538433086217e44198bf51b7e013c6e487af1cd62d2a04dc40f148e02c43008d81054e20cc5a68bf5015617b414e854b009e2b4c49a8dbf0f72082c283850504b2026c0d48dfd0bfe2b3c0fc857f139a04e409b833d07ee0df452a414d949200b40a78833026202840d28a471ada2f3420c8ca5008a032c62a82e310361b846718b2f090236fc22a802d1baa29047358e4d016206d465c80a5190a01cc6ba8d811b1604cc6e481151bfa053c28d851d062213043c880f3042e16ba04dcdd5179a01cc0988cb9014a35d46c581331b92377471e8419194a032c171881b165e0114370848108aa319c543874f05d613ac7268be31476275455883770e6a0b3c0f18ce5154a053435a8add0d62164c720882d1ca21b0c32982c7147e1ae4413809a81e70a7451d80ab054e1ee40d480dd14760a9c20787910bfe0fbc1f08b4d17ea27343228b5d0d2e03cc0e3413397c62cac43e8c31059e04ca0e3c50515e506d652087910e9618044aa8957116613d433187610a9106960508a41005a01cc098802f948e062c0a78a3b054e286c18884c10f22103c0558833053a06940178217154e152c13f855700020b14187815512ae22cc5f9846912520e8c0fc821d0c6a2af4105402f829e20cc14e8a3b0156103c28d851d054e0c4426087b9035203740da8821005e0fc41f981c709ae073c39441c78bce07243b78901093628ca0dac3110bf20f7c187815517fa0ed20d4ca3b081e0b1416485f9009e17220d2c893062213043c885ff12120f8427b84bb043612f45c382c51399062e4498a1b0e921d2c2ab822712aa255c360897a814302840398a41148e202c0c541a3963e2f4459a40a1814229220ccc753114e1882050c02d00e629043c8857d1476103c5238bc710161ea4153814f0142091c2fd841110aa0e345d580ab18022bc42a0829d0eba02dc563825e81430c7c0504133994a32e427581a28263292c0398a410262291c0cc41319492292c099802d1926290c5208a47005a15f448b8791097a28ec09987710e960694520802d026628ec3b880731486291c2be89170f2212f426283b10f5204c42fd8854834b1b243ba85fb10a9068e4278aa483330024521880b122e15f43c888510cc208fc22384bd08220e3410086670cca1ea4345838b0a9a1f8c3eb84f111ae19b44db883a826704cc5258a41148601cc523880b031717cc3c8885114be10445f9415394760a9c055883304d61cb205fc4cd08d211bc05f849d041504ce52581331491015e0b181e900ad04ce016814f14760a9c5218073148e202c520857d0f222f1c099815300e6290c520857d0f222f1c4058aaa82a7103c0558833053a062c0a78833053a28ec2078a410afa1e445e382a714be2e2c34b84f509ee09643dc841105ea2da40098495170e17b4034815502a6076a0c5c2470bf62d34208838d0a8201ac0bcc25f02d21cb2050c14f10660a7451d80ab081e29042be8791178e1ea41538a5f17161a5c12c87b90c6a2da40098b870bda055410580a117e601a43dd8410826b10445d54133948615f43c88bc710161d2c42a82ef101e125403488208263245c262841f03961ba43eb8a1e825f29240cd87768257008c38d8a96822f130435441159c7a1c0c20d8ddd17be23644ea822e820709b411a40b59bba325c57c40a99cb6397424f87af094a04c409940a5994a2f8c0848cad198209d4538409b8e661512039ca41005a291452480b1148d00b60168a4a80af12a40c5402d804e00b4524404581961b3a016c0731ada338c5208a4301820c24260802d0856136c5ed83bd09d632945e68cc7195a32e46608a711aea28ec02b88bf07d237f41ed80750832032c40d86cf0dc22cbc2408dbf08aa0f9c523850908462f8c1b48e3d18d217bc3c8871703ce085c5178c29015216dc33785b51656026c46182b7139631540228312813737246428e6b19bd01e62f0867f188501c62ff879118ae2b7a02bcdbf00e6290c260802d0856015c0b182851482030418484db17b60ef421c8a3b0e7a01c202bc0571bfa291c060807314860da46718a4106121304016842b09b62f6c1de84eb194a2f346638cad1972330453884190196206c5978d6d1aea3074324812d154a16d45958dc918aa1b3c370848118ea1c5c3c885ef18d204d410b8e6b09d632e42118be3147638f46528cdf056e31b4614407188260c242d4805b06ce) (ReplayFast.packedGroup 6 0x23c42e8882f0f421eb43b9844f07a611344da826d0d06258c28585a0827306b44ea82fd051a266c6ee81d3154a18c45fc8bf70cfa19ec09c818f0726279c068818d0b45063e290818f1496148454e844b185a31da0c7c7a30896212c4da896e820b315409686bb004e0c145528be30442393417384db090610ac4048521033e179c0c78a1913e20414382870f0ba2212c42e822a854b0a844bd4289948e28141df42219baa2f340e98ddd11b2275417e82ad051904ce51d80268183291c52580c107520a92035ca41149602ac2078a470b9a1d043c6806d149213044e5828914e6189c65185fb0bee091c559889d19020e3441b87b70d421504099832116d619d447e825515ce3184617848515a620e403581f3044211f42b042ad93362f746f48deb157e1ac44758c190bde0ada062ca4108762904525874101890a965258a410e821e2c640428d90f21cd40ed828d058d0a3e0f286b8851b1ae412dc1e503ce096c412421d9b7e089c6ee821c851329043a08be6850f0a1c1b7852a850f291402d894e850b17fc48485cb06ea18cc0dd8532850717f420885ae84eb27cc0f2427393aa09ae55881e484d31b4416882d484b7147c71e41f183e21a02095c161003e006c29c812a84a70e2457d4251930e2d5a124c1690742097c10b8c40843b36fc10e42359b0637546b684eb197229c457e8dd517ba0b445d84187879e14a2099c18702661c2a005ccb909d6002a0fccd81148a2c340fc41d3950231ca0e5c1cb14b2074a117ca3b01560a945ad82ac84472c3457d421d844605dc10e42279b0227da111cdbf148e266c5c2821d9b022c3c522421b8846393441242078af22b4414c41fb86921c8c2cf41f9990e275c0e341f7836a275c0df41f595f2275c63941838a520e040c1418f948e1f6447586ca8257006c00f812a8283292c0a0818e83e310640f88cc683d331244628c2a83cf39945cb41e59cc62e5a0f1cd771839076e73586b683af2e2438141d38de61c0a0e7c4550e0507365c486fc83971bcc37e41c996360a1a0e3c6ab168506fe3558dca836b2cac6e541a98a06259423541a7851201b2079c6c701e501c60388a40826b04d4525407580ea24520d2c07511dd068e5a78a3a80af05a402b404d8f2201320ccc199149506860b582b2833f0dfc5254193902a18220c5c7a7148105b61868a4282a7003c419414d85e232aa0a5cb2f184232aa09bc7b5111d04ce0cf81a6826322cc4ba412f98ee1672091c16b15cd045638a87190bd100c60188cc6820b142405588b704aa2b9c03e82070911029652086bb0f22292c2df86110e2e17ec3ab4079917e0e4420b80ab00f101b652080a5148615f40368a4513ea1e345258a47122e17345048bc7075221ea068c69d139605dc0b9899f0ef2142c5b540b7947620cc20780ab115902a6034810480db291c03680a51482292c449862680db02945208a43148e23dc0368217149629cc5f382470bee28ec05580f3071a0c842a08255116e317c2a54037947612ac01b82a301520462052ca4b005a29045238a05129602dc52280a500da085c10980d1015607ec4ca82550f5622dc103854a81a301b40168a41148e252c10b8a3b0f5607ea05bc02d148e336a052c06d005a085c31d8a468143292c050862080db2924036407794f2292a036c06d14862904052813101a204540978a4b0e8229144fa807714e617dc20a8b3880db290452581151486029409880d1025e02ac2078123148a27d43a08a471902328c61f89570aae150459e8a73016e091c12a8c77118e3184036412f9496286c4ef8a4680ef1424055840f148a27d452587410f1a291c50485cd17ce29cc12385f71092052c362832104aa231c63b8c6100ed02de52385cd14121d0453983210bee1b144244077823205ac1978077037e082c5a38393016d048e52080a502621a3a08ac0a50262290451d85f30f1a1eac64640d1814a290c5258a410262034452388f7077a03ce3628c8081a3290405281311486034452388f714961d040798a4b1126189a079c0ab194632044ab821f0d8a150419088b7034103465258a41014a04c43a0878d147617cc3d58662818b0a845f8404f82d2013a053ca4b1436252c502889312d102960528a4519b6291a052ca410d76290c3c8804d137a15f45258a47122e02c45e38a050fb6190c05385fb014a052c0eb82a110f6026c3b981e503262b8c2b140a79486291c48b89bd0afa1f6c3218a5f13161f5432f828303ca084404d84430892252c4f388fe814b104423f40a19612178a04dca47140a174a046c123149501ce3d4820105ea2892027c15d0c0d013638986950d7623a2017c01900421e3c54a8acc805b292c013802d005e10ac524402d814235b45e68419194a011406580a516661b8401680730262290404d802f148e39340268a3b01560a9c21a81631126286c1048bbf0f72040c079404d9baa28ec05580d1054e1e4421a84d102c635b471e8a491cd60c442188433016217b4671854b009e17e414e8d81014e02346df8b2f0f72054c2ae86f1150e1ebc1058259158a06a428584550c921bec0d682eb0e621adc16386b90b5a398c55889d51bfa17fc44c804d04120312079ca1b147603444498bbf086a082420784d102c6292421884330bda155c0cc804f0bf20a740d480a70ea2082c23384bb0942))) (q (ReplayFast.packedGroup 6 0x1a405e87b50bc2055205ecc2500da1494261816314820a5428d831d07de0fa45238155017a210401d8a3b036e1aec3d5891c817b01b43138a43120a001426182950a961a4c353823f0d76100438582550f561eb408a82b71606195a059c02d184e290452582f70f3e1d4c3a884f3042e291c6258627120a140c14a82cb01660b0c05e80950baa0bfc01682951482292c17b8a471896189c3cf8217184e241428182cb012a175416187530ea213fc26182ef0f6a1a4c12082390486147418184f3005a146c4aa85e7055e0f8c26a891a860727842068c3285ff2914273872b030228ec207801301560eec121869285ef130c0b18c0d07710bbe292802c85c300b429285ec831f130c0b18295063a00ac42080630076033c51d81b70d7620fc3d5818e810b292c2928a9909860a540c2820b04b2025443d82cb043217b417080dd010a1a4a009c09100250b8e5218a450b7236046b58dd5150e0dec0eb42dd938e0f0c60d80b908cd0b5e2ea822d0a06085c2f142d582c6146c25642cf878e0b3a168ca4307f207fc435803d0b890b3e1648302858322845fd42b7826628ea159c50b143a00ba158c9cb1476165c3d589c50b150abe3f78aa0855b261c0ba42a5949628745e042978666016c22c414b9036052a147ca4b0e96287444c80a0851723840ff40d1821231a42f780d085132c9c5ee4287864a10da0ceca43156a195202ac327033a0152142c0c90c8109f613e8c4885072d6413ecadb17c5021e0438c34805b086c01642698d1e290210dca47006229045258a1b13bd079e0f2821b03cd071e58681c684a709dc1458648838f321c57081c6849f183c443423d819227f2111c1db044508ae5248a43148e08ac5208a4b0e8208f451d8ae516f6320211ecca1148108ae1fc8a410d1e091c525862717a6227c44e81d1147627fc3db8ab91489088e14782c6844301a448f41f18d8e2742079c8291baa03ca0eecb0d03ab074c5708af883a30e4c44c88d4834f06dc0c7c069123906360568c2e83032414450892510c504e60b3826681e703cc0b980b4826702ac205412d91da094a05acdd51b7e291c0d686d1016a2c42082cac90aa503ce6df8c85105236fc52381ad0da232dc28c40d196b20942060ca3b12662dba05fc36b085102965a88c7911b102661a8838c80f30c2c524406b8af616ca032c0bf168101362f680458f6a03fa018ca49148e00c45228045148202c2022ca47008a290452583bd171e03cc0164045948e00c4522806b082e01b45248309149602ac0228909113229043c886bb0bfe2d842d784f706a600b410b82550f5a252c5028285060a2a743d9891904ca2434060826f06b2136c180899105020774533882f16b501160358a4b006229145238a41004e1e440228065005a30ec4428571113a22cc34b86bb0d0e1eb40ea8dd51b0601b41b48bcd198e1064671827d0de236fc63481f103a22cbc2758cb9194a1fd45388277039e252c2418e4d160a2f8c6fe82a5060a279c286809911fe0ac43f984fd020a00b42868791122e26f40268a5f13161d944578211047a1c9c2914065949622741d48bf0808b00c4522806b0156291c52580d1005a2814520894b12d2142c45b8dd51b0601b41b48bcd198e1064671827d0de236fc63481f103a22cbc2758cb9194a1fd45388277039e30ec0138be30d761e446fe85ef014a011403280d1148e00c4522806b0156292c0168a051482252c4b4850b116e30ec0228dd51b0601b41b48bcd198e10645248ce304fa1bc46df8c6903e2074459784eb197232943fa8a7104ee073c0138be31bfa17bc03c8e4d020a0134402825900261ed433f85ed03fe03fc47685c1035a16dc4ea866f05fa088c146406598aa04b42bb81a7154a275458682fd15f23774099850b00d601b45248031148a0c2472689f1052e2b245de8a2f130600540324133820a0a340268998820b13ac5388dbf148e01ac0368031148a0da46c18dd5179a35b44148af91bba1b444ea82fd051a060411a40d19482189c52340c59b7e09a2060c0ab148a105c143406b9476009a018ca410f22292c0188b61005a0a0c3b38a468063291c0188a41149601ac347802d0e9628744a58556808b292c10b854b16e62e52018ca4100d61a3c0168a4b187601ac5208a47149202c46718bcd08322904035868f194a032c5998b2f008a0bc4525802d051235b424080c10ee239341538a47140a02ac1248dbf09d632e46fe8dd5149201b46c08a87029e009c5f18153053a03441c488ed0b82192457781ad006227543fa82fd14e220a457c8ddd13360a32060ca3b004d01ae0358a471482292c3a58a1d0182255c2ab40c19482292c3a580c11106189c01640c1913e2274127406b9482292c09980c1005a1d0406289570b4e059403540c5818200b45238a4b141229043a08b95113a256a060ca41149630ec5258a41051235b45238a05129604cc05580c1081a36fc0368a490982338c5e68cc718d207c40e88b2f09d6106413e8cb913960c446fe8dd5018a32943fa8a710dc632140e781051baa338c5e68cc7083209f463481f103a22cbc2758cb9148e031465287f514e21b8c6df8a4b14820a246b68c85039e292428d851d129604cc05580c1139637f40368079004e39345f187910d760c1415282170272085c52086bb139637a46f588e711d6) (q (ReplayFast.packedGroup 6 0x152c3da869312821a9c3268ba0821b292c20886be8183292c0328a3b010a000c0568a470eb61484053850b146a104452d89588173019451d800301721eac30581af148a161405e861f0cc502e6031806514761eac3058a45018224cc05c81f11496043405c80651476018c52285970f56307c0e1410d821a205c4dd410d947629142cb89330c9e19ac0ef81aa817329144e540818ea22dea032ca4b010a291c31380810a0602e403281fc820709c404982d682030a5452180470c823112059c89506a2022a04dc10f021a304204ac7f70a71022e4058134810b292c44c8a468007292c045809b0ea2000c47c855507b1000e05e8a4b01361d0414a87530ea2085c04582d3148a28ec3d5860b07da291c001801b00462fb4137815d0122145c2818085017a292c04d8741052a000c5f6825902ba085c13785170a06196c1148a470ea6022c51d87ab0c1624f429788f511e6155441e858308221d5c0dd81e10d09021604280bd11e6241451b849302da111403487b502a2025c0ff4085812a0b2c04282e88007291c05e8a4b01361d4c3a88063011628ec0018005184e02cc48284f30a6a201c31185891542225c4bf858a8007292c04d8741017a291c292808b05a6291420682950ea61d4410b8a3b07da03644828a990416000c281818f098623240b1851b020217b412c8517020618fc32b84d509be0b541b8814307962d22001c3ed00c6022c1698a45081a000c525809b0ea21d4c2798a4714761eac080863f06b21aec157829912aa1f345bb87cf042206e453f410189e6296c15740d994961d0410b8a4309920fe40238a990a61026e0458a3b0c161eac35f408b8116020452340898a12048a040c0bd0a4a026c3da8295081e032452583ed11322e5410a874b0ea21d4c0af80811496103c05e8525013622643138b95042a057c3a98751052a02ac06484f312460224405895511a2291430d831b14b6142c0ab83bb0cea08dc1ee8a7f0202061a044ca4b1132103c05e85250136189c5ca821502be248c3a98751052a02ac20889250f6e08640ff8157046e02244fa80d8811314a40598763153a15cc53f856b079e2d4c5224081948613241fc80470c820204521804709920854525814512aa1a8c30d8a450a160c6c298826f02710206208821903fe24ec4988081011205443c4826682bf1d4c3a887b5017a0324165893d05d202cc27987cf055e104410c81ff05c20544199890b0525033e10b874b145d026e05e8a4b0002033c5238899172a1d443a98411013609640af80010f6e24941c783ed017a0b2c17484f3086219642c68281148a28b4411856a82bf1d140b6409b800202f414a80c90e821d443a98411124a1edc04d810107f2290c0d980d8813702f414a840f030a22641c780bd184e02cc16c890509e6281c04d8941107223341e040d9946a319452240cf948e292c44c82148117292c28180b9148e226450481fd00cb02f428d81630a4a02cc14a84c30156103c06482550f56083c5fa8c2f04162eec2948217045a038404580bd08621474032408b8f6a19dc0db8ae70116142c5df83b88173281452340658986057c5ca850300ca11ba04bc197019e20fa031c06314950156067805480c702f413482950322018c523889901b2140c10a819304d2025c05e8a47113203642818215153a06040ae83a70bb6305405c8a3a8303060405e8a4711322a741f481b10162291420181630171064e059823902c6130c3cf8a990ebe00040b68abb036e1d4c20880b1030a035c07087a9148a064c0d140d9948e018c1f480d904d202f429283ed052a058c2618b870bda2aec575815503d903665238269017a14940318295032202cc06c816309862e1c553822d157605b4049820b164202c406b80e1148a100c0d14215842e2e520f6c2171775025e523874b012e28ec0c54097812e182c27c4097881e02f40648899054a10d43a58a1d0bc6140c05084c304d2058c23482cb03220a540f683b905ee0c5c105875f1642025c42c80b10282255412c80e11486291449289a9120a20344a080ad0caa210c24b829310a9018e05e83831476018c52281630172100c5234181817a06041098215048609345238181042e269c44a860f106909360c0821718f6084c10a8759049a2912121ca43181205b40238a64847302f413482950166058c2618b87157602440c241818302292c450823914360364104827f0ea6026211cc7ed017a292c3e388a106a21d443a984110f021f2c1744181817a2914031831d04720604170824c847303640538a468303140c07cc2c11495036605e8269052a02cc0b184c315762eea05ec02d0062029c52340b99486011c613822b052a13240c881b70ebe216c60440b387c602cc5258a410986058c21a80b912a61d443cf83850efa0fa416e40b981660b84015802d064e10c421980cd107e01a4520818f148a130c0b18295007606dc5258219086a309c28d83d9118229a451d8af101561aec38d89cb066e1c2c12a86a70232097c28585050a0e1dec104840901f21cac23340b3805a130c0b18a410d1a292c05e802d184e290452582f70f3e1d4c3a884f3148e312c48284c309ce202c0c08a3b0822103c10c80b301ba02e406c83e9078102f6522818f01662724522840d05b601b429284c302c60c74346835d06b629d41ac84d509be) (ReplayFast.packedGroup 6 0x7ee5238a41148a086c1228b2902ee0bb2035c34903f6163c439806a85db290410d81c30365030e0618a3a84eb1cc413a4107925a041a0b4cc550d7605a215dccb9057508b6138822c837706ac0dd85e284eb09d40ed426b9c9a09aa136c26d1649042e20d810a84e71cc4135410b8e62042a135c26b03b5042e13981da820f07940ed409b8216041c04d422b98fa0bb20edc1db045500c65eb803086270ef452540819482020452541fd83fa2902187cc4114950c365f88a4a812f0c9c04b4287871e0a1a185c17b12a50c1e0d884ee860b1d0c52541d583aa089a0e3c1c703f107760ee82268607290436387ab15b50a96152814103da06c44ff42ff8dba0a7a156cca505590b1e40d8c2110e9034662a80d084571ae4163421b8456086a0abc157149504360868a4a819f033c52540b38166292a06ec0dd14950bee6708a4a8117022c52542ef943a292a174ca6114950b9e2418a4a85c3201452542dd8e2e292a16ccc3b14950b564248a4a8313062452542c186be292a15fc9bb14950ade32b8a4a8567303c52542978e56292a004c00914950a3652d8a4a85072b0c525427b8f36292a13ccbd3149509865ec8a4a84a31a8c525424d966e292a11fc23f149509164058a4a8487213452542398df2292a11ac7391495088e4038a4a84232b5c52542039446292a0f9c47b149507c64428a4a83db13e452541e190ae292a0efc7a31495074e3e08a4a83a307cc52541c38752292a0ddca17149506e650a8a4a8363255452541ab93f6292a0cbc89f1495064e5008a4a831f2864525418b8ea6292a0c3c89d1495060e44c8a4a8303252c525417d868a292a0bdc957149505e63a88a4a82ef292c3a9889f172905d61b3852b05560a8c1b1412f98922f8c22f83e4821f290c5258a4707f20744281810f18aa0854033410f845632945208a47149202c463482b50bde290c1fc851d149607446fe8dbf1ada1cdc07c871d02d2206c4c3817509022fbc6428177045636fc5208a47149202c42f78ca5149603e46b68c69056a1c7440d8169130e05d46428bef14861cdc24083f903a201d41838dfd0a06338c18484c1188e108c37382150ea61d2c3378a8103a6072c052841b13aa24b40ed82c70d720794657810f13962e0c284852d04aa0a6451c8519133637746ea83ad0182165409741779c9a2924520822b148e17bc1838dbf149613fc54985010a06338c6528a43098235b437382150e9619bc54081d30396029420d89d5156232cc0ed82c70d72079472d87af093e115c42d82910ff905a65208c7f050504de5218a4506d236fc3248a4b148e360c6528d6d1482338c07c882903962be405282eb0e62076c16386b903ca2ac44ea80451bfa230c3cf874b0cdd019e1838a4914860c442608c470456146c1fc829502da1f240238a9900ce06143ca81a509fe111404881370f6a2004101885882bf1ed442c415d8d6627b40528b67051a32bc7268cb30846088a0abc6bb158612344ff83970d421b5427d4155842603fa0a8c38f1476103c14e82d116fd051626d82e70a7231620a1c6d50e21017e18883f900be04e614e8a28826700c4053802c817705dc0bd80ba8247007400d8a3b01920a5a087ca43148a0da46c18d6d09d629c44148af9194a19bc11a88c30b9e2942086c7ad072903e638e8c6919c62904068825117c61eac14140df8b2a2b2c36c833681bb29043a587a504f1036652183f90349030e4ff85dd040102660c18a42802302641f68011042e030c51d82a70f7202860a985250bda0282061ca41149600443a88753155a291c44c84e70eaa100c52183ed00c613040618a41149600443a88753155a291c44c84e70eaa100c52183ed043200f419c82cb0d45030e5e58001141610443d4817c8023292c13480991482018c58e852507da291c44c8aeb172a140c0a780110a36026428e8435018605843dc826f02d2302451d80c9081e02ac09982610136141425f891b093a11ba061c099029e146c5258a410a3a14941f680a10806290c60483f9098208341f4876f01b203e45058569058a010c2a3864501ba156c04980a304f6037c06140f989822e1c0cd885f0ed500462ab854114ba03e42018c0914861a6415984c1021a004402a82d10415043652184c107f2053c292829d179617b415f40f99476054c06480ab062e05e2061c39f018503660aa82d08143053c0a9809d053a05545e5409d9476032419981a28133292c04c8a410e96287405088a911561ea42a14099949609a4031851b029e0fb4292851d14821d2c58e818b1476054c064840f01560a745c385ed034604cc04d809902aa0ccc3cf8161175a091404e409980c6292c520874b143a2284495886913ba291c3f680990bbe22d441840c194960e344f040bd8822292a05cc80307aa14da042ca3b015617c45e54077871e0552032c2131769018e2ff8a40808b1acc17d400394820214022806500c602e405e8a4307f22adc1158c27010a292c02280770a52252c14a80470992000c056821700ce140c07c861b0a16149445b82630f6a19dc06c40658eb6291a022c0bd00c608ac14a8a4307da0fe405c8ab7184e019451d87ab031e05b435d8565042e06141708a99012231bc02281fe80c7292c52380c1098602f405c818f00c6019451d87ab0c16000c1f682e10a4a1af408680011026)))) (q (q (ReplayFast.packedGroup 6 0x5e456f404d85ba17f4128404384aa07f201cc0bb16ce290c2608e3d07da0fe401c859b022e040a00ac255054e0af406f400d949213045228013001a291c0c18015009a02ec5248a41002a0c2c52280130d76291c0c1808d0c4e105c18482170316010c0c4872109e601a4149813510e22242021c0bb098229141848043129101365ca8c7b046a056c05d847718a5010e05d8a45082e00640498803079206141e883a507460a4414d890d05562a8a00ac0bb1b0604cc5248a41148a338c52381830c4e329400980150bde315412e8c69182e05a44c38b570d0227045978b630d76023433781c7058e0da46ea804d1c7a075c6df8043024202ec52080ab0d76009c06480630f220244617408d878a050408f873f0119024612a8686808702ec6ea8ce3148a105c26083091b060c0408283431c9a010c562832d0f5e0bac39881db03ca2ac45b38ddd00c6077406e866e809b29245208a470306189c055841703020acc54e86d3042a007c05d82b3148e060c2608309034a0c0429b83430086082c58b83cf1645007e05d80190042024c40183c90172243404f818507a20d94155877e802b000c52440138176007c0998a41002a291c0c186270d760b24522800d05960b1400983330a96105c0558027009a02ec6328528809b17543ce80bb0bfe2cec343401f817600541648a450266003416582c514821aec00980930416009c63240139492290452381830c4e00ac05d8a4718d229040c18627194a0ad4671812f058e360c2a586990dce0f145998b2f05762d8c281801f00361ebc0b0826f0bde38f462a8169009a02ec5208a470306189c2a586990dce05e41e2826f00361e74009816704ce142c10481b1124a1a1c12a8900809b08dc048892303fe04dc0b38e4d0a12099a015c0bb0a960e9c048804d03fd004e05d854b002607fa00ac181005600543b18a468057085c5e78a46802b02ec01580ab148a105c0c08a41148e060c3138bcf153a30cc35d801508ca118c013851703da1e4458540158176095400a87ab00b62e62015c0bb0302290400d801f0046291c0c186270da62a74231807e801b02ec015800c826729245228a410162291a05dc133148d02ce0fa81e304a60292057c30712f502a652087910d761a1a035c1330a4a073202ccb33019623140138be28017002c52480b08017272c12287f1147602ec09980a7147603241538b9300b22924671826917c6231465280cb16662cbc00580b30b7238f42e7806b18aa02c42f7871d015e053405440bb93ea02f43b880ba844329143f6813312560884335406d8492292a01fc3eb149500ee01d803f00d9072e0e58a46847b02944ea423990f21cd412d81da82931aec51c8b3f1371047e08f81490c1a1d1a114c6770415081e66881e4818f031c4d940a5814a291a0f6c8fb0a5107a646282ec82b3130c5358159187107666f48deb104e23b4478801b144e24b40ed81e5156239340a2c42b0a1205120e6c1631492130c09982950f561aec0e687ab0d7600040f086dd0dbe0cdc13d859113fe02f435f41cd8f6a07fc07a4157823e05240ab41a784c6318c0324157817a055a0cec3c50c0207b42d2860310e1018651d806113b5065635d8c6903d2293c13e4189948613046234129847a28ea081c92d04d503d604b803b034d030e02f815b08662aba05dc189076622cc37f84ca815319bc15d81e301521dc472640599cb639743d784a900b102be4e580af02f609144e1813300d2165405e80ac815f05ec21a82450fda270c52483fd015d02b61008a3b0192245c45985c70262132c31b80ad04aa04a422d40af815e31a4099891713ea01cc45980bd0b8e04c431e8636815f2f8c4e18b5918aa130c48b89f5015e01ca035c1331476032421a8a49070606444fc806b03b222945c340af8316171c09888cb056d02a66c08dfd03f22c340e6841b0e62076c0f28ab113aa02946df8af8806700cc0358133149209141a684350866111418c809103fe086405e85568067029c52484c302c604cc14a89cb00660d344e1820902f6140c1228177036500ce18c822d08d2119c04884350bda10ac121809700762bb401981b680d7029c52484c3048a270c1a6843100d614ec11c820902f605dc0d9406b815e0b141658a49086204cc0b184c3052a091405989cb13860d342f3810300d6140c13f8177018205e417a82af110e165451d82470ee6103c05d8a9107f60672035c6bb014e0b0c05782c505962924192843102661fb44e5834d06320ee4054825908ea1d7c444806a815304cc18c8a490986058c14a80f5014e2924261816308d20b2c099809104b20bdc5f28191032a1ed43ac8c07015e09144e58133018603240358229040e15e414c8333015103d607a81b680d70914061823f0166270c099811100d60fec514406b8cba1f8446f834900d6174412589b70571079e71e8caf1966079c0ed40f98bde03e2196cdd5158a06b2193c86f10050c7e4ec8176863732145c8431982c60a5450788c8845b024c11640c394761eac2cb8c3f127221440614059803a28ec15380c906660162075c0eb0b89021e0438b8c839f073c52c8b90805b2e7c01642899baa29141db81f71bba0a22169cb2f021502a612a80a8835f28ec35d82d3035e0de218bcce3194a0aec08482ed804e2f8a085cdd51b02284c07981cf0215) (q (ReplayFast.packedGroup 6 0xc740c4857d000a319451d816502b60ca424c86eb09121314354882f148e0b2c5b84017817628ec20980c918ca07b45dc820a8023292452380bb1476004406480ab185e03c41268626802302ec51d8323063a00441098062802302ec52380170f5a14940084017817628ec19186bb148e005c29280ba802f17b405486150bf617dc261831d019228c46328067002e29241ac805a802f0c8400b81790002061c16a802b03fe0b8428181590415005e05d8a3b01921aec05e820102fa06f436b822e802302ec51d80c91462104c14a8a49016200442618c650d7617b40358a490162004418e801700c501ae01587b50a9607fc34980d90416179c353823f122e00141ac806b00d21c2c38d882f022a24ec2e580fd049a0ada035c0bb1476032422c89db01ca0902031c003017628ec06480ab027203c4617405b896e0c843da8001017901566df8a4703ba360c12281b2809b290435d8a410625012e0b8850905ca0a1c2288486808b37f4001c0031481010e05d85251535006e00d81448073141419f402180f608f200fc0bf0175005652284d5011d004e05d8a410006146c51d80c9078a0bbc13c84c100be004c28e85570dce050421986c10a9e06c4061813109ae2d04153818c802702ec13c8a41078a0bbc2ab81b114820f140a0897a801b008405d40039492000c00640118176003c191806b1475003605d8dbf002202ec1a6800d007202f40138a3b003e291420b80ab00aa291c0c1806300262a4c054825510fe010c07780e504de0b5a009c0bb00aa007c0138a45001a00e405e82170d32010c12a81fc802337540068039017a009c51d801f148a105c02a8ca5002231a415a8c5504ba17bc60b881b148e338c59786bb01f2060c046809f03c630843718d83161a071c0e5801500c6292409180c90026230c149806916be02a2021c0bb147603245248b99146201a414980d880731aec56f40139c7a077435886b3014a1e1417581e705e62c440b981d8801b1aec56f80bb004e28ec05586bb003e2924522831d042e00e42858013042e00e42858027147600340558a47051a2562009ca430312004c1b3852900e100e605d80271476007c5228417015606c40008055148e060c03182090a4a032405482551342018407780e50515003605d81b1004e28ec02a8a470306007c1a687eb060e082436d82170d32290c1fc800c803f291c03181830022011405d80430022272c52386bb00c6292400f831d004e2e6403483470026091440681d30072184413d86a10daa1c2a01cc0bb148e060c00f8a4900c60c74013804317320d1c0098245047e01a408689cb0096074c353803903562e52025c0bb1492018c52386bb0306023400f831d004e010c5cc83470a36016c03480ab082e0184086825f0a0e141402580bb000209140c48c028097012c0c581770f06064c0d5834b0476246a025c0bb04021f14443804b14860fe43ca4045947606bc158808106060afc55688710f99004e05d8a491486130400982cc803f00444e5804d0d42007c0ab830312660afc55687be803f02ec008804d0d421aec5238183011a007c2848e4d0a0a141c02a8ca518d20ad462a825d0bde305c40d8ce3165e03e404f81e318421b8c6c08b0d03f2072c02180ab002a38f4524851b0192103c04d8129123e0dcc10787af00d201fc0da80a505d61cc40ed81e5008a2ac203fcd8115ba35b412282dd00e501160da8044809b02ec00889cb0d76274c4dc8a470306023400f85091c9a14142838055194a31a415a8c5504ba17bc60b881b19c62cbc07c809f03c630843718d81161a07e40e580430156043400a8e3d00c6292428d83ed081e026c094891f12360dcc2cd8069097201fc11080b505d61cc40ed81e5010602ec523818300c606ac0cf8b9502ee07040d887c503a6012c0268ad881072ac401c823f017101fe35d8819102e02f456f401f8d76010c00f821715bd007e05d801113961aec5238183011a018c00f81ab032602ac132891913a6109c03f890504c2203428983410e322d6a03fc0bb0156292452184c107f20fb4207812910fe03ac29440398176004421386bb13a6060c1a587190e1601a448f401f8176015400889cb0292329463482b518aa09742f78c171036291c6718b2f0d7603e40c1808d013e078c61086e31b022c340fc81cb0156005471e8a49042a2e540bb81790bfa02f412880c1008609141658dd5016a243412f8265123235b4175808313a6157456e81bf1bba00e40948b10802b018c00886bb148e060c4ec8aeb063e162416c8181042a067c0c7850b002a02ec524801f148e1aec0c082d9063e060c48287db09e603740138a3b00fe02ec52385890a1629143b180ab116e015414785250306276410a8181149208642ba8b010bda07fc00680ff00fa09bc0d3407f823a088c3c88598803f290c2608055148e0a3c2c4850b0306276410a831d0312009c51d80ab00260b3400f836700fe140427f8174802b29143b389cb155a1fec05e855f0b2a005448c84270e0a1c2c3b689030e3225ac28940dd849e0942022cdbf008902e66b68add03ee36fc022409f8bde329467181690cdd02460ea89cf0d62114c17c820703b501561158a46802329240088a450162291a008c0bb00222922010c05517950076010801d0592045a009c013009b1aec165804d0d76) (ReplayFast.packedGroup 6 0x324207824d0a3a12cc00b80bb14820fe451d80c90a3a093420784c10856146c2848219001e00a45ba845902fe006c06781610dce1d6c237401b800602ec01f8a4107f228ec5bc80c9049a14941998151003a091405e875a802f152c09c816f0c52005c52080bb00b6033c37388e4802f005c05d850902fe3014199401788b201a401f89cb053223b402d8055008a017401f8a41000a31a415a85ef032a05a40e482ad18aa03e413b81ad19c6052c0e789d505fa272c14c8423066e22e43de812b013e0e24586807f0121005605d8013085a146c188842f00f2147402180cd09a6191c03480150176290401f8017148e004c216842f0eee0c4406680430c8e01a410c86bb0f56006c1744017817629041888013085a10bc06680430c8e01a4292851d00f2130435d82d1002e1eac56d40159476005400b840f0156009429c803905be0b3c04d8a54802f02ec52084d30a3628ec207801516fe02240958708802b02ec51d80ab081e026c1934013807e000c02e80bb148e338c1fc8013048a00ac00a8a410d761eac0f08050802b28ec5f180c9081e2de41c7808518920aec01f8055000a017427580030176011400b8e3d148e36fc0158cb90d9a01646718b2f029a09dc0e7841b002616e428d8e4d0a4a37541fc8a3b0192103c0558b7901360e3c28e808518d200d40af8049040a005413a4051948200fc3d58597003621440338200806b01742758a41000a015402d8045148e36fc65c86cd00b2338c597814d04ee073c20d809f02d2089c0628ddd13aa08e4558899b135a041a015ca410d760f143d283208027001402e8a41002e1aec71e8e4d1b7e291c67183111ada004c05d8a4100ba011400280170a4a35b426086bb1c7a39346df8ce306220fe40b68c270f6a057c02881e9019600d43d7875f0056308c3d2881b02960aec169402b8176016c613816302da011c14a84c106220fe43af893101ea00aa009cc5504ba1c74065881b02962cbc03582bb01f20674009406b800a015401f80451baa09dc0858829039e03cc72d8e5d083627544d884a9025a08e201ac05b01762904023829507f22a6414282170f85005e52086bb00d62b6c0018a41017601ac5238b8f13b20fe451d80c9081e09345bc8215153a146c28e80710bc2005c01a407180ba000c275805501760014022805b14820fe451d8b79071e291c064824d081e01ac5c78cb90d9a01646718b2f029a39346df8dd518aa0c5c13b81cf002e35b407989d5010a0bf411c8c69013e087201ac0bb14760fe40648295008e19042648311184e0cec04c80350452099a035c0bb007e2904523818113b20c7c18883f904aa1eac0308a3b019202ac12685bf042a2a7428d851d02f21dcc63b820d05ea09140e94067807e29044e586bb0d42050c13d406580ba231406581091036338c597405980ba0162030c03f017601a42cb891e8067290401f805b00650176652805b800a07ea02ac0051b0100fe52280059482009c002401f827602ea00dc18b174d005e00b82e0802b02ec24f83270f5d00160028a4880231b140bc8320800b001412a86bb002205e41904011817628ec06480050022007c2fb85fb0c2a1aec523805d1166000402a851b007e185c53d82ab0a4a005412a82170c390056541805b04e2005412280d8802b02ec18e8a3b0826319429482db00360054519405d8176000c71e850305aa043a02dc0bb1476104c032823303fe03bc06940558386291c10d8b2905a900fe00180bb1476001453d841301ca031c18e80f7151e017400f85fb04aa004435d8321017a00040ff8305042e17b401f80c9148e09342fb8c6510e2015425984af00fa069c294822500ea0a5c5cd40558176000c51d800504aa0a9c00f831d01ee29ec20980e5018e2a3c02e85fb0d760c8405e800103fe056c6328093042e17b4064845900d20a8c155864b02aa1a9c1058ba1003600e425f401f800a0954054401b8176104c1fa83c7003d0046002825501520b642fd8a4703e2004200bc0bb0c4a185434340118176291c4ec86150c321f4a002c0bb1476104c02d80030176292451d80c91462104c63280f101ca03bc5488393148e189c00b80bb0006011451d80c9002200145238e4d1492338c5f188c518aa04242de85ef003631a45ac81c9165e104c0788a91063a1aec1898c510d9e0bc437183930c4e027c6df81e304a6073c16e8c650046062455f8055000602ec524831d031228ec06480f10a3a146c5d7841315220e4c523862701ca049429280ab1732317c09c82db007201a42f6821f02b6246c26a806680ab37541968c5f0272275410f82fd00aa08e200bc017030a085c373405b815621fa02ac05515ed006e0588a46800b28ec0558003017600443c88a3b019228c42098c0b0136018408989a100d203c407280ef024e1aec02d801b1492146c28e8a91072606c44bc817b12ee25f4002830d0e16284416b871b14560dc421040678d760b74057821700ce27d403982f5018206a4160406786ba023c1b58371145608c200dca49017628ec0648a3118ca006c105405b800602ec00886bb147603244d080ef01ca03c420980611462319402d80bb1476104c0308a4705ce082428582ef04be05bc1a6848880b7292454883930626016c35d8791000a28443158a4680b7082c00b816b18fa1e5c12f40058176))) (q (q (ReplayFast.packedGroup 6 0x1b3c20e86f100161494524814f0eb2004c71e810b003600ac42880168007016c05d80030a4a29240a787590a360a540b184c3032200b40148a47007e290405d800309fe140c00885251492053c12281910986058c14a851d0a36001c21a84310bda033410c803b168e06dc1c98c90800f02ec52481910986058c14a89f9004e00fc00180bb1492147428d84ff13f2135c292814f0eb22c1c4e5802d0322130c0b1829500ee0e3c2948025036e001c05d80a3003e21bc0108a2a800f082c02b804f08ae196414081d1000e036c2024007817600fc00182951492130c0c88163036e27e426b851d0022146c07382a9000e1c0406a80e90ed22a42014c319045a00a40088153003900a65e585ed053a01dc4fc83b904161d7c2518b2101c2035c13684051785009e5e5809700760712012c0bb03d61d7c0f780a310de008609e80348027291c01f80bb0022091472d8e5d094e12a400980110039004e51d809d0192103c055833308b204644e5806904aa13a4009401d807e291c1228a4100a2007200cc00b1492003a00bca41148e0a940cb8854802329240058a43001d002e52480bb148e270c00888df0042140c00585cb0cb5002e02e8a4700b6290402a8005007e011401b8029002e05e410b8ae90f4a095471e8dbf19c631a415a8019004a052c005881b165e09dc0e7841b0b9e027c01c8b0d0166326c64b89d50f5e09cc2968e4c80430154002805d148e011452080bb00b600dc0bc82170052005c57487a504aa00440108e3d1b7e338c63482b5003200940a5800b10362cbc13b81cf0836173c34c855d007202ec02d8a470d32237c51d80c91386130c5e48027086210cc3da8759006602ec2a881008073016c02a8045007e00145208a4704ee38f404f822702ba018403f40379482291c00b8ae9069a270c183862102f625ea00bc0bb148e00a4008801711be008400c89c3006e085c01c85030b96196a01cc05b148202ec35d84c302c60a545e48027086217b43da80f4806f290435d8320804f016c52380bb000628ec055840f063209642618163052a03241dc82f7056e021c2ec83fb008206dc2f08a90802f291c01f8a41002200a4088834d0fda270c35d8017078a1a942b6821103760a7c49387191479005e002804500ba2904523803f0176016c02a80290d76004471e8dbf19c631a415a8019004a052c005881b165e09dc0e7841b0b9e027c113815d064202a42fd861905ba085c12b808b0d3235b4647401180b60014022805d00aa00fc5238a411c7a36fc671802918d20ad4012814b0016206c5978277039e106c2e78017004e01340088055007e01140028a470176290402e89c31b7e002c0148c69056a0064012881b1c7a338c0a58b2f04ee073c20d8021147e005c013859500d2025c01c803f008a02ec0018a3b07f20c445368037014a275413981390872393201cca43048a022c05e81470159004604f86bb0ba2089c64c815d15ba00446b6403780aa290401f8a4715f220a46b6801180220914009402784aa018200bc00500ba00fc0228055148e016c05d8a41003228fc0108a3b019238f46df8ce3005231a415a80250296002c40d8b2f04ee073c20d85cf004e09543d28037000a290401f8a4715d21e8408889cb0fda270c2208245124e005c520803f0f4204445208a47007e1fb4417823f11b61f5c4368a0c802f1c1c385838b0d420cac40782f5017a05dc00b81bb032625b46418a56806f290c6b68a6d10522be4052815d13aa2b74139809f015630bc7268c2701120cca013c05500ba01140028a41007e291c01080290222272c3f68e3d1b7e338c63482b5003200940a5800b10362cbc13b81cf0836173c4e180270882091449386bb066e0e6c422880f05ea02f40bb81bb03261092013c03f008a0154523805b1482000c05d804d147e28ec6348e3d148635b418886bb14da20a419b8af9014a05744ea8add04e6027c2078ca71c9a10e461381a116fe0a72010c05d000a00fc05d8a47008a016c52080550052272c1a687ed1c7a36fc6718c69056a0064012814b0016206c5978277039e106c2e789c31272165c18a87f10bae19440268a431ada29b446783f910521e5457c804702ba027c56e4019817600fc5208019024204fc51d89390be61fe200cc03907920f441ce83a3074a0e6403780190052008401380bb148200fc215851b1476026c43f80c90a3a136412a811b012a12fc1b68069090e1a9c2934021948e000c05d805d000a0154022802918d20ad40058dbf19c6173c71e8e4d004e28ec5f18b7918920fe440d814b1ad62cbc18d82770836000c05d8005008a146c71e8a3b10fe03245bc82ab006e0fe40108272807309c40518035975202ea014ca4713860d3401380030176016c0a785250eb228ec0508153019209bc0b08139034603b407182d6801700a40a78035007202ec0018a41007e291c207805f0016290a01cc0271475006e02e8ce30576006a01ac029017614940a787590056290452389c3054900ae51d8153054e018a014c05d1482338c0ca86bb05760f143d28320804b29040ca401d8d760a0a00dcc550e39005e520834d0331005652083c512cd004e01f8a410d760b740d9400f94821aec00787ab15b5003e0018a4101761494009842d002a1ed40cd842b0d76146c2848dbf148e375418883f91476) (ReplayFast.packedGroup 4 0x291c5208bcb0432002c54e8009061d002e05d8003148e29045e58153001a053c066852503361d6418f8b8f0016290401f8a4700b602ec0018219042e02f401782450416290c34c803d08b9002e1508004801305e40f840058f5229045238007000602ec01f80050012060418f821905420bec53e8a03040206e41c987870f2607cc348898112e626143ff8a4307f2191c43b8ba30fa1001e00189d9148d000e02e800500aa00fc52080bb008a291c71e8ce3000631a415a819502960064005881b165e0b8c20d80131ad600445248dd5003a272c51d840f015636fc5548007002e290401f86bb0d4a00543d282fe802f0aec085807b01e639346ee89d50a1200c40f38149012e014c58a400780aa0014022805d148e00fc520801919c6000c63482b5032a206c597800b0022007451d8dbf15522f8c4e58e3d02960b8c20d85ef002635ac6ea816901a220a4085807b01e639346ee89d50a12079c0a48289133619bc34d8518800702ec0088a4900062f2c0a9801c800700fc52080bb1492000c62a800b003614940a78431000200440038e4d09ba02dc00b85e710a202f4638401b80ba2904523825d0196338c597806516662f8c0ce40178862137402540078176017402a8005008a290401f8dbf002216e467180191ad6000c62a825d0196)) (q (ReplayFast.packedGroup 3 0xb42004c003007e291c053800f148609140084001801600240008011807e02ec0038a470006290411f86bb014e003c16c831f003a0bd41008a3b0b2a221c2ba8b01019209344878b950a421dcc0ef400b807e291c1228009948e000c52180a7001d0006520803f0176016c292851b029e14743ac80090002002c10b83c5017a00444288a4318260fe410680fa8017000c5208a470012000400582ef063e00443d487911405004605d8003000e28ec04e82a7015601b2006ca41007e000c0c087a9002221444af800c8023290401f8a47000e000c42884730ffd00364b982028017291c00181810aad002605d8003000e) (ReplayFast.packedGroup 2 0x524803f0176000c5238a410a4a00040118007158210c421985ed05a203343ac821900120914050819b017a0c7c00240078176000c01f8a471482001c00080230a4a00240a78759030201dc0508bcb04320c7c0058245017a003431c400b817600042928009029e1d6403b8a430982))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000480000000000000a00020000000080400200890000004a0000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000480000000000000a00020000000080400200890000004a0000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000480000000000000a00020000000080400200890000004a0000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 55, 58, 84, 87, 91, 101, 114, 123, 157, 173, 175, 231, 234, 250] 0x4000480000000000000a00020000000080400200890000004a0000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j9.mp hpred)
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j7.mp hpred)
