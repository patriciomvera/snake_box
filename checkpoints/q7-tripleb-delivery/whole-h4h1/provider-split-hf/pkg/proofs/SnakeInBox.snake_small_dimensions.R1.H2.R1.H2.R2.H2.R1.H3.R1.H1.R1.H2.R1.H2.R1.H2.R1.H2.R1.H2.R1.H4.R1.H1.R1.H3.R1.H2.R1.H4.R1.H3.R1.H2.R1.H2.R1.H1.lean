import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xe615429813) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1f23646a899)) (.fork (leaf 0x1e61ec3a873) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1aa334628c3)) (.fork (leaf 0xe61ac33863) (leaf 0x129822))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023e47b8e9)) (.fork (leaf 0x11018f) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1b21642b819) (leaf 0x122814))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1da394668ad)) (.fork (leaf 0xfa1ec3985b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d21a432829) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1422741081d)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1762dc59833)) (.fork (leaf 0x1ae1642b847) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1ea1d432855) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1da374688cd)) (.fork (leaf 0x390360680ca18822024) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x2402803004003004)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xba1542681d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e638c69873)) (.fork (leaf 0x15224444809) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1ea3746a855)) (.fork (leaf 0x1da1b43284d) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x20238440861)) (.fork (leaf 0x16e2bc53827) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1622b454831)) (.fork (leaf 0x1aa1d42c855) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023846f8d9)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1b234464889)) (.fork (leaf 0xda1a432825) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023e460881)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1722d44c839)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x124818))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x2023c4778e9)) (.fork (leaf 0x1021fc3785f) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e234466851)) (.fork (leaf 0x1d61ac3182b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x20230440841)) (.fork (leaf 0x1422744c821) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xfe1dc33837) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1de3446788f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xd613425843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1762744d88b) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1be17c2b81f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x19a2744888d) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee35c69857)) (.fork (leaf 0xfe1bc3382f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xe214426849) (leaf 0x17a2ec4e89b)) (leaf 0x1da2b45282d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1822c4578a9)) (.fork (leaf 0xe616c29813) (leaf 0x11a804))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1e61ec39853) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ae33c648c7)) (.fork (leaf 0xda19431845) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023f46e8bd)) (.fork (leaf 0x16228448889) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1822e45b839)) (.fork (leaf 0xf617c2d84b) (leaf 0x123816))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1fe3bc758af)) (.fork (leaf 0x10817b) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e234467851)) (.fork (leaf 0x1d61bc35863) (leaf 0x107607262))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xee19c1b827)) (.fork (leaf 0x1be27c4d81f) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17a2e45a835)) (.fork (leaf 0x1ae1dc2f857) (leaf 0xc4581300))) (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x1de3b4758e3)) (.fork (leaf 0xfe1dc39867) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xd219c23827) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xb214424809) (leaf 0x12222408809)) (.fork (leaf 0x1722644a889) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xbe16c2b84f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x13623c45883) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe1bc35867) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023fc4087f)) (.fork (leaf 0x1d22c454889) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1762d4598a3)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1e6394718c3)) (.fork (leaf 0xea1cc32855) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1d63346584b)) (.fork (leaf 0x1ca1b432845) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xce12423843) (leaf 0x5d03a)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xfa1742d855) (leaf 0x12589a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x20220430841) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e635c698c3)) (.fork (leaf 0xda1ac3284d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1b21642b855) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1021e43b839) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xe21a433849) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xbe15c0f817)) (.fork (leaf 0x13a26c4681d) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x2023045e8b1)) (.fork (leaf 0xe619c32863) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15e27c4788b) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021c43786d) (leaf 0x11762744c))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1ea3946a8c5)) (leaf 0x1de2fc5788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1822c4578ad)) (.fork (leaf 0x1a616c2b853) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1e61dc39853) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ca354668c5)) (.fork (leaf 0xe619c31823) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1a224447889) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xf61742d853) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1e23bc758cf)) (.fork (leaf 0xf61cc3585b) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1a233c64851)) (.fork (leaf 0x1d61b435863) (leaf 0x105e04262))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x15a29416825)) (.fork (leaf 0x17e2844f88f) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1e62ec59893)) (.fork (leaf 0x1ae15c29847) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf21dc39837) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1da3346288d)) (.fork (leaf 0xde1a433863) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x11620c05803)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xc217c2d857) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1922a444809) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe21bc3584f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xee1cc33863)) (.fork (leaf 0x1622a453889) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 41 [43, 45, 105] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x1aa1d42a815) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf21d439865) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x19e3346588b)) (.fork (leaf 0x1ca1a432845) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x7)) (.fork (leaf 0x1aa2744a893) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023c4748d1)) (.fork (leaf 0x2022043f841) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ae35469893)) (.fork (leaf 0xe21b435865) (leaf 0x133836))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xde19c27847)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ee2e45b897)) (.fork (leaf 0xc21642b855) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ee1dc33837) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x19e32c4784f)) (.fork (leaf 0xf21a433865) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xba1540e815)) (.fork (leaf 0x10f19b) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1021842c851) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x19e2444788b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1bc2782f) (leaf 0x13683c))) (.fork (.fork (leaf 0xe214426811) (leaf 0x17a2ec5a8b3)) (leaf 0x1de2fc578a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 42 [58, 10, 106] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1822c457831)) (.fork (leaf 0x1aa1742c855) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1c237c6789f)) (.fork (leaf 0x1e61cc29833) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1151c7)) (.fork (leaf 0x1ca19431845) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1a625449883) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1722dc4c839)) (.fork (leaf 0xf616c2981b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1de33c5786f)) (.fork (leaf 0x1021f43a83d) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1a233464851)) (.fork (leaf 0x1d61bc3584b) (leaf 0x10960b264))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x720dc1a833)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0x1ae1dc2b817) (leaf 0xc658523e))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1de3ac6586b)) (.fork (leaf 0xee1cc33837) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12f82e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x13e2744d893) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1822fc5d8af)) (.fork (leaf 0xbe16c2781f) (leaf 0x12789e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15a2744688b) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1b235c63857)) (.fork (leaf 0xfe1bc3584f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1de33c5788f)) (leaf 0x17a2c45682d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 90 [94, 82, 122] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e62d459893)) (.fork (leaf 0xb215c29847) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e63ac71863)) (.fork (leaf 0xf21d432835) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1a2334658c5)) (.fork (leaf 0x1ca19422825) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x6d05a)) (.fork (leaf 0x13e2644b893) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1ba1742d84d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ee3cc71873)) (.fork (leaf 0x14624c41803) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1aa34c62855)) (.fork (leaf 0xe21b43284d) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xba16c2a853)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xf21642b849) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1021e434859) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21a432829) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xba16c0e81b)) (.fork (leaf 0x17a2844e81d) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1a632c61883)) (.fork (leaf 0xd619431843) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x19e2bc4780f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1c23646a899)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13783e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1de3ac678cb)) (leaf 0x3b85f0af1542984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0xe616c2b853) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1b23544c859)) (.fork (leaf 0xf61dc39833) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1aa334648c5)) (.fork (leaf 0xd619c31823) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023e4748d9)) (.fork (leaf 0x14224447889) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xf617c2e85b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0xfe1ec3985b) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1a233c66851)) (.fork (leaf 0xde1b43584b) (leaf 0x1318b2))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x7a0d416825)) (.fork (leaf 0x14227c4d88f) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e62dc59893)) (.fork (leaf 0x1ae1642b817) (leaf 0x11e80c))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1da39462865)) (.fork (leaf 0xf21dc39867) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1da3446688d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ae27c4b893) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x17a2ec5689d)) (.fork (leaf 0xfa1742a81d) (leaf 0x12689c))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1e634c59873)) (.fork (leaf 0x15226444809) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1ea35462855)) (.fork (leaf 0x1da1b42682d) (leaf 0x110619268))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xea1cc32863)) (.fork (leaf 0x10d1a7) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3603c0600b11582a048030)) (.fork (leaf 0x1aa1742a815) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2023846c8d1)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x19e334658c3)) (.fork (leaf 0x1ca1d434865) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x5)) (.fork (leaf 0x1aa2644a893) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x17a2ec5989b)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023c4768d1)) (.fork (leaf 0x1021fc2f83f) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d61ac2582b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xea1942a845)) (.fork (leaf 0x1c62cc51883) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x120810))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xee19c2b837) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1de33c6588f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xde13c1780f)) (.fork (leaf 0x17627c4d88b) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1021842f851) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x19a2b44e88d) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1de1bc3384f) (leaf 0x11562326a))) (.fork (.fork (leaf 0xc214426811) (leaf 0x17e2dc578a7)) (leaf 0x1da2f45682d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 93 [94, 89, 77] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 91 [92, 95, 123] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1622bc54831)) (.fork (leaf 0x1aa1642a853) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1e61cc31853) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ae31c61847)) (.fork (leaf 0xea19431825) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x340580a012223846010) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1722dc54839)) (.fork (leaf 0xf616c2984b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1de3ac5786f)) (.fork (leaf 0x1021f43d86d) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c2344668c9)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1622b41882d)) (.fork (leaf 0x17e27c4b81f) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ea2e45a835)) (.fork (leaf 0xee15c23817) (leaf 0x11f80e))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1da3ac7186b)) (.fork (leaf 0xfe1dc39837) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xde19c31827) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x15222414809)) (.fork (leaf 0x1b22e44c889) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1141bd)) (.fork (leaf 0xbe16c2b81f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xde1ac3382f) (leaf 0x13583a))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1da3345688d)) (leaf 0x17a2c45688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 42 [41, 44, 106] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(bitC h 29 1 3 (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1ea1d439865) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d633c6588b)) (.fork (leaf 0x1ca1d432845) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x6704e)) (.fork (leaf 0x1aa2744a815) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xfa1742d84d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ea3cc59873)) (.fork (leaf 0x14622c41803) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1b2354698c5)) (.fork (leaf 0xfa1b43584d) (leaf 0x10d613424))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ee2dc53837)) (.fork (leaf 0xc21642b819) (leaf 0x121892))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1021e43a859) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf21a433849) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xee15c1b817)) (.fork (leaf 0x1ba2744d81d) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1c631461883)) (.fork (leaf 0xce19431823) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021c437831) (leaf 0x11862926c))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1a233c668cb)) (leaf 0x1de2fc5782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e22c4578ad)) (.fork (leaf 0xe615c29813) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ba3546685d)) (.fork (leaf 0xf61cc31833) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xe61ac31843) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x110a1f)) (.fork (leaf 0x16224446889) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1822e45b8a9)) (.fork (leaf 0xba16c2581b) (leaf 0xd259d338))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1e23bc678af)) (.fork (leaf 0x10317b) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1c234467851)) (.fork (leaf 0x1d61b43584b) (leaf 0x106605262))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x7e0dc17827)) (.fork (leaf 0x13e26c4b81f) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17a2e45a895)) (.fork (leaf 0xbe15c23817) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239464869)) (.fork (leaf 0xf21dc33837) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1da3746684d)) (.fork (leaf 0xde1a433847) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xb212422809) (leaf 0x14620c11803)) (.fork (leaf 0x110197) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x17a2d45689d)) (.fork (leaf 0xc217c2d81f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x13623445883) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xe21bc3382f) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023e440879)) (.fork (leaf 0x1622a452889) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 45 [46, 37, 13] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 43 [47, 35, 11] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x16e2d459893)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1d6394718a3)) (.fork (leaf 0xfa1d439865) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1d6334658c3)) (.fork (leaf 0x1ca1d436865) (leaf 0x12c828))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x5702e)) (.fork (leaf 0x16a2744c895) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xc21742d81d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x2022043c841) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e635469893)) (.fork (leaf 0xe21b43582d) (leaf 0x10c611266))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xa213c2684b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xf21642b855) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1021e43b875) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1de33c4784f)) (.fork (leaf 0xd219c32829) (leaf 0x130830))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xea1541a815)) (.fork (leaf 0x1ba2744d895) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x2023045f8b9)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x128820))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x19e27c4888f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1f23646b8d5)) (.fork (leaf 0x10716f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ee3cc5b8b3)) (leaf 0x15e29c4782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 89 [90, 91, 73] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1622bc48831)) (.fork (leaf 0x1aa1642a845) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1be35c6789f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1a232462889)) (.fork (leaf 0xea1b434865) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023fc60881)) (.fork (leaf 0x1a626c49883) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1822e45a899)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1101ef)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c234466851)) (.fork (leaf 0x1d61ec35863) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1722d41c835)) (.fork (leaf 0x14227c4e891) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x17a2d44a835)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc758723e))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xee1cc2b837) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1a233c6588f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x13a2340e80d)) (.fork (leaf 0x17627c4e89b) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1822fc5b8af)) (.fork (leaf 0xbe15c2781f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x19a2b44688b) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1b235c4b857)) (.fork (leaf 0xde1ac2782f) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ea3545a895)) (leaf 0x1da2f4568a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 90 [94, 74, 26] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1762dc59893)) (.fork (leaf 0x1ae1642b853) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1da39471865)) (.fork (leaf 0xfa1d432835) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ba3346584d)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x2102202402803004)) (.fork (leaf 0x16e27c4c897) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ba1742d81d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ee3cc69873)) (.fork (leaf 0x18628c41803) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xfa1b43282d) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xf61cc2d853)) (.fork (leaf 0x16e2bc548a7) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xf21642b819) (leaf 0xced96242))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1021e42c839) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1a233c668c9)) (.fork (leaf 0xf21a432829) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xbe16c0f81b)) (.fork (leaf 0x17a2744a81d) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c634c61883)) (.fork (leaf 0xe619431843) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1f23646a8c9)) (.fork (leaf 0xf61d439863) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1ea3cc6a8d3)) (leaf 0x3b85f0b015e2a84702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 43 [44, 41, 107] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0xb615c29843) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1f23646a859)) (.fork (leaf 0x1e61d439853) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ca354628c3)) (.fork (leaf 0xd619c31843) (leaf 0x1298a2))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023e47b8d9)) (.fork (leaf 0x12223c46889) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1b21642a849) (leaf 0x122894))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xfa1ec3585b) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1a233c66891)) (.fork (leaf 0xf61bc3686b) (leaf 0x131832))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x14227c1081f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1ae1dc2c857) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ea3b472865)) (.fork (leaf 0x1ea1d432835) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ba3446688d)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x640a813024043084)) (.fork (leaf 0x16e27c4b893) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1ba1742a84d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e638c59873)) (.fork (leaf 0x19224444809) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ba3544a855)) (.fork (leaf 0xfa1b42682d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xd219c32863)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1622b448831)) (.fork (leaf 0x1aa1642a815) (leaf 0xb8569236))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023846e8d1)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1d234464889)) (.fork (leaf 0xea1a432825) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x20238460881)) (.fork (leaf 0x13a2644a893) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x17e2f45d8b3)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x124898))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x2023c4778d1)) (.fork (leaf 0x1021fc3783f) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1a233448851)) (.fork (leaf 0x1d61ec3582b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xda19426845)) (.fork (leaf 0x1c629c51883) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17e2e45b8a7)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xc8589310))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1de3446784f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17627c4d893) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1021842f85d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x19a2b44888d) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ae34c4b857)) (.fork (leaf 0xde19c2782f) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x17e2ec4f89b)) (leaf 0x17a2b44682d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 91 [92, 95, 83] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e22c4578a9)) (.fork (leaf 0x1a61cc2d853) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fa3746689d)) (.fork (leaf 0x1e61ec39833) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ae33c638c3)) (.fork (leaf 0xea19431845) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1a22c448889) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xf617c2d81b) (leaf 0x123896))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1de3ac678af)) (.fork (leaf 0x1021f43d875) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1a233c48851)) (.fork (leaf 0xf61bc3582b) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x620bc1682b)) (.fork (leaf 0x17e27c4b88f) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1722d44a835)) (.fork (leaf 0x1ae17c2b817) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x10b133) (leaf 0x1de3b47586b)) (.fork (leaf 0xfe1dc39857) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xee1bc33863) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1322240c809)) (.fork (leaf 0x1b22644a889) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0xfe17c2d857) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x19626c45883) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xde1ac3384f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ba3344e88d)) (leaf 0x1d22e454889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 41 [45, 57, 105] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 90 [92, 74, 26] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(bitC h 24 0 5 (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1762d459893)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1e6394718a3)) (.fork (leaf 0xea1cc32835) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d633c658c3)) (.fork (leaf 0xea19422825) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x6604c)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xba16c2a81d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea3cc71873)) (.fork (leaf 0x12622c41803) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e635c69893)) (.fork (leaf 0xda1ac3282d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ee2dc53897)) (.fork (leaf 0xc21642b849) (leaf 0x121812))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1021e43a869) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe21a433829) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x13e25c0f817)) (.fork (leaf 0x17a2744d81d) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x19631461883)) (.fork (leaf 0xce19431843) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1f23dc798b7)) (.fork (leaf 0x19e27c4788b) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1b235c64859)) (.fork (leaf 0x1021c437869) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1be35c678c7)) (leaf 0x17e2bc4782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1622bc56891)) (.fork (leaf 0xe615c29843) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ba3546689d)) (.fork (leaf 0x1e61dc39833) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1aa33462845)) (.fork (leaf 0x1c61cc33863) (leaf 0xeadce252))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x10ea1b)) (.fork (leaf 0x14224446889) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1722dc5a839)) (.fork (leaf 0xf61742d84b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1e23bc758af)) (.fork (leaf 0x2f43e83f07c0f61c83503a) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1c234467891)) (.fork (leaf 0x1d61ec3686b) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xea1941a825)) (.fork (leaf 0x17e2844f81f) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x17a2e45a8a5)) (.fork (leaf 0xee15c29817) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1f23a4728a9)) (.fork (leaf 0xf21dc33857) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1da3346284d)) (.fork (leaf 0xee1bc34867) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x12620c09803)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1822f45a8ad)) (.fork (leaf 0xc217c2d84f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x11e23445883) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xe21bc3384f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023c440871)) (.fork (leaf 0x1722a453889) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 29, 125] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x16e2d4598a3)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1d6394718c3)) (.fork (leaf 0xf21d439835) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x19e3346584b)) (.fork (leaf 0x1ca1a432825) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x10c145) (leaf 0x87)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xc21742d84d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x2022043e841) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e6354698c3)) (.fork (leaf 0xe21b43584d) (leaf 0x1338b6))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xee19c2b847)) (.fork (leaf 0x16a2a4528a3) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17e2dc59837)) (.fork (leaf 0xb215c2a849) (leaf 0xca58d240))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1de37c6788f)) (.fork (leaf 0xd219c32849) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x13a2540e815)) (.fork (leaf 0x1422744d88d) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1021842c821) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15e27c4888f) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x17e2ec5b8b3)) (leaf 0x17e2bc5382f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 89 [90, 91, 81] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e22c457891)) (.fork (leaf 0xb215422815) (leaf 0xb6565234))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1a232463889)) (.fork (leaf 0x1ca19431825) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023fc7c881)) (.fork (leaf 0x13625c49883) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f22e45b839)) (.fork (leaf 0xf616c2581b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c234466891)) (.fork (leaf 0x1d61bc3582b) (leaf 0x10960b414))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xea1cc1a833)) (.fork (leaf 0x14227c4e899) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17a2d452835)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ee1dc39867) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xba1340e80d)) (.fork (leaf 0x13e2744d88b) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1822fc5d89f)) (.fork (leaf 0xfe17c2d81f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x19a2744688b) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ee3646b857)) (.fork (leaf 0xfe1bc3582f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1ba3544e895)) (leaf 0x17a2b45288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 90 [94, 82, 26] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1762dc598a3)) (.fork (leaf 0xb215c29817) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1d239471865)) (.fork (leaf 0xfa1d432855) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x19a32c6288d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x79072)) (.fork (leaf 0x1ae2644b893) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1822f45d89d)) (.fork (leaf 0xfa1742d81d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x18624c41803) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1ea35469855)) (.fork (leaf 0xe21b43282d) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xbe16c2b853)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1b21642b849) (leaf 0xce595242))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1021e434839) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf21a432849) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x13a2544681d) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1c632c61883)) (.fork (leaf 0xd619431823) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1c23646a859)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1378be))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1b235c6a8d3)) (leaf 0x3b85f0b015e2984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1622bc568a9)) (.fork (leaf 0xb615c29813) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1e61ec3b873) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ca334648c5)) (.fork (leaf 0xe619c31843) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023e4748b9)) (.fork (leaf 0x16224447889) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1722dc5a899)) (.fork (leaf 0xba16c2984b) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1131ed)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1c2344678c9)) (.fork (leaf 0x1d61bc3686b) (leaf 0x105603262))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xda19416825)) (.fork (leaf 0x14227c4d81f) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1e62ec598a3)) (.fork (leaf 0xae14c23817) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ea39462865)) (.fork (leaf 0xf21dc39857) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1da3446684d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xb212423809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1ba1742a81d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19226444809) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xe21bc35867) (leaf 0x110619430))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xde1ac33863)) (.fork (leaf 0x1161a7) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 45 [46, 41, 37] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x10e1b1)) (.fork (leaf 0x1aa15422815) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1d633c668cb)) (.fork (leaf 0xd219422825) (leaf 0xf15db256))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x85)) (.fork (leaf 0x16a2744a893) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x17e2ec5989b)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023c4768b1)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xbe15c27847)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x120890))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ee1dc33857) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1de33c6584f)) (.fork (leaf 0xe21a433865) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x7a0d40e815)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1021842e859) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x19a2744680d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee35c63857)) (.fork (leaf 0x1de1bc3382f) (leaf 0x115623444))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1722dc5a8b3)) (leaf 0x3b05e0b015a2a85208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(bitC h 23 1 0 (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 91 [92, 83, 123] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1822c457891)) (.fork (leaf 0x1aa15429845) (leaf 0xb5563234))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1e61cc31833) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0x1ca1d432863) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023fc7b8df)) (.fork (leaf 0x13625449883) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1f22e45b899)) (.fork (leaf 0xb614c2581b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1021f43d85d) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e2344668c9)) (.fork (leaf 0xde1ac2582b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1622bc1882f)) (.fork (leaf 0x17e27c4781f) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17a2d452895)) (.fork (leaf 0x1ae15c23817) (leaf 0x11f88e))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1de3ac7186b)) (.fork (leaf 0xee1cc33857) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xde19c23827) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x19222424809)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xfe17c2d84f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x19a2444688b) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1de1bc35867) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x17e2bc4f88f)) (leaf 0x1da2f4588ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x11d80a))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1e63ac718a3)) (.fork (leaf 0xea1cc2a835) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d633c6584b)) (.fork (leaf 0x1ca1d432825) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x6a054)) (.fork (leaf 0x1aa2d44a815) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1822f45d8b5)) (.fork (leaf 0xba16c2681d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x18622c41803) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ba35469855)) (.fork (leaf 0xda1ac2682d) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xb215c2a853)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1b21842c857) (leaf 0xcd593242))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1021e43a839) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf21a433829) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x4207c0e81b)) (.fork (leaf 0x1422744681d) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1c631c61883)) (.fork (leaf 0xe61ac32863) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1021c434851) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1da3ac668cb)) (leaf 0x1de2bc4782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1622bc56831)) (.fork (leaf 0xe616c29843) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1e61ec39863) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x10e1c5)) (.fork (leaf 0xe61ac31823) (leaf 0x12a824))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023f4768bd)) (.fork (leaf 0x1a224446889) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1822e45b899)) (.fork (leaf 0xbe16c2984b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x104a07) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1e234467891)) (.fork (leaf 0x1d61b43582b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xde19c17827)) (.fork (leaf 0x13e26c4781f) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0x1ae17c2b847) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239454869)) (.fork (leaf 0xf21dc2b837) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xde1a433827) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x18620c21803)) (.fork (leaf 0x1722644b889) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xc217c2b81f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19623445883) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe21bc2782f) (leaf 0x11161b434))) (.fork (.fork (leaf 0xc214427849) (leaf 0x2023f44087d)) (.fork (leaf 0x1722c454889) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d639471863)) (.fork (leaf 0xfa1d439835) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d63346588b)) (.fork (leaf 0xda19422825) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xae12423843) (leaf 0x5b036)) (.fork (leaf 0x1aa2744c895) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xba16c2a84d) (leaf 0x12581a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee3d479873)) (.fork (leaf 0x20220438841) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e635469853)) (.fork (leaf 0xfa1b435865) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xba16c2684b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17e2dc53837)) (.fork (leaf 0xb215c2a819) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1021e43b869) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d21a433865) (leaf 0x1308b0))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x13a26c4a81d) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x2023045e8b9)) (.fork (leaf 0xd619c32863) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1b235c6a899)) (.fork (leaf 0x108a0f) (leaf 0x11762726c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1ba354668c5)) (leaf 0x1de2bc5382f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 89 [90, 91, 121] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e22c457831)) (.fork (leaf 0xea1642a815) (leaf 0x11b806))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x116a2b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1b232462889)) (.fork (leaf 0xda1a432845) (leaf 0x12b826))) (.fork (.fork (leaf 0xca15424845) (leaf 0x2023e470881)) (.fork (leaf 0x1a62cc49883) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1722d454839)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x114a27)) (.fork (leaf 0x1021fc3d83f) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e234466891)) (.fork (leaf 0x1d61ac3184b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1722dc1c837)) (.fork (leaf 0x14227c4e821) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ea2f45a835)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc758730c))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xfe1dc33857) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1be3446784f)) (.fork (leaf 0x398370680ce18823026) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xb613425843) (leaf 0xda1341680d)) (.fork (leaf 0x1762744d893) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xfe17c2b81f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x19a2344580d) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ae34c63857)) (.fork (leaf 0xfe1bc3384f) (leaf 0x114621440))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1ee35c5b897)) (leaf 0x17a2b45282d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 90 [94, 122, 26] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x1ae17c2c857) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ea39471865)) (.fork (leaf 0xea1942a835) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1da344668c5)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x610a212422843084)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xc21742a81d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e638c698b3)) (.fork (leaf 0x13224444809) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xda1942682d) (leaf 0x134838))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1b235c2c857)) (.fork (leaf 0x16e2bc538a3) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1b21e42c857) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c2344678cd)) (.fork (leaf 0x1d21a432849) (leaf 0x103e00260))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17a2744681d) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe619431823) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1b235464859)) (.fork (leaf 0xf61d439833) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ee3cc6b8d3)) (leaf 0x3b8580af1542984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x25da04bc0970e6e2cda20fc53d0a8a02ec2b5826c88372cb40c385d505ed0d861b48360882b2bec43b4413851a20dc3d787a6881f061c2ac440b88de11ac1364215842a2cb21ffc8cb119e2d1a1f3cae115ca10b21f2c98312fa09c21f0cb330dc6260c4aa43df89e2189a1e5c9eb07950f3e207841104d10f2e4f7827086c30d8413443c98cb2196c43e43c7826604d413643c5934a26a413543bf881a102c13443b592ea2cd21d9c3fb07ee09a21d8c4c1075f022407c43ad88020ffc13443ab878a0f2c13643a99f823f42181c3031c410e961818e1e87470c0c70e43a18606386a1cfc3031c310a961528d38873b0a9469b4399854a34d21c4c2a51a650e1e1528d3085530aa46954383855234a21c0c2a91a4d0df61548d2486eb0aa469142ab855634321aec2ab1a150d661558d0886ab0aac6834353855634121a8c00b19f90d3e17d8caa869b0bec654434b85f6329a1a4c2fb19490d1e1598c8885830b0463c4345858231da173c2e718d50bf61738c68855b316c17e82ad18990d0e17e8c4886672cac37f432d89722ce2191cae10e662182185c9af1672135424e4309880e09a2183cb350ba60c1619f83b6813b027413443039c2a000470b42f784222cb215fc125005a04aa15cca35146e09aa157cb33071a015c1ca42ab9a020a3468142a99a3e34840c4c18916590a9e6878b891a210a9669682931a5d045e6778ced17023312083c10719b1002e0058ce919b20a9400582f905f633a408b8c9b195632f400582fb056633a408b8ceb19a2334c6628cb919520c0c64c42a5995e2dfc658411799b232445b98c9280170c1408b82fb195a0be464f82f7191e0b0463f82a9054e0aac15782b9054a002c7e78fcd181d002e0058c1c854b0a9461542b9857230d2157c2af18850aae1558c52854f0a9c63142a9857e31c208bc2fb05f20acc16082e71982330c6578cb11956326c64e8c91191631e46358117055a0aa46258c4d188e30ec0db8c38822f316c08b8c54860b0bec17c82b319aa335c66282ff197a32ac64e8303991232045b58c8285ff33146578b7b19610bf617e8c37051230e217ec2a918750bee650828f19450be615982f719190ace17c82fb05660ab41548c5d18be315c6258c4d188e30ec0da8c3885f70b9c63642f9858231ea17bc2f705ce0afc63742f7858231f2173cc650006319a160cc73051631d215fc2a705663182153c2ab054e3142155c2af05563102157c2b9055e30ca15cc2b9057e3f347e58c0c857f002c60d42b9854a30a2159c2a7055a313a153c2ab054e30fa155c2af055630c2157c2af05663f2c7e48c0a8567002c60c42af854a309a156c2a7055230f2153c2ab054e30ba155c2ab055a3f247e38c08855b002c60b42ab854a3092154c2a7185a0aa41558fc51f863012155c00b18250aa61528c20854f0a9c1548fc71f8a301a154c00b18290a9e61182a59652307a005cb25182100260048bd100150a760048bcf00150a660048bcd00150a5e0048bcb00150a560048bc10015001e0048ba1001500160028b57000d0a4e0028b55000d0a3e0028b53000d000e0028b51000d00060008b4f00050a360008b4d00050a2e0008b4b00050a260008b49000509c65958b27168509b65948b25168109ae5938b2b167d09a65928b291679098e0058b230011097e0058b210011096e0058b1d0011095e58a800a848f2c1c005423f960a002a11dcb01001508e6554800a846f2a840054233944a002a118c923000d08ae47c8002841f23bc005420d91da002a104c7d3000d08163e8800684071f3c00342018f9a001a0fdc7cb000d07e63aa800683ef1c7400141f58e26001a0f9c70f000d07c6385800683db1c2400341e98e0a001a0e7c703000d072e369800283731b4400141b78d9a000a0dac6cb0005068e00386c90009068600386c70009067e00386c10009067600386bf0009066e00186b70001066600186b50001065e00186b30001065600486b10015064e00486af0015064600486a90015063e34e8008831b1a64004418b8d2600220bfc67d001105de33d800882c319e4004415f8cee00220adc67500110566339800882af19c400441558cde00220a9c5f3001105162758008827b13a4004412389ca0022090c3550009047e1a98004823b0d440024119869e0012089c34d000904461a58004821b0d2400240f1868e0012077c345000903b61a1800481d70c2c00040e3860e0002070c3050001037e181800081b70bfc00440c385fa0022060c1a3000902fe0d08004817b067c00240bb833a001205cc19b000902de0cc8004816b065c00240b3832a0012058c193000902760ad80008133056400040918186001203fc0c1000901f605f800480f702f400240798176001203bc0b9000901ce05b800480e302d4002406f81660012036c0b1000901ae03f800080d301f4000406780f60002032c0770001018e039800480c301c4002405f80de001202bc06d0009011e0358004806301a4002402f80ce0012016c063000900ae0308004805300c4000402780520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xa5427646fd851602021c6c38d166500ce1448032842f085c596438b87162cca1abc00506ad17e614981a4852f0a5c2fc421384262cb203ac00300e91be614687a68603001c18043b987722cd237bc39516650e4e1c98b32871f0e3c59946f5929e2cca378c95116651bbe14e8b128ddb255459943c187822cd21dbc3b716691bae5668b3a8dcf2b1c59d46d991622cc236acacf16751b4e5658b3a8da32b2459d461d8c3a2cea2bac28b0e4115c64568b3086b322a4598434b80121a9a173c5710aea2d12066c359019a33dc677813b19d9034e0698b38819b1b441a580cd05ce332c65983490cf61a2c1a282fd0d2a0d0c6228b5d188d1b461a58cc519920b9c066ccaf019a32c2367c665030e0aa2366c0d701aa09a20bdcb2d02f6087c10d46cb85d6015409246c987de102c21b46c789f609a210ec063005e0872362c0cb027203ea361c06104d91b065328bf714b91a5634a8c5889d713ac7ca46bf89d63e4a1a5c34b19c51a2e3458c848cf719ec64a46bd96660104031838e8d77254c59946b985022e2c14246b7966e12dc25e8b33121227421e6ce89079a3a2a33cc28b07f619e235acdbf11163702359cedb13e23b72358cb33071a04441c746af9bf60bcc6fc46ad9b9a36fc6e08b9e8d573a244c28e8a8d5327ec5a3449d967212745bc84a68d4b2cec52b8ac881ef03e45bb80f68d470cfc2b146a1830e15821c8cb33072a2d6c1c8469f94e619aa34ecb3707de12bc21a467587ca19d4138421984322cb234cc18316591a5e56d8ad5168d14761f784a288db128c5d7849c882b0c8431f853c877b27b44f48b4686a30c742b58540869b04045ad80fc868f2b2c4d38b3685ff1d2420a42fb8bba06ac2d342f9925e1b744a842f385e62cb2159c51d16750aae1de8b348553178c31542a785121b52152cb33124e29c44ac410782522dc4097410588da11a45a240d99d120f74745400b854e1a5c15282a905823474155834d068e002c15982f905f633f46768cff195e0bfc0828caf19da03646404105991232740838caf19da04146484107995632646548cbf19a2041c6724347868e32e41a8811719990d361a88117069a3344673800b19fd1a5e69d8d44854f355c6aa8697054e351a34bc2c11a320e0c1ce835d9a76350a160c35d0d2e0d2c67382c1069a334a34bccfb0696338466c8cf919de2e0c676434b8582333c66682ff05cf0ab465a42c1855a0d1c65d42ad86961a5c34c82c105ce1a5415646998d16321a34bc67b192d1a5662a805d18ad1a4e70380071c111a4672080051c851a3e727868f1c9e39441b38b388d1f2ccc3478e4f16720dcc728468f966a24ac72844e19e16138478446359eca17047b344eb89d63e4431a8f8e89d713ac59d468d9f620a747d9434f9f7200247dd434d868e32fc1a7867b05f2326a1a3c34d0d1a1a2c1a3468d8cf63262345cc81012a320a33fce35068238ca33ec17d043e086210acb2d0446013c10a42d19b7e0b446e0467b992202bc64946798116020233bcb3b15be20bc5664675920a2562339ca09140e2d1a338c635155e1892337c887110a0f92336c00106be0c5c186466b94ca2fe452f46698e5a218232ac60d0ca9196e4d687290e410fae1f589851665195649b849e87db271c59b43e387da0f8c136464f9db63b742388a03166d193659d8ac717fa2b32184c403061118863108b3a8c93116c07884608c570cfc2ac4615945628b4135460d924e2ce4304c4b716651816120824304d1180e1e3803f01f503be077826c8bfb22fc461804301f517de0b5821f03c517d61e3826d007e040a2f9c243010117c6499893504d5017602e8b2c8bdf13cc29f85ed8ad615b413645eb9332268c13845e9816603042af45df93922cda2ebc2b704d9173e04980f88b9727fc50282708b9329c44968a5e84ff09fc5b382828b83170453d8b328b8f05b422645b58ada05b42a045ad8ada05b42a1452f866e15ac289c563171e1572108c3f30a2502c65968b350a5e177428783b7042203bc058826c89d73e3c7c884eb15c62cda2d5cb3111c220fc457459b918a22aa2ccc92d146a297a2cbc63f0859164e44b8b4687770eec59a45919ae6362215dcdbf057637022c3c9d1166d1486278852089572bcc2554585965a086c5c782148b07114c4a9457d8f621e9a2bdcf79052e3dea238cedb08e23b722abc2eb025d15561f9861e8a9f2bcc57c84528a732dbc09445379d5a3b0a29acf15052a3c5a296cf9b0a59146628c8b328a632ce4202849c8a5f2cd42ee83ba89cf139c7d2452d89ce3e8a219c433166d148631886248a3b18945cd861a8a3325944b089528a2f134459a45158eb21c82289c6310c3d127e24f8b388a2318dc310443d9676196421e443388622e94219450f965a177410a450d9e9615bc7a644eb9f1e19047c844e9966625445fa894e89cf3e7c14c8fa089cb2ef425244e394f2249c53044b99092211c135449193661242255caf9168d1286422884304d5125e5dd849e892b07dc1354491936209aa10dc21b1659123e4408bed10f1120e24e8b3888a725fc4c08b46889f128459c444d8a822e942a1443d9676091421e421d830e175410e444987de129221fc8b1166110f631986228877157c5d585608873249c5304429907e2cea213c4d91669109630f8b3a88472cd413883e51222) (ReplayFast.packedGroup 6 0x9a240fc0370b9d142e51c850b1675202e0b281830dfd19d6067880a8be7101c06785f287270e3c5d18392883719d459942e5965a0b9420d481d8c6e190632086d0903729cc534481986c603443f946c789f21b1a2e7c2d90b9d0b9617282ed1689205e01e85ec902b0c543874813806e03440d4803290230cf438745218a422cea407c16d03c50ec646188bf019e0ec2406c24f049a09a2405c2d9010e03e2404c3190e1d201e10f8223081506060c086fe900b14242838268900716fc0b8880183b62e4c0ee47ff843e088c13647fd812610b23fdcb33064216fc1c647f994f219aa2f9c0ab010e17ca3fbc2d902ca07723facb3b15ba28a436847f3807206cc01947f18ec615d2263c4c7141a2cda1bbc37706f209a23f7ca31146609aa3f6c453111a0f9238cc9130e310c96192890b16651fae7738ee908e21fa67678eb11d751f863f286d88fbf0b3c13d47d98ad2192c2b147d782022da407d47d5811e03f21cccf251e020e623e9cedf1de11dee75b8ed08eb73adc76547599d1e3a923abce631cf11a4e7318e7e8d1f1a4c34747559b8a37623a9cdc51bbd1d463458dae8e9f36646d7474d9b3236d231ac6351b110d4e1a98d648e03352c6b246af86a6357a354cd4b1abd1a4633f875b1dc119fe33f87591d9919fe33f87571d7119fe1cf87551d4d0e7e1be86af1d210df61a286911cf50d1633f834506fa0e7c715467f8cfe39921a2c6a9068a1d4c6f846a98d2a1d446ed46958d1a1d3c6e3468d8d161d346d8468b8d161aa46cd468b8c6a1a546c54635870e1a346ba438786a60e1c6b0435386ea0d4c6a64603803a006c0658602853b233c14e8a0915062bb4589457b961a2a7217acb0d0e01094e17a8252855b0ab43bd430d855a3374186868b19e90dd615683750c6a337a275c57b09d51db63b684ea8ee715ec3b947d18eda1dca3e7cf491ead1f367a38f568f973d247aa47c99e8e3d523e3cf2b1e751f167958f388f873be41d147c19db23bb23dfced71dd91ef676c8eea8f733b5c77547b19d5a3b123d6ce851d351e9e7438e9a8f4b3a1474e47a39d0e3a723cec3951cdd0c0e6f283028f37379c18147979b7a37423c9cdbb1ba11e2e6de8dd28f1336446d247859b26369a005c00b1b011df60058d7e8ef733741ba42ad8ef60ab465b477b9966332a1a7cfa9069d0e767d3834e87073ea47d6435d9f4e3eb2066c0cd1ad10d0e0668d66801703340058d6a85830d0c6a740cd8ef60d741ce8383019a0b0468d477b8686354a3bcc3431aa10d3e7d5834e89cf3e7427344eb9f1a13aa3b9cf8b09d51afe7c486be8edf3e1c35f457b9ec615ea3b6cf610af519ee7af867a8a6b3d7433d43a59eb60e921d1cf0707450e8678283a089c33c0c29a84e11e1d14d629a8f1a8eb73b243acceb50eaf3a8c3aace8d0d5f39dc348c67f1cc10e567188394871338bc1c443819c5a0e02347ce2906f919fe1cf868f0d22389c33f8e368d231a44722468f8d1e394a181cdf706050d566fa8354869337cc1a446939bde0d121cfc753073e1a4c6f686af1bf91a4e3498e0a8ea7375c3a8cdc30e9f36b43a6cd970d53361c34acd710d1b35741c3c3531a910dd6679830c86a71a2c346838706ea344c67883528d1b34ec69e468b99b618d66598cc685fb311c17e43a9988a0bf21a7c3a9069e1a347db434f869e3efa1d4c3a90c6a1a347da4635869e3ef22bdc57b1eee18d47b6457b8af63e0233dc67b1eea18d47b5467b8af63dfa1d2c3a51ee618d47b443a58af63df21d1c3a309c23c4a1d1c5351e3d0e861d084e11e210e8629a8f1c87330e642708f0c873314d478c4395872a0e6433f8e3e87331a4472643958d1e396a1c4c389072a19fc71e43958d22392a1c4c68f1cb10e061c083890cfe38ea1c4c6911c910e063478e5686fb0df41c0867f1c710e063488e4686fb1a3c72a430386060df43578e0486fb1a4c7094355874a0d543578e0286ab1a4c708434987460d243578e0086931a4c707434587420d143578dfe868b1a4c706434386860e640668d1707010d0e69d8d40861b0c341c4837d06aa3452186cd3b1a7d0bf61a4867b0d160d1417e83430d290abe77f832d1df903be0008b33072a0abc077830c868f18cc321863f068d109e4988927084e120a0aec28d036206040ae464f9db63b7432786a88d6f12cc35b474b9672102426a846c81030a2c04380808e7f29e421c46a38cae1a8a2f2c66b14ca179459a4739851a13d40b3815c8e6f0a2c06380a70101196e145865a8423084459d457d851a15f22f9c28b0be5171e2b685c68e6b000418b84f306191cb614a89f9144d00260048b188a2b0a2c28a46a78d1229822ecc4611756118a26bc5d90012135c34386a68e4b01ec036845e8e4301bc03f845e8e3f11945b8845e8e3b044408f8540834b0a4c2b6817d043e05b40d2462383be2e140f0461f9676188c5de861e8a7314e4096471b915a2cc2062c28f0189186e30d8b3a8c4b189459d442d885a2cda38cc00111fd0a6614c8b088d370a7434d44a7894e2ce2252c4a51671128e2518b388e2f22bc598471591562cc2389c28f0ead1c464e58b368e1f0004186470d939a2cda385c295144d1c264ac8b328e0f255c599470592ee2cd2381c97316691bfe146815c885710ac59b442f885e2cda218c431166d10d621a8b3689db))) (q (ReplayFast.packedGroup 6 0x2052090c12104d9284679e87c90fa2139c7a18f510a6a1dbc2968986940701f403b827a940312cc59c49fd92ca0dd2413c7650de6209a215cb37012610ac31f8bb70859239631b842c915f0a4c13848a7967211245d9851c855f229c15788e51d323aac74988ae8583237c6ad8b2d1a8e089c1608d631aed229645388a48edb229c3b647c3855e1f0a1ccc8e5055e0e621d2c8a70749138615784e08ef3237c3bc468f91461a3a1a2c8df11460bf41a28e7e8703228c1c0469591be0bf434a8dde8713228c1c4479d91461e721a1c8df068527e646f82c086a70bf446f8352819b237c066437d91be228c17e837c8ea3237c17e87508d1b237c17e868c8cff0bf445188df0cfd0e7e17e88df11460e7c75246af85fa237c35749f785fa237c34a8dd88c6b237c17e8634870f237c17e838686eb237c17e8374822f237c17e81168d17237c17e868b1b691e2600587888f0b002c3c247d1914e1f42275c8a709d51dce45387728cf7229c33d4535914e14d23e3c8e50f8d1f1647287c487430abc1d043a3855e3bec1d149f591ca3c9a330c8e51e5117463af876104d50c9e50986ee864b0c941938b3685df19842e884db05de1a1c1a549f3826a00f408049f18ebe1d8415c49ed830a1bfa4f4c58f0b8229824f3c2690612279619e845a93c709b42f6831f0a7d27760ee804703c5228613685ed063a14fa44fc8a1113e09c24ecc0ff16b203f2388c71117de1c324ebc9ab135a09aa4eac5d503060bda4e8c0cb0255273e23e89cd822609b24e5c04305b2200a4e4cdbf059e37024e3c83f087d11f623a847d168926c61af836504d110ae59b80930c7e10aa4d7cb3b107e2bec37349a3909620fa28ecb3909661472219cb37096610ca236c46d16711e7e677879f19d90c3659b8eb308e20c32454cb31107e2cc447088a893430b6407c499f812602542ef499d81f62d9c07f42b7811a0adc142499982e226624cdc187043124fe31f893e9333010c2df81e6932f2cc42b886d90eca12e24cac3cd1cfa39747334449967212cc22449919d263a541e68e5d0ead263e273876f0a5a261a43cc87917ce21da4c6ca7914bd262e59c83630efb12dc24bc497089d002e46f877d0016089c6ac400b8686002a472cf210a163c8a46fcd0f02e63442453c8a71659228e45188e5166d0abe15788df1665261e7d7834e92f701bc03680fc92f30cfc2e9855892ef00dc2d9897582e207724b9cb370e6228141f6404d809a00d401945219676195c29045e78bce1754530480f843e203a421c91d108609b24b8c5e70baa299a4b7c33708d61c7a4b2ccef027633b24afc33f09a211924aec0370065233e4678b3892b32cec57d86d290db2bec33384648e7b1cf4436404b806a012c019490f8baa169a3a1ca71121d14563a1851480132be40044957966629ec35d49558632254e19d870e8987254c50a84c31665254e5088b3692a317b421d409f813e020a4a7cb3906de2536268849c91672ccc1f288b304e1252e05f826c915f3aa47608ed3115d241e59983e504e2241c38442a5854a1c224a4c3d304d9250657b8008927f024c47e493d9e7e3d3a49dc17d0ada10ea49cc18910fd24de6df88951b8124c60be85f8924b18ec34d430d9d760ab67678ee2822f0ab408b830c8a5714ac2b043a9808a1b9407c42fd8752011417e492387ca21ca490ce671cf920866b688211add23364668322806303f407c8721006209b248fc0fd006203e248ecb37011e11bc21942279ada089c6b7491b9db6120476e491984da1ffc01e88448abb15745d48560922f09a4070853c922b3cc479f4913815a049244cc89904e1244604685ec86532cdc1928b250651243e2e088f0921b023416286b89217199c32b86d2920336546ce48ff806e211247ec17104f923ee319862691f3260c44648f7825a19241e348f59b7e22646e045cb9db6172c76e48f394a21b42478c1710a850026547800891df29e452f48ed867a1562475c5e7165923a61b8836b04d11c0e05080c4876b2cd43818bf30769239e0278212914b3cf428687c91e863d4445248e59c460c9c71248df9dfa131c77f48a39c460c9471247a98ad2228a17fc7a90df107ee57d874905fe07ec43e48af8f821fac3e18ef50f8a0e844574889815e116a441c88311110a965ea870682a32ccc48482a4812f025c39980f882630f1c098414b99de33b40a5815104d9237619e8512845f08bc14b488991122d1a46dcebf11b33b4c773408381061bf246acee71de9204e02c881291a7054c5a248cf8966127a459c9070dd922c65368a77168d22be3e48f29114a22b679a8f431ea122ae26c849c914f3dbc2f38f70914b1f4429a84e70ede0d74296839c9147159c5a2489b910e09c244bcb3909462ec424f48939b3a36ca446cb330dc62232448ca790d75223653c88738d762fbc376486d910e21f2435c5670b9a1582434c8870e8221f2393c7270ae91b5e36b82a683e72ccc53889090de207cc384461d8c6e1872433cb3712122bbc2ef485b96661b9454086f090b31d142ba4857932226345a3484f819e0344134484b8cae199c373448f8ab2116c0c480af091d21265448a6b14cd19063188640908b077c5c381e490872cdc18f846b08691fb61f288930fd920e6125824906ed20de36d82a6906306b413448278dba0a9a412c4f509e6) (q (ReplayFast.packedGroup 6 0x288e19f866514452efe23780a30bb12eee2f6835687c73a241f18e8a97730d246e48ddc976f0fc41344bb587e62e9a5d7c07d1e612ea65d4845a9757171c5d34ba9976e11725d3c40b12de1184051826c9743059c29e4b9f885a01ec21a4349969a0d22347cb4d0d1d0d565a683548f372d343cd4303969a0c0a1becb4d06f90e7e5a6839e973b18fc0b8853b178614f25ccc26902ce2e5a457c8af04d92e5e41285ed08990cbe197870e81af035c02a8032971b0cfc35180b50ab12e2601e87d6915b2d346d1878b1b6e0c0c48088ac8acb061c2b24a8b83122a2c5964b8588ca01cc22d4b838cae199c3754b818eba22fc45a4acb945a2b2a5bfc24b081a02a40404b7b82de15b42a149879d763b543e087c30f921f4427389870a5a1dbc29a8f511e862a445728ee70fd62de63598ec69203373435686b512012dde516869e96eb10143124b7380b6041a5b7cb3b107e2be436946e396660f9420d86e310e52db631f827c947b170451e850b0a79208e6b688231add264e74489931d1518be317869a81b33a2474580d912912dae45c88c7168d2da603b84e096cb02340814b63816a158a381c08d0e0515f6519857c93eb061c54540a1814227d25afc2e10db12d76798893c8bd73a242f58e8a96b72cd42f1805b076d2d5e09984e096ab1be45a9c189165a178c2ac4b51961a1b9a5a7c6430c621baa5a6cdeb05c237a2066c0cd1ab6358a5a5cea1161a3a7a5a4c761106d2d0e3448b4187f2233a1e9c98507a62cd22fdc6430bf61baa4f6c2410a0a27b259fc09305b209f459ecb9904f52cbe02282d903c912a625484bb095a2d121d7c269109e0eba594c3310e1d2c9e260804301ed2c963b1876504d52c8e59a805b09b20eda590c22504422d1258fc7290ae90afe26a82be963b0aa42f1833f1786156a58dcd470e0235dc6bc82271ab21aa258cc32d16652c5e470875d11692c563ae88b4962701f4588cee31dca1acc763875a961f024c13e4b0d88122ce2585cf4f0cf52c266df82cb1b812b9e56e86d495c723841ac479794e6297a14ccae705311e2e3cb878b1b7e37046db8b9f1b511b5659d86d117da1b5253dc7630eca0ae23e3c0d30e291f161e384e08cc31bcc1da43a3874619821c0c3a30f890d261a4838086870d0c6bd40cd819a35f2330c6610f8d0e563308f3687130e2445183951ce1286e1c48e6c93ab0e2473543a19dee0e824e3c01515c525561b583f712a926864d38a7a8ffb2cdc31f87fc8c9322fc3244999938e2cc24a9c2d913311b7e36d86df134120ce59c84d106b61292405c1b113a91fc6419872b0fe11fce0d3880a86d30da43f9480989e60cf440442f985f22cca350c6590d410db61b6895292bb01544ae47118e222cda4a0ca1b128121ce4398b328cdb13cc201833d0cd90e4e1c98b328e031de4380446387de134419f8462960f0fbc4af4acf8b822b3a582c90914e21bc2581cae10da52c0657d86d295ff140c282826895fb20d43684af78e1e09a2578c6e10e0d2bb656e8b3a95d3242459949538a06254a572cef507412b8e4028952959f159c2a2482f9676269c570882f12b12b1e4d38ac6959b269c59d4acb8f661be2564caed0ddd2b1e15c8a7b95c220bc53d4abf89fa13fc134485b9212216a55dc12b16c204b23e1c7c30f89257606481a912b92ad61c386350b22089c6ac49f582562d8c09744e1811a0d32140cee300fb27d477984e080ef01dc03e8280956320f441d826a8e07008400f80190bae1c0a556cae90ddd0b7659882dd155715c45f5871491ab3b4c46a83a095532cd43558b3287d73a245da8e8a87b70fac1ed8b348fa71f4c1cc492b89ba016c096482d9662235c45d87168e4f2cc41ac8be10db10dce41687470e4d0d9e1b98367166a24ac5994aa78f5205240a785ec823b0474136407984fa01e41414aa59b521ad46d98dc8954717542af8bab150d0a1e31f8093050d27f666289fc915b1e746f087ad06aa14dc1c487b91cd61f0c74087c51d2e1f2475587d11d7e139c76989871dce14b477a876f074214d433088ac95431f8c35d467d8cfa2cb254fc03d153b088c0f34703878e1c0a2ebc2b50bad2a6631b8626821b15640868560903f12cc068881e952f2cec32c82450c3d0b9e09b813905ce0f1a356cdcf0d5a36a46d94937926e23d4138489f9b7e227c6e04a9581521bf2549c0c7019209a235ec6b10d7a09b2548c6611e692a364608a7f0ddd06160c2855c951717542ac4a878baa1582542cb37063e10ba53ec12516ee049a53dcafb15a129be1a0871e885f2cdc21a8b69085d298e18f826c8a1f298c59843bb91c221da058cb2d01622cd459680530bba0eec031850e94d3014429c4a518b6e2942531c8bd0e29296641a8ae115a1294e001847b04d9294602181dc949f0f1c0834a4d83061562523c03f13392916596821716c20862521c16514830b6413e40b180b602c251fca7914d128e6170827c9463011c0158216945f2cc4179883f06b1230e01f826c8c93230c01e80fa892b04a403781248457289415f864904d9072e0e5822b0929289e7398b351d263a543558e5f0ead289609980a3025508f607c807701f508d66b68d6f046a08f41364a2389ba2886056845a87cf0c841f34a1f83ba02dc0ef40b984fa02e41404a15826e04e45a24a1382f21bfa40ac3f1067a) (ReplayFast.packedGroup 6 0xb7463c84b516762cc44758a5d14f62cec470883f06b10b7652e81539676142c3e2866d09aa20fc0a98727165a0bcc0d38c4c82a7135459d850b0f8a27c416e8b8b02a605c44ee8b2d0bc20b4c2a447c582e20d442da8bc705b2032c3e2454982e2154c59d883f0a9231dc2da8b8b0a7a09b42a6863d014611f422e4c7b98f223ac6364c79967227941b38c7098ef0d442b5850b183e14ea25ac9e511d631a425a8c6c98eb20a445f8716896b27941b38c7116710b6e34084b505b531ce55888e10e4d151e27885ed0a8d0a0e0b8828298e32ccc021838c93cb16fc59943bf89aa129208ec65704d20efc4f24063970a018c08e4c6f9aee308a636ca6118022972635c9b110212f161848bc48a93142c2a486d50c8614ea2a9c5530a962e2a573cb3b14522b9a634c4f111a510362068c568903028c240845c8aab18dc2aa49c7877e271c1344c679d26309a3bec35b0ef9319648c83c706d1318e50a8aba98c31aa42c846c981261b2262fc36718b53176124824b04d1316e59c84051299228e6d488a2929b253459c4c59808a010c378436786ce2ce262bc0a908b5106e505841a8aff15fc7a64c5589aa1b342364c53907e1c9a54ac6cd152931462c88d9e989f1b0451eca3d14c1313610581a90b0209a2625c5910e9d22be76d8edd123622ba624c3a5188f1afc2964c4593f61c2a502ce691cf922be50288ae98873a4c6138eba932326446134c4197e2001449b42af9cfa0aba60ccd9f183130fe1a48d9f1bba30666d48aa51b66306261ececf050130ee56e8ad0987337741a44c378b22367c6d94085810a1bf2090c465170a0482387c535131d191e31e8b4486730ce438741618c8e0584232406580ca23a216dc2db0c5d1b8631981710b7e2afc29e458181aa02a4092457f8afe1604136441b87ca106a35dc6e10d7524464ce803d1222276224bc497167130d659c80cb131530ce514881a978f032c25b8b8b0ada2f1a46fcebd1d9e2c4446f8ee286d3028c55d40c980aa03241b442a7964a09ac37982a6849b0ba40944181849a06023f8c3cf09051d163a287f098630f3472e4c2f89761a6a616c7570eb12bf64f78710871b2ccc25b838c8fa72cec5708afc8cff2cc441a871485fb0bf433f8ec70d661f4a58fc1690dfd2c5e56986d290af3a2442b8e8a947f249c51f4903907e2c5a07ac83d01e91d1e50a810681eb1d1c58f40f381ea03cc0ee44c38986113a38cc9030e31294e3e48a9114a530ae33d898e90cf1ccc4334c29941624243784bf5923609b4585cedb08f63b724c8ce75166a39a473e899094a73d0c7988f511e7e2c2c4c747299db63b7448d8a530b951456394851493db240c2ef416582ca27b25f8cdbf059e37025ebc4050565187659d83f90c39106e43986e108352d361478270969705c44564049806a012223bcedb08ee3b7255ac6f3106d261e4c4827091bf11c4758476f8ede14b2314c6290c5a2d12456c64315ba14f2452cbf5130d228e5a58bf511591a465fa839511490e665f88bd715690bf65a58bd717e22d341cc88a305fa237c3488ef094232fd450842af96962fd4157475996961d621a2cbf117ae2d341a2469597ae2fc434a47b196961ec229bcb4b0a6d0d4e5eb83528ea32f5c5f887508d1b2f5c5f8868c8cff2d2c5f88bd7169a19fa357cbd70d5d27de5eb8bf113ed18d65eb8bf10c69045e5eb81168b232fc42c8468b97e22f5c345478997e21e22005cbf1001636446d344e797ea139a296cbf50a59309e5a58ea8984b2fc46c74c2397e23632610cb4b1d55307e32186330da10b4e169822103c52df60918b4490cf282c433454782e218cc2a34049809200ca253c49f16fa129a44dc885113500ee01d80d691a705c4319853c873f1b3424141598a82234c29e81590a810df65f88b4b17ae0df43ac8c03073d263e5fa8773131d307615d8da89837001c5a24c199b9636543a74c1780560f0a60ac77f0de1304e5398a5e93eb19944fa4c1197e22f5c35782270b21303e1638b448ea71d4c1a44c0980863022423c847146e2d42606c5c114bd302e59d8adf15f930260b385bf03b9301e5388a2914bd017e19e845e805b00b402f858487172ccc2df838a96db05c45b64c058cae20fc59d4c039ce60fac73a4bf59f2e199c7cc478597e2363c3c246ad9b721ab2167c2cf059609b25f9cb3906ce034c24184d10caa2cd20c0c16703012fc66c18d8510832cc442046219676188430d4b8b8a8a2e2c2a04bef898e2cca5f5c05f04d92ebe7678f3f1dc62eba5f3cb39096e2f62418ca911e8506be0d788308eab1d543474be588160fcc21b42838c660a0a15bc17105b20ada5f0cb39094a2ecc251442b898210aa5eec16b03cd2f6e59c84d90196113a5eccb3909b227f606584a4870f2f5c66c8965070d05760b4815c86eb2f5c1ba89fc97af32bc0698cb097ab27547404bd1966e282c39983ec91e316cc4784bcf967212cc5e6c0cb09452f2e496892f04d52f1613480ab08b51e7e27b8689080a23ea310cbc50c410dd61ba81170f3e3362526c805067e2932265cb39099612b42274bc7979604d45e383c69797267401f85ed13fe09b25e3c5ed13fd10ae59b8321085527fe18e835117161512457c47b13fe22ba5e1c04500861c1a5e0c26d063e107a5ddc135171128863328a2094c7298c2058bbb04d9)))) (q (q (ReplayFast.packedGroup 6 0x1bc267bc90912b5294616c8a5086730dac19c4cf5966a39cc3558c2c99e731640804c1b967212b426684a288ff3b7423f8c1a99e312b43d44cef896e20ca675c58104d133a659989270835339e59a8e75079a1452672c4d5114d25d616c897499c713540658be099c31fbc36a4cdf926e000c5f84c2f91821b621c1c63d185d0d3e1c1834e99bb028c096447b88f629ba60ccc190baa2cb20e7c1cf0e0d0e5e2db839699b71d4c35a439780860e5a57ec73115f92f3650d8e8091b73a5c46d4737979a17aa127c24f0e6d335e17089f297bf2f7c4404165835a05924a2c0c712890e76414889b10c10d761ae839c99ab2a9461c461d82e61be2288c61d1792144238cca2b0e3106ee0dd858499a70b6413280f6893f26c424f4cd1822e1aa2667ce81199b3a5c612461b880a186a288c3f90a21306660c84f118f60b745eb8b389997010c25b80f898332ce416e8b33096e23ac63680cb06ce125a5c0c8291701186e32b861a913f319c61389930eae227c3aa42dd8b2a0b72589c77b16252516054812c8e9b36546ce874d1831198659a892711d61b0451a8a3705722cb44a2866099933b547734cc7809e17b257bc95d15ed303e1a0851290c702b455d42dd90c6303c59a88eb124e0b72365c6cd0d9530863498c67184e1aac73a8756981f178c5964a9789e218cc54b468f9b2a1a343aa8c1d0d1d293631b8a9690c723ac16e836716662ce42df8c708e1f218c43040f58ebe03d2168cdbf1b820b446074395872a3d0c2868f510f9e1c3a298cb3909a214c21e5c27107961c4a196c32d1671240e009800f149912d625a8b388f37231448143898f360e22181c30307111e763cd879c89cf0c0c3ce438389ce0e0a1aec4e706b91ec661087b0998730847604c2598423afa1a1c343184903360668c2486ab378c1aa4c239af2308a3e2c5690f891b2625986c8996f10144c34c5598aa2ce2644cc891661329e6478b308837106c5994c9198e62cc263acc9116712f6e65b8b38877f0efc59c4ab5956a2ce22aac5551675269663a8b308e33269438c4847908e2cea5a1cb4316712dfe27781ab0b66243a128c84104a12cae5ed8b388d37329c598418189fe06022e1c6810d350b6e2e182da90cf219c59b44a7894e2ce24aac0c716fd24a62798954904f24a4413480b90162cb2404c3f110111bee02e8b2b0df5237e46f830c998300f409a8223009e01d2324c6491949093650a824d168932fe50a89d094d304d45344cbd8496021c13e4cbb810e1cda65cc2d911f932de1fc84b3112d0eee3a483ba996b0f1c0944cb385c21c5201dc365007532c62028c54877f10141df4aad834e1fda042c09b0109283e5078aac97cf06a44fbc1a704d11a3e4fb868e97b70d6c25b8be7177a2f6a01dc1a9007515fe2bf8f4a89cb375461c44c3905222d2196c32d09ca130a657cb39080a2ad25fbcdc90ea51a5659c83f9192d0d2634a8348913b227413846f58e0e2fdc37a48fd8c6623f2468ca0b14ea2342564c5910e9923464688ac8995b04ec083452d95223cc47a18f3f1ea23d3c29a852c928b178c59a8927054e25142f348db9842236c5724c1b88ee306c3274b5983c62d640f042c18582308a655c6d917c61c52613ce95184d32a619e8268994f1d744708c748bfb17f436c4ca585e61b62651c3c71575328659d82b90fa51afe3d486be993f142c27887d2993b399c28a4c9b8d6a37221cbc4b7072d056e0c5815b168907e60fc89d286fb2cb46ad822706f9018e031846499332ce41f78c97895e12923bec77d1671325653a88d1064d324e2978918970f0cdc38f46bf8c521512296c4eb074a139c35f83830a5a0d3a206c4dd081915162a28b870a7d32464748c5a8d3716f431684bb05c61a6a647c8291911323650a8128991722fc2e8871499132c945714c81807a31e609a822300e93186482897d0e0d12d649383670969188659d84050c412f3614980d88303069c0c049fd89aa27f25b7c2eb02492c6e05682eb14f9019e03380f8956b13545e64a27872a3d0a4c3c0d309aa11b2199c05d0665228e7448e8b1326261a3c2cd47165a356c1138c6087d7309c1f58a268a2b39f463342dd98da29842e08c6882a70b7463c8c7b02e22ad46408c8316722cb42e685e30bc22cd449385e70b8215042a9854d191231e4598883f05ba31ec4758171165a178c59a8927189e18cc32186d30c7e3ac47c18b6f0bce29ac53a86ab1ce61b0459c8f3d0a1a3cb47638d4713f2033461287851eb227c428a8cd902a6045c72e8dd5105a1c9c58d864f10e2308c77788a299130b6406587c5034e06a41038b930612076c01e85490bda13243908b45058a0c02643c92706ce253459a4c8581a60d62641c1710b7a18f429e4c818c7215a429f4ab591d6142c36047c585b205c40f182d30f8a2c8228ac927156a14520a9c5bf02a5306660c82bb1b9131fe309860104f924462b583c7122131f6069835898f723ac51486c098f30b7459d88eb02e218cc6278927166a178c5964c778ffe2c842648b8492470a4c4914c57896e19d2626c4d518ad0abe59a8e730d560aba5ebcb3b0cae2f5a5e3c14d154d279616585f88f8b2a9c25689108a2b28d425085150571152e2b682e7122115262a6854b0ada048228bcde106a912d628b853085bb2ccc4758b3113ca12d459c8c7918f6) (q (ReplayFast.packedGroup 6 0x2cec02683391a46094c07184070065038e2ee892b1a46094c06984d112b2253c34186871a620cfc3b1876501c60b1c6918d2d06da101c019436d9256348c2ee8d2d09a224ec3b1876501c60134698894f06da0cfc0698b3b0b1629ec5c586d1134622b422d812102d231aa163cbe31676013453d80330b1610fc4d1808717160b8424786b9058e1ea219ccb330b6212dc1c88a7b087e1934170866715f6313c1d584d1067e1172129c92b1676177453c884b17c61d94069804d161a26ac4c989d717fa269c1b68997051a2c54268893b094a12f419f892b167615f445c804d14f6162c3268b8317162bcc57c812116aa014c3ed8583060d00ce0268339067e13442ee8a7901a624ac59d8a7b134625e40c1826900b2206418383c30066249c1294d31967629ec4d74d2d9256348c3b28b3b009a1774586899313ae2ff44d3828d09a224ec19f857d067e0db4069858b14f62e2c5c1845b024231ae0348c6a9a4706c40d984d10612168c24e494996721a2445543dd87ba2522042c08504d133861708ca4810b31745498084994b016c60acca50251160e59989270b050b3617982cc8fbf02343ef44c391c2130a58ac4b7109e20ca565cb0d17b111764bd84e100fe117219cc40306712a2e16c8cca947309146d449bd8a6e1ee2495cb390d12316a42dc2f10695212e4638d228efb1cc41ce460585c228e2195c9bd137e0a92120cb331416216c599404d809a0dbc59c404d89de1b3c026415d84820572062c08d01890ca6134860502b9094e022898510e5038e59d8add19c1013602680e284a3231469540e396720cfc2ee87d91276016c2ee84dd067e0f0c08883c7019634b44a2892b01c6028c22580bf04da25e402481830611013659c833f15962cec41f88e11516177426880cb1276013418e84b71032305439082e10efa20cc27086870d060c240a3814903060942026cacb167620fc58a80cb0e4228f445482e1118e22e453d804c84a31ea42af404d89a211242ee893b067e2b2c59d883f064a26bc36a864d183e212c5698af912f214bc2b181830a4e34c4071840706120ca405f804d065609b4129825100f134c619f85dd0ac62ccc49d84d1094a048425e8053060e114c49382a4962b177459c84d1162a016c0888d2f80b62ce42688b0d0bba24ec19f87d9078634b602d8b3909a2253406583c70d0e1a0c4ac892b049a028c1ec826c962b2b2c59d8b3909a22c3441f88e1190a129425b85dd166629e45658b3b107e2ff44d58b391276238426889a7161a0c9464284a50e4222a464484bd14f60cfc2ee8b830ac62d5409087db00a613a41834a8b918a2c522bec57d14662e0c5454b01967620fc5804a87830e2a1a695c5d10e29348e5048d229a5305240a7826c9a4f1b342524b03967620d45814a39967a28e2692c84f0949347e08c80ed1a3d348e56c86ee9a4302ec13d4d1f830e157a68ec2f316bd346e0be83c69a3332940924d1782ae09ea38dc8c50eba1c6a60ac26d0756014c1e1493d9e7a143449e40bf8366305205ac0b5017e2912152c2a516650b360c482f6859322f436c4157859a0b24136415582aa055c2fc47f384921fca68ac22718dd0f5e02d83db07ae09325c6c6571719344e5b58d1191ae1b62687c13909d934360be8a86873f0e7c59c4d0b84960202684c08d020122ae59c836f115531de5588c8898e30be430a4acb95962ce258fc1b10492060c58f49038cae240a088c0ed02220f0a050c133014131ae0268268989f05f42b6855c96470ad4591452d9d8e237c3f5807d074214b21cfc4d9073d30560d88268964705bc13f4acb86de1a2462d481980b22062116c05b09b22c8c4c283c2845308a4116826c947b20d445e872093272c344a647a581960bac056874f89aa08aa390c71517c61b620a9c153167116567398b350f5a1e947448e8b13263a044c489d5126e0d566e4835482a72cb42f18153166a249c2ca470f95de1ecc3878aca8b2b2ccc2df8c708aa70694136454d8e9e0dd43c245499416305216ecc6b04d1054e47581530a92165431981711479063e08b837519b21a6c6624153965a178c4758b31167615242ca8153135a26ac6368a610b82297451b850b166a269c59c8b0d031e2cb40658b8b19060b642a981710ad215342b58c7703b6078c01e8045040e082c2f682a70e42041a0a9c549165a0b742ea81528a932cb42a48c4f0bc62cd42df8654999f275466748db93aa2a4474088da989f23ac62785490b8229823dac19f0f6a0e72533ca71124e299a4d2c75d134931c61b3892718e1341e02184b701f5306646b887e8a93152460c8c6898f71d2443e4c4f8baa2cb24acc4ad09922f822a4cb2d0bc62cd42a485c10b7e19542f34549965a341c59d8153134e2ce458685488cab249c599454982e2178c59a85e111d60b644e580cb166619543608c7b147a142c2a986390c7a1504297854d18ee076c01e84d50a91054e4758b31167620fc59681530bc625644d78b350c86142c0b88b4b0b7e2ccc4938c4e9a0f17545964387998a0e1a682cac114b9340e56086c097f7006c6814bd197f62f42681c019003a2462680ce970f6133fe3aa86b50d1d33f659d84f10cae109267cc68f0ea233e267dc6ab1cbd33e635a875491a7242446942af966a2ccc72e86ab1cce3a5c3d882ae947b28f452e4ae995d2) (ReplayFast.packedGroup 6 0xd1c59d46618cc22cc21a1c3431ada03344fc8d47172a35ba31ac0d30ecd146628c8b328b1f20ac387434991c2163a0eec1dd06910b7618482dc8a0b18d428246c7817e1b1a5c0c63519b52aae5558b3084a309445984b1f980231c22a4c54916651ed60d187b495fb32c459c45a99a6e2ce212dc25b0b510eb612583ac92f30dbc4bc436986d22cca1d5cb0d075528f651e8b3092b3256459c471b8e362cc254dc509163d14462888b3a872f0d8c1cb4a8395fa2cda30dc61b167529366178b3090ff23845c046d1949a2cea2b8c8eb1535100659d86eb17fe1b42127c5711661031e200824e8107031c041442585c61092425cbdf10fd15f6179857c89f72a0c425415d89f6057265dcaab1661204e1b888128e431c845984243848632ea64acadb19292a5e54b8b3a81eb26a407a474593521d126a9c01d003208d26a8c023003e08d24a3ce5f128e39723fbc0430fed353e02188009a9b2ab433a82689a972374134440f91d619942074d0d808a03e21edc3db052d252e332852e81d7150c4a581e2813b28a4686402981d600a404e43c1878200bc1db441582e21052391ca29181515d63918574882b16fc20a46718cce19c218ac315166d135e26b8b3a9a930c942a24c2b9e9e3e0c6154b918ac62e442af4b4386ee2d0a6a0c1471a81351618f8544856b0ad40d24d4382e218fc59e8b6c8c3b062430e494b93ba252a5e3cb3706421ff218ac31508592b8e1b78b34954f2cc441f80d315c5051e5538bc7028e17b26a0cb890faa17b2629cc53166120de26c805b092914663b088370db614620e8c18304d107360e881cd01f12ca627787a90899273659b84b301121eec4ec843100fe27323ddcb370966022421642ff8f760bfa188c31116512f4e5e986ec969324bc5a44d3f8dd619dc3218bc09a7b0c6429f49a5934a2cc2693cb3909b2349a158c09100e60ac25f4c3c7057a28522b8c57117d20d625c9c2d902e225d45c981da859b0b3469dcb93042534e606984a49a6f12cc5ec4d3594e2010c5994735867a1cd2262cb350bc6016c2628b5a9a6704ec3cc4d319452304a127c089049d0c1e59a84d1060d34be76a87c10f861f243e8834f0ede14d47a88f4315222b94696c4711dcd348e32186370dd5345e1798b31107e1c9a686ca7114bd2d8e5b1855899eb0bc408241858cb2061266ec139099e04aa19ac3c705ce0cd23acc68916710ce619c826c861f0c3c594441f84da0c7420f452d8eb214b23e7c03f026a03ea296cec70fd62b9479e8f2d15223d0c3e7850d0a59336e2828c389937272411a4c6b8f9214b260ec26d0bda34325f5cee500f92f9617580a095272a4c1348055020d2dce59681ab0baa25bc10a8b6e961f0b645874b6f965a1ffc136817d14892d5610f87ff078e28be04789d8813706ac51740838136020a593c13319b92c6604489d88d17087c11187ff066e1a2a43cc8e110f103de16c803d01ed0c6e18d8be481c7038c59d44c5975a0ee2212c4c5084901be03f806f08c12c563bc8b2d1ab6358c68a4af19b3a36e448043f187e20cf438f4acb81a6120a520c5b302e21ffc0d58b58945f16cc4074a0d941a2c62510c5c114f2078a4c9cb35067e13445ad80a911d1263e2f882a692f7134419f8b8492f30d9c1ad8c07166525de31c8d169257028c2ec807f024d1a2e09085128a0b0dd43bc8d6318de367c3458c9b0691140e2828503109d249619e850313e922b619e8a20911f2ce458680cb096e0eaa40ccf510a6a263a3edc6890c991e565968219021a1ffa0fdc8e103f51d4e111803d108911fe23f8eda891b13541bb848d0e9b02a455d436993062bc2194c5f3065107763468cda81cf04cc1b440a7814e2dba072c0e501ce077239dc08700991b9e26d84cd16411b1e134837701ad177666c89650d5d16be27785ed11e10ca636383288b53223c3f645919cba33d22bac73b0ae9163e4148358875b00341d6808b0df915f605787950249135e41f86e68997211450f8bea885f102c217448f85b225da22ec8250a2510962de892487a30fe45a841418bda1ea402782e9028204a21d5cb3909aa2f821cac09305b22c9a1c8ccc519b2259434743839e7a0e521a4c3750ef2358c63786a90b221d346ca868d069230743a9403380660dbc59c436d96662a0457440e38cb21092019c4ef12562cec01988bd01c619fa19cc5ed066b0cd42b140e39672034c4958b3b006622f4071892b167600cc45e8be3067226ac4cb433994f61f4a071c0e300b613645818667189e14bc1e3812905e6266216fc4d100a601641848120806700cc59c42c782de15b429f41b1857228fa019c92b167600cc0d88a2f09b2094c0658a2516e604d402d85dd09de0cfc2f6893b0fb2158c1e183c70cbe0f4450a42538b5e1a0c16f8382836300cc4958b3b115100ce2778032809b05c45204033806624ac59d883f09b2016c069804d0bba038c3fa81b1058e034c26c805b0bba16a42d7858b09960cfc3ec824d05e2094a163c5a717161a0c34385670ad615b42b482e7049a329455d84ad05c223144bd826d07aa0cfc1e142538cbe135a0d8c4d900b6034c0d981b10b46163c5c585670ad615b42b483c702520ba417883090951038e26c805b0bba264c56586830d0e12b419f8d2f0fb20f0c1e8824c806724ac59d883f0d9e1d745f180d31256))) (q (q (ReplayFast.packedGroup 6 0x319c6138c030ead208e6a9882318812f1e59b84c1178d00d601a826898c319ac52f8367060930fe59d863319f930660438a8a8dc3005418b86e091672ccc54088b28b2f20e43cf408b966e022c2cb425b84b630642294a95802a004c54a4c338356008c00f801b0baa2dba614c4b71065304e0698358825713540954c0f89aa032c0734c0586ce12924fdcedb13f63b7240dc3f310352ed647585d518d92e2601d826885ef34ec17b4b659cea2cd43d187ad186227525adc8e91a4d08ce5488232860b2cd42688304960b2c145994b17826a0f4e01e810286af0f4c1ab4af595f631ea573caf3162d2a96514866a90232cd426c8810953b04cc5b24a999666010c2db84b706c61ac218dc01d06352996578851694971dd43784a49967212f444b44e585d6139251cc56b0ada0f1c26a8107144a331a27bc4f711a5232637c81730bda113245dc8bb11922d1a4f2c1210ac51fce28487f28f4f087c0b589e48f471e8c3d38c031d0128ce32b8bb49427373451c8db68fe32ce426c80cb0fe11aa61ba86a8910b2ce41fc89428f331d2450e87988f6b22fc3998aef0f691fb66308b3281d303a4083429995ea0a622c9c6810d0a2d1212dc98112fe096c2c987ec8d772ccc442866f0d751fc659c88e910261fc24b4cb31058225a43c2811719b20dd466288e110821c9a483c3c704060cdc28946bb8d76241a217c023003a10bc59b4a0f96720ddc24e446581da044c23249e79ac631ba4e9cdd50a2d139655284e492d309146ea8c3e8adf13d42b7494391d216a237ec0890df9240e0108023003a18c469b439381f61ac41c948cb84062aea455cce31671102e25d8cf0820b041420582d7029a2e22265c0fb047a132a0b2c16504d11c5e59888e10e2d227e2f18902913b36dc6e648618782048242ccb351ce61aac28a452196760fcc290446180e20244230482191ae22d210dc823104105d60ba821a8f071ccc3c143b780ba0d9c19f84d10bc625a41db432791920c9a422c83f0dd5210e6028b829037195c54c481987de10142048ae7166d077e2298ad7064d0106020822303bd204659a833b16b51f9e3f38b2c8ff7232450747e78bc60bda35bc50b0b12303234bcc2916650c5659b80930c6e0c522fdc7b70fcd166e6ba8b3a8b0f199c2fd45778b7e203c403840b00822112120c3f3048115ce31881f88adf058c509442b8d2e1002212ca370572124442c440f9666130402187fa87ff3cb454843bb907e0eea197c313065d0f7e408851f11b90e0e0208a9c86db190c48542e795ca01f41d1838284070b9c2b9857714290806100820310c1095e58687591155091e2cd8b3084832cdc3188842847f303c382423b9cfa08e6633889f1d1508de0c7878484673d0c3e58818846319944f3420f8b8e35c40108a2e841b1a0c212420988562cda102c52f04d907e632b83de83eb2cb419e840e83e713c43d48542812f025c41a8b30812f2ccc04b8927166a242456f87b7145229241b68b31117a1f4c33f80d303e62cc41b68a290fa623ac2b78c9f0d4507ce53287591ac9025e5998adf0f6e0ffc0f98a0d1412281c04b8b3303e6281c5048adf06da095c48487b7145229244a1823903f207d4514836d15be08143db88cb0fcd08165a3823b15a107e648487b7149208e44a1823103f208143db873110c222f4598420584e2292c102867311961f9a04bc873008a025c56f836d04ae24243db8a291492091c104820f041a10fa104cb47046e30ca04bcb31117a218416c809683f308e411882470412227433941f395be0db4599824107fe095c48487b7145229240f98ae9054a08c4119820904e21cc40fc423392122b7c1b68045047e08cc2c382330d6e2ce22c3c5cf0b0d08fe4848adf0f6e28a4524823106da08fc398827114960a7411c8b4711962cc421f88d684af28a4568825710350ffe59888bd0f8d08fe11c89d310c208fc11983fe875312cc1d447ef830610ea1b6c36d14521a7c60983671aba2cb21b6cb39135a2b7c5988835117a1f1c38a83ab097a223c5998d7d14661fbc0e5836c9afb1c8459c84d50db20bcc5128b83183a2cb21b6c6dd06d902c60588b3496eb2cc447082c990520b225a6cb3b0d0a2dd2410c821169a08d26bdc8410e410e4e11e86c3072535e60b384f50a8135d65148d749a572ce426a8c98831b34ac59840c38186057c0c68b4494a306ac5284d778cae0fcc4b742bf81520afa6bacadf080135ce2598a2e9ae3171c6584d6f8c8618c4580488395122a3c4414d6d85722cea60ec4ef0baa24ec2978c1d1ad70f1c6b4c04f020d359e1bc895c843b088c0278135007a087403a4d6596720dbc2984d61843e05b40f34d5f8c8618043754d5d966a137419f8b5a82f72cb40d482eb00aa05ea5a1cb431671254627789509313032c4ce489f98ce227c4c48e889aaf01f46aac4711dc53516179824e9877210441a893e8cef2cec514867692672bec61d471992661c6261dc9a7145230ea69bc4f11961336e19f84dd08cd32c613685ed1a8931c60c4818710ed234e19288d2985f2cec280868917ad2ffe2d985c6945f0f1c517826c97bf1a1c5ef499b965a17544cd4bd396662f4c3844bdf89a60d2a49fc2d9127d2e560b6821f16b12b8e025826890572cec4eb87d2860f2b8c183476796f62e8c163470f96720c2462a43478c66) (ReplayFast.packedGroup 6 0x13540658a25183904265988b2d17fa2b0442189a71672019426a8b0d021231ec5c2833d023504265608109135a19ac0878a711666027c58682570396183c2838c54839726b404f8109021e095c0328ac10cd629c44d38b33167200ec26a8b0d03960afc2f085cd0416160416e826901be23740b082db01961d1a15fcb3909aa0afc00d801d009e032c65a42bf967200ec26a82bf02fa07fc136858108ca0b7215fcb3909aa0d2c01d88ed0ac2046c57e82690d0202a446541cb934e2c3459c84d50d16027c0878585009e0afc02789a7161a2ce426a868b158204243358a71166617040e585ed11b9072e59c8bb509aa072c586811b180a188c1c28152857f2dbc19b85ed0a25095e1468183034e14242f88bb50f29043e56081090cd6170404f89a71672019426a8b0d09e2043c01d866d023611b463d86010d1616b420f804f057e27dc2c2410f89e2019404f89a7167213545868b331a0623ac49d8257067a043c10280cb18f5095e2788513019628e208dc7f30d99043e26a8215009e069c0d48cea8213269c59c8b0d166a135432b833f08b602ac596406f814601bc09340ab966a227c4c9409f934e2ce426a8abd158a2c34179811b134e2b14179809f06b2195c36c82e101a61c9c59c806509aa2c34055860f0d0a1a0408480ab0c02183c4d38ac505e6027c1ac8657158219ac2e086d905c2034c59c806509aa072c58689271a06301c47585ad165a2d84073852f11ee2464054839282132ccc25b8d07180a043c08482031a0a23dc59688eb02fa10ea08dcb3504ae14c45998d030cae288c19f88eb189a116c057811b10ee0c140c488e90a1218aa1c9c1a7035207f4476826881572b14179809f06b2195c36c82e101a62ce403284d503962c345f98c1b156a341425d8b2d11d613c417882e901ce14bc3d4893b123207f421d409f85e62ce426a8ac5161a1d641ac8acb0a02195c2e2406580ca26ac5628c8880cb01945988ac506b22382032cb2d16622b0403280ab0eb219ac2e08ac516721804307861303962f8c069828d134e195c55e8b0d0a5e027c242860d096e341459988eb180e0e4c2a888ed09062e4a1c9c43b0c3a150a04fc9a70cae02ac307852f16622b0403287590cd6170459c86810d0a18043098ac50eba09f45f180d3051a072c58683930ada051c07e80fb007a00dc136809f19521c921c9c8dd090620040b986f9031210ec4758d031a0a0d9c1c945518aa2222463844838b8200f401b8d3504d216b404f826c81572c344d38b31158a2cb455e80ab17e634144758be301a613c4596893b0cae14bc59c85c309aa2ad460d834b078e1e34638843b0ad2102c59082d705d20c041098461198d09f6170872081572ce45bf85010cae1712032cac5135632245868b3509060a3458689a7158a2cc405585a70cae2ce459a84d1067e116c309860f0c021d646558d0305c223ac2b18b63024205c41e0806504f9120e2788b3909a2195c3048483154d18261b5837118ba23ea055cb31161a269c32b8b39166a134419f845b015e2af439c80ab0c1e18243678b2c8e7326ac65340ab851a195c59c84d1067e116c0578c75015613c4304cb5310f1169e5998b3511c214c659c8c13185112c60c1873883972b0459c89a7135a2c3406584b11582072c58685310eb22ce4065898b166616cc2808a3f165a23ac0d585a70cae1712258cb35129e12c459945c5907223ea298cb3901960a343fc8b33096e0efc27bc9551361072e5968b3913562b1464480cb13ae2b045868c0f09ee2ce426a89ad15822c343ac81cb0fca297c5e586091809072e3ac86010c0e183c5628ac10e2a1b640e582f3131a1e5c52f8b330b8a16b42978d6b083d13de298874b156a2cd459984bd0dba1fe460a85b316661f9427b84e8982b1b64179865718391d5e1708c148a5b1d5c296468d8d1a33fa258c4b1131a29e462f8bcb0d8223ac5968b39051a181c30784b1189e1a8c19f82df18c114c659c84d11aca14c42368367131a2cca2c8c591166508e67398e7d166a08e41f58e5c9afb22f433f41bb965a28bc5aa82eb1776013c0dd4bef869a2fbc07e40a789b2029a1d6c01307590b3659682f303120b3234acb3906b61a52591c245164535d6049863714870924521461191de2cca227c4a50c22113a077c31701dd029e02d80a68e7700540068c5d0e752c3e1b389270b522cd237ac6f516650f4e58782d902d609b41e383d299df2cdc2608321085929664eb8a58929f33bc59c44b1967210143ac894e86970bc432986850695128e59c86810962128a6aac0c104fd11ae2358b369aa712f42514d4f972a0f1a235c46b1509147659c84d50a3932de65b8b3881d7353c0754b118ef62c422abc04f0aad353e08c853c9a77091447d4d3786ce18341df43939666010c3f0839302da20023eec2e102e61f746a74d279ab60d0c00582c11b461e2c5968cc506ea1e146cf86ad0a2e0e243d687b11d2e3a044ea89cb1cb9239e59682eb11cd343e59c84d1114d18ae32b862a99e310140fc4b19895a343a4f7ceb3166e1dec6aa4821909e2c62398c829116e2082389c731110e27bc3894ce796621d744544ce3844e2cb21f5cce707d6319a448cb33179622420b2c92502c900be01780610a7131ee051806f1575038e59d863309e2091407146278c6e1d642808626984f)) (q (ReplayFast.packedGroup 6 0x1ab472e879d1672135417980d31226375466a85170f46399c43c898705e62ce426a80d30ebe1d8428685811e7a3bbc4f88ac71d8e2f2c7c18ca110560c2c14688e906ee3d6415749879676101432b84f1056505d659c84d50b0219b401d85bf17ce09a4412858502ce05d4111835104da028c53e48d196721c3c50582f300ba1b9453c8bd10e96234446b88e3060e2f2c59d430795c227c44ca85e515e6160c183470f967222fc599870f1032261c38a470f96662ce4179805d0cda16fc47084d500761604412870f17ce059c2c283510ffe028c53e474b81a61d843af8cb70e9632821ffc87907fd2f463728a0b0f06032c6564bcb81ba32ba0bac21f02e91f9e5448a6d14c1133e59a87950fcd04fe2c2865709e21a2a074ce8b1ce6333a06ec0dd01d1049e051813f099e049a262cb35067e13742624bc9966e0c84318842c882b105459b47038cae20142b142b185621c0a2abc01d00360f1c0658556976f2cb401e801d0036006448c88010356170433545a18a16168452e45898a1616245dac5c10cd510e62df85c108722cca0d7c269035e123a2e9c8eb0ba62972568c5ed08952656326806515a10ab603e8ec7055923de666899511ed0aee15d8bb884673cf443f8a651da611c43de8ee70f862b941194a3f9b2a28fa5d1c87f14c92e3e68e8106970f19443228b4496c3135459c4b538266342259fc6b31d8e3b3a472c09311c90ff61fe8b38963722f43024ae98b662e524a8c5d512a11d36369866718390d36278852e80eb0d340808bef008a2ba2029c22300a601d2366c3931b2a2bc21cfcb3909a20e7c366874d11d121be733886e8f0722fc3c1429f853e0a8c0924511967631742884b1585b205c42d98b1183562a7a57ec6d90e4e335a554c8c1116e153a4eec4d51945268e1bb8b7e8ffb1ff459b4679815219e2349ce690d25228e58889ee8abf156c5e4855e87eb0fd45db40c1818234822b2c5d50ac921ee40f89a28bd716cc4ee43e390fa0b3443d43cd8bd6228c59983cd1669036606c83e315512bae59a836f1ab92b9e68083b90f6124e6596821504460bcc49c8a449447288c59c4ac58d26308447b8ebb152b3cf46978a648437086c6254a698f72399c3e1887914222a445728ee71da60ffe66688f70773300c73e42ab87fe2842109c2ab17620ee2023c4d914d100ae023802b0425015e02b8c16934717cc13449678cca120c596491191d62cb41758187009e0bda408c4b30b9d005e59a8017002a23a440846478c72191a308c1351ad1112e2778b8a838f259c4b18708823f1ffc0e3831f023e14ea178c36706b61842098cb310bc60cfc202840900b6137454a82f11222142c49d855f163a032c2b5844b0261244659d89a316390bc654a84051676178c19f840905d20bc458e89a30a1624ec2af8d170196102c4884a958306204c1844a8d90820bcc1ac437586ea308c6ad86a884f309d413c80f894cb3ac459b8f3d11490bde17b8b2c8753024c1d440b189b22cd45968837016129663aa8235189528fe5648bb910420aec4c647fd89661ff2512c22718dd288e268835b1931286e1138c4a93ef349459c44798c7e2cfa239c7ff170e1ffc23984791641275632b833f0819155659d86570aa926ce3548c4a931b36a4625453f8a862e8c29f49438b8229cc2a146559b660d52253c3670c1a129a035c9e90b7e1952033c06b00cd045e08b8c231ab63342433c867166d24066288ce290cf24245778bd110cd221e2d387790f1333640e58cc48b8b1e242e246098e021e5c3c583930c111aee44386ba86a7169c1a948f79d323092444ce9919851ec674c87b090ff3a5c66147a394361e8a43cca1b1d0521de4ea87a290df275474148219b9630e21a1c3431b411f961a18da280170d0c00540cd819a36823cbc0cd1b451c06066800a87330e646cf437586ea1c023bcc3750ef1045e08b87008bcb17946304795971e2cd4182818311d11e1600a88208a0b250c59c42c985922cc20eec50503b90b6e16d8b308697137c1a5473995ce2cea2b9c3f30ae51c8e2028b388e272bac54646e18e462cea258c1a7096118766be8b308a631d04389450f880e2a521c2cc3316590c0e00886e0831f37541ba8779019a2c541c283030a2e14c40c742db8ec2143a0c7cd5b165a33644b28c10823737546ad83431b52046c0c78303162a0b6a209cb2d082628dc51a8d5b06862cc441a8dd5046e094451e8cc519b20dd44b28b1518221872209cb31046e356c1a18b2d106a22f43c28b15070a368c39c8dd51afa10fc51e830319b2145c4b28393182221c44378cc508261d8452c8b39166e0f440498d2319dd1e1608b8a3d19b11ce66ad8343070a14c41c48dd50a2d15461608d5b068614c42a887848e4b26c469542379ab60d0c16083851baa0c0c28b82370a6118ae26a8b1a86e726cc1b945c58f16171230ec531070a182628b83028b8b299418142db85b6145a2d3c1170ef1154608b837519b221fc66245319b46367c356450994521a7a241c18716390e4e6d486b511390e160058da30f150b762df8d6085b7368c6db8900857f33644b28352839723844d241b7868636540058da10f15046e6d4800b0f261e2c35a8d951b41043e59b83f9178d0426494884e80cb0194596409f836e275a032c06516622ff4560884280cb042404f8b3900ca) (ReplayFast.packedGroup 6 0x21e457383ff0f723b4c7738eef08922b941b383b107462ccc6038f2d152228447c1865709e21a041f845b5906a1d5c59b8b3907de0db426a84b3019601742248367085e0f1c5178649025110be5ca85c10d6e179c49d436d966e0c7c4b7836d085d04960d4805d06b232cc1798bbb024a09b4054817d17ce209433f831918da27a42da475780ba20d45708c9f121614bc59c84d50196081c5938783078e1d5c48c47e59b8222546df43cd8046008406c419d833a067c1e641a38342068c1e644a78032006c06c43239672032c02e84d5164e20d43f288bd1a321eac51c86110fd220d45708c9f121614bc289826d067e111c49d8b3511d6129c191846d16651fa628e8b368fcb017459c80cb0fca081c28e8b368fcb2ce406587e51672032c02e84d5164e20d45708c9f121614bc3c18919078e2e3a3f2c51d166d1eae17989988b0b22f441a805d0ffe10fc2c243f181961e845f388dd07e228e42b382e919e90ec626a80cb008626c405483b0840f032c41a8ae1193e242c29787a117ce237451c820703fa23b23d0c4d5019602a42c089dd040e24ea3c1cc4f172a24ec59a88eb08711dae17985fc84832cdc2788b8d04811d7e4e58e5c8eb7333467d80dc8a0716dc1b1898b0a06243a395c4ef123a324a2cdcb3b106a166a392c559088e232a0f6ce67072a39720e7c1ed039d1a467c28ec70d2201f477185210fd11c8e2c8875a8b0b0bcc2c2470f8f2e284c4e946ff966a275409d46af913e31d21d8c3b11a31074603481d0854302bc02e88eb0cfe0a841f145fb98a21abc6ad440f94e617ea1c5cb3300861304190840f175a0e2a18acb3707f213043f98093062a213c54541f9983e07e2375c1b911691b9e1ca85908bf722f42fd469998a21abc6ad439d8e561a644f5839c8dc328a44d046998e5626a4388469586b20bcc2c282250dce323233fc05d11d60bda1dbc927076e2cd232dcc271d75194606385048c77358c5124625844e314209fc96112da04fa2ffc6b506a917260378835167621043918c3e8b131434796896d1ce61eb429b87b90f8628445488ae51dce3b4c0748e5d0b7e0c845ce44358ec21d7c30a42fb86de0bea06ac4d911d2035421a453b924e301a24cc32506422f4a24acc67111110d60348124864729e453040b1966a0dbc058430781a61c52157ca710c2a297a138cb9f1ae1095e627833883d307240de858481d325844b680e881c7038c366415989b21a5209fce8b0c49049e32884db10b5047e1908631173d022659b84c101122f22072cbcd11ed037673383fe81af3144564406f80de22fc655406f81ae047c5388b3909aa017406e859b05e61b842048b3b14522b7c375866700de14ec0728b3716e619aa08fc05d01ae03742cd86e1167628a456f86eb16662ce426a82f30812199c0378581117e039459b896f0ffe16140d387c70e49039645f87331356163c0c640dd81ba2ce434480d705e622fc02e87c70e2a1d843af861501ca035c45f80dd16721c543b0875f0c2a017417984d50f8e125434485810e662bbc2c78c8b00021724599803b04d204ec421825681cb2cdc59c84d5092a160409d85e50cae29c412b87251665035e06b88bf1955035e59c805d01ba047c0728127117e2ce429d80dd00ba32ec45f82f309aa1f1c24a8107166e249c2c089f101ae06ac0d48be70d8219ac412800111d617040c682cd0c22232208fcb3b05e613c432b84d50b021a143408405117e1f1c0838495024a050c28988dd08ae2f9c09f40d7966e0fbc26a85810b0a00b410f88070ffe0cdc18f8a6310da357c21a8cb10916209435b811f01ad039645f8cbb01ba0abc02e88bf1672049c29d815911ae0bcc26a87c7092a041c505817115c2249c64a85810ec21d7c4f88ac710862654432832301ca1a2430786010d021a1433581430e8503963e9882b08121eac07281e90ed61e843f6827081cb282c49382f300ba03942a781ab17ce1b04424833d12d612ac622886c81cb161407285890d150abe0938b390a760bcc02e88d711c605641578a790dca3254505830717a10abe1578b3689071994241412791c2017417980dd09322ce459d8b3309e2195c297866d0d0a1a0426a85810b7e00ec5f382690b0a12c40b382210ffe17fc09381f2828717b40a1814089332ccc0accb3900ba0bcc26a85810cda056459c866d00ba0bcc26a858101ba16fc01d8be702e220942c2865b06a2184c3ff882f092a12644954159966e0c842df803b17ce209413485850d32059c5d08d790442088c17b863b0bda178409381588cb72094134869902d21bfa312ce730a290bc61b782f08a77017417984ce855f249c26a83ef117e29e415785e70a7606ac312867e8a77161410a81d30392201c3ff85ed066e0c7c226886d0a76142c5a7462593e21fe2267c4d50b02133c00b8be6827704ec59a40dd9672037459b83ef09aa2f3a157c4d5019612520bac65709e2189206ec0dd11c104ee6ae889f11d1037602e870f01ba29c409d88bf0e2904ee59c82f309aa16043b0875f0c2a179440c880b06ee2b2a06ecb390cb601741798b390e1e23447968175055e282c06e80cb05e604ec083465b9676101432b84f10565037659c84d505e601743c180dd01962f2c0da8ab50afa102432d8ca0855f356c0058cd90b4e358c51287e50f16089c6a38cd118a2))))) (q (q (q (ReplayFast.packedGroup 6 0x249c0fb8721149a07ac1278a7b0f221e1c5c18995109200245798aa9095619cc382870b068212020fbcb35124e2b844708005106a1c8413e8a4d03d6093c2178a7b0f221e1c48c8b83132a21243358a5d00120d345798aa9095623cc33987050e162c3423d41bf93962cca0dac0cb09aa039c57088351216327c103852f009e07da061c1bf0a1a3cb459c80cb09aa039c73986b51b5233143bc87010f260afc51287970726030c72e879d166a2ccc35587ad124e3d647638dd50a2e2f5468082a1117a1eac53c87f90c22356c2f3850b03690a8659a80c316661aac73986b51b5233143bc87010f260afc66c8a250f2e0e4c72e879d0f5a375428b8bd51a0206fc2868f2d12ca3cf47ac8ec71a8e089c1cc8cd51cce39f463388891da61efc3f583811dde31ac2c88cf91ab506d62ee893b1dde18941028cd50cae399c7c181b4837f030c59a853b166506f67348e7d07d5030e0618395166d030e6628779057e28943cb83931baa145c59c80cb09aa039c25b84131ce620d457080c3037a2ce406584d5096e2cd42848819008600ec55285c1094a0d7c6a641bd939622f43d5899903d618446ad88e30bba189466a87a3179a0a8428581bf038a06f4665835104de154a0fbc20b03ed0bd630881350ed5030e5708cc50ef20afc51287970726375428b8b390196135407384b7082639cc41a8f591d8e030c59a85091395030e796850d139622f43d5899903d618446ad88e30bba189466a87a3179a3bbc150850b05ea24ec2f085cd008616fc2d682dd034a09bc061813913b10bd65fa826d01b20cdc2978d010cae242c3dc8f83161a1f0c1198a11094a319c5488e7d15ca399c7738e5f1da60dec6668a631d610aae319876685433bbc2868f2d1ce62cd47ac8ec7132a1fe45c185bf0cd62bcc72f8a7710ae399c6808e7d18ce08cc7c18caf0c1e0d3430085ad04d907de49d826c83eb18cc5bd41eb916e34420e7c3ef09aa2e9a0dcce731d8e16545ea85371cce06d628a823282c721d437c8ca682bf319c119413f9a821a8209dcf830555049619b856b0ab50016002878f069103a63368065896e010c2df8c09109e132a02ec4f303e9001641a800500de1c9a002c13b00ba2ce431580651dde089c66c85a7198a0afc51287970726032c45e87ab0c2220d426a8d1901521c0435a8da90f262c9c7ac8ec71472001445e805d106a13540658d1901522c9c262866d007616fc133850917ce20940b383510b0900165998e5d14f20edc3ce8a5f0bce2984603850b15822adc21d893b1f060a843ca8d5b17ea0364136866f0bba0014628889b1b6622342ff8b371d661622032c83500ca01bc393406580ca11c47778cd90b4e1c046a381170f2e1e2c1138b3909aa04ec586805d1d8e33141c389650c56032c2598c511b520e4c60286b51b6617fc1c4813f02762ce406584d5161a01942598c05177e017441a89bb135a26e44db80e913962ccc0e781eb19662eec2f68d45020e29f4092850b057206d437887070b8235c45d585c7174a108422a835704d9049606584d5177e01742f28b830b8225bc0928d4e827f3acc4e58b331cba301c43b8f2d0a6e1ee43e1815f19b2045c1c38c5112ca33147778f591d8e13946a28dd51cce03740fb81b90c6a07ac76982b90ed2067452e82f50df6356c4b6813f19f239cc296415f8c22057c5608f8302c6356a0afccd91a8e045c1138c511b66135402e85e514ba057c33f8f8302fa28ca0f5c1b90c6a1da417a833281d3301c4e58b3280cb20d4032806f0e4d01960328b3900ba28a42f28a7113962cca032cf2d0a1a04ec59b80651f0626b47588eef19b2169c3808d47022e1e5c3c5822716723cf402e88351eb233141c389650c56032c6288da907261ad46d98355071203a466c85a71a8e045c3cb805d0c560e4c380878b044e0e1c6288da91b661ad41aa83890a1a2cdc0328f83135a3ac47778f3d1eb20bcc27283590f4606e431a853705721da42f2864d0af62be44e58b331cba1b0453580dd1cce15c409f88a481d318444e58b331cba0edc43b85370646089c66c805d1ab6133c3a8896d0d5603a45fb8e7303d50c8e52e82b90a1a089c66c805d1eb23b1c6ad84cf0ea21ba45fb88af14d1099e3368b8883d73274452418b8b0e2e9a0b1ccd90b4e045c3cb838718a21ab4380878b071236cc2868965198a3d643a88bf70f4614dc3dc87c314222a445728ee71da603741ca8e5c82bf33642d38d47022e1e5c1138c510d5a1c043c583891ab6143479684711eb23b1c3a88bf70f4614dc3dc87c314222a445728ee71da6037472e8947098a3a2c2c4413b876222f402e883506461f1c59c84d51a3202a43d58107027628e41b688bd00ba1eac41a87c709aa3464054813b1472041c570890b193e14bc28983c7088e0cfc0be893b166a21ac47585e10e7e2ccc25b84a51362058c29f818b0e8e099c0af81eb0bf1099e02e8835117a1f1c3d58107078e099c2b7436d966e0fbc259836d078e12941b383f1166629e447785b58bce142c49d43f186ce26c427a8163127611342e085e682771424514813b18150ec641a83b100de1c9a1d8ccd90b4e351c08b879712ca33141cc86ad06461c043c5805d106a3d64763850d0eae2cdc75984711672135431580cb07de36a41b686b51b660d541c485b5034e375466a81ed0f46) (q (ReplayFast.packedGroup 6 0x22040c80d01020472088c665030e21ac4a583c717d2178449d41099672135402080ad05d62cdc33280cb020e2c3415a822a820f032c1758a39015a13544e88665030e327c0da894b10d610ec6a789dd0bc216f40d282bd197d04162688448811713d43f740418116010451e805b117a1eac26e8a7d01520cfc41a861d01a6329459c813100b6178c17b817d03060f1c40988e9104a044457b408b820a20d404589f1117e1c52045cb390116010408383ef09a20cfc41a8ae1132a2e0c4368c4d08320fbc4948b1d03062d6a083ceb3011611c47638dd51a8e27e408282c10f2e0e4c28b8237044e356c34d8cd919a2314466a87a30a6e1ee40208b391dde22fc41a8f590a1a1c540698a231cba03747698ee715ca0e8c08386670cae19dc09d410792520fbc2688bbf067e178c626896f163a2f9c5b7818311d22b8a045c105020e27c40454107820a1a6c59c8b3715c2010441a8b8300ad04160df81db106a01040df88e102be2cdc1c58b3907de12cc48e81050e6e036439e817d0cce2c72082c109020a3e0c28684711d8e351c4fc8cc506ea375430481070f2e0e4c28b8b651d6614dc3dc8e751eb2078459b83ef09660e2c2688a71180a297a0f0cf2d1dde253c3e18e5d11b628420dfc15f166e11c47638d4713f233141ba8dd50c12041c3cb83930a2e2d9475985370f722ce473a822700820e1c37f84c518a2397466a8bd511ee3b4c7738f831eb2143402b86670cee3cb41c08a1115223bbc572415f9672057c020833f15c2076c0fb84d1106a2e0c22d81070dfe1b544c989ab051a32220afcae11a8e27e466283751baa182408387970726145c5b28b391cea089c66c86ff098a259434c8e5d19aa2f547338ae71cfa3bbc020805b09a2032c5938f830bc620d47ac8ec70a1a015c3338b830cee142c796893b01b2057a0c5c4f10d45058619f8c4d0196016c26885e3113e0d2c402870311d22d8c0b08121078618441ea83d905d2164c254410981a60d22082c9291026134419f85e3113e13c42e18657171a1a8c0848269160e2ea42b38069020a1a142b941078082041c59c81bf1d66062c7c183ef08e214346a389f9198a0dd43cb83931baa145c30482271eb23b1c6ad86a918a233543d181ed0a6e0ffc3dc8ed31dce3bbc2d48ae50746284454889791e5906fe0f081db037d078657083ef09a22efc02d833f0bc620d402b8b830b52142c1cd893b1902298a0c5c4dd00b60cfc2f1889f07e613c432b8b8d081a2efc19c803d18f20e6c4ae880904d1041e0838041166e2ce4758818b03b606fa0c5c0410316032c4b281311f0614346a389f9198a0dd43cb83931baa145c30482271b523d6466c869919aa1e8c29b8eef129e3974733887900ae199c33b8f2d158a33e46ad41db946e28d464741bf8262204c570833f0bc620d45c18b1d189a25ec0be818311d21174412833915ee149c13e8bb680af016c26880cb164e04c4409833f0bc62c74626817d030623a422e88250672015c57b852714721a2c28f81fd03c1062e0658131129e2cca083c0411672134419f85e3113e10142788657171a1a8c4bd868b02420b7c01e86570b861014409833f0bc631341a58c7911d20f544e387a90a3e149c16b81da818733141ba86a918a233546d48cd912ca07b467c87510471010641a80c30082062c51b8a3504a100b6027802d020d062e59a80410ff22ccc061866b03162cdc59c83ef178d062e59c8835031623343d7817315c2265457c8af30f3613540fb8b8305b618740f589d71056034c3a588b1193e307c63d86850d020a540a08942831720d4570899510ca1c9a020c0c3008227c4045c8bf15550106061804111c22692020c1bf166e11c47638eb31ce62cd40208b330d561ad46d48d4713f21c043c98e5d05821e5c1c9879d0f5a14dc3dc82271ab633646688c511b660d545ea8ccd1da63b9c6ea8cd51cce39f4633830d07420e8c79e8f5901163cb42868a910f923d0c7a8853509d60d3c62383a5127a3cc4777807c81172cd4020853b166501060df8b39106a081c59b83210cda12bc1f7804101162f9a020cb37064216fc26a83ef0aee0104407818b0d3906fe06181bf11c22692103c27304c2143c258826683bf0d3413641bf9a8e27e466c81170f2e0e4c59a80c3044e39cc6ea85171ab633446288cd5179a272c5998e5d0d56399c73e8c671a8e27e466c81170f2e0e4c6ea85170c12089c6ad8cd118a233543d18b330d5634042868835117e2b844ca8af315f206fc7968b3314161aac4938c951672135406580e71eb23b1c0f5866b1a2e1c542a785c11dde18443b8870704660c942a38f82837f2ccc505892714e2054458281df0ee220b2061c0c3147a030c0df8a37146a329a0dfc2d9037e2cdc59a80c313962ccc2388ec71baa39cc3558d270f723acc66287791a8e0dd43cb83930a2e39745ea8ccd1da63b9c1138d5b0d52314466a8e671cfa319c18682071f0618c42788b3907de12cc48e834901a614ec33585c10b8e2eec5e042079eb23bbc17341bf818628f40df41f7880a102436a41bf81862cd459c8ae1000a20d40df8721069206a40d388b7118229ec1848b83132a2bcc57c81f7124e21245548673095628643828787188a29ba0fbc0c3106a1c841708b330086200a0dfc0c300132cd459c8ae111c2001441a84d5037e) (ReplayFast.packedGroup 6 0x1d52105ccc50bb9081e2ee8a1a837f086c3aa41b99cce21620b9c7b50835058659c80cb0a3902c659d80b1000a05cc2808657056502c60028b3b0d122ce2057c4df10b5018661e8a5280a73aec42c875f1ccd012617988e308a602c2002c05300c2001459c80cb16762ce45ba8657080a25ec2f1818b0bda2c740b08a3906e207f40244053800a2cec029865d00c22ce4367889f067e141c057413d9d8e081a057c4d110262f12029c0051676195c030833f0bc606e4470882909e2062c58e8c4f0fb2062459c84d1080a257c0df845b024202bc440888b0416088c2b38685028e00f4029813d168a0b5c5fd81fd0601082e30d80690d5d081e3f58ed303c321fc1dc8888833306640cd8ca6839f008400f8019019635ca0a1c5e309ba050c0c541bf96761a043168174837301840028b3b1672195c202881302c105ce2028b3882c702b426a86ca80c3001459c8a9700c104960b88b3b0c6230fc09289e281c712dc035404186be0102033c63303ea107a030c06116ea001459d84f10cae0d3459c840500c2019c5998a79166a249c45e882909aa0b243e385e705e631ec49d861104d9019e59c8005096e2cec202806b06ca056a030c061000a2cec59c84051b521ad46a389f90e021e4c32b8e73166a3e147ac8ec71baa019c5998e5d0d56139c3d681cb19b2058c08b8f2d0f2e13c428680e30a2e2f5468081731d6208444b48e671cfa319c777823282e72cd40338b330d5637546d486b51a8e27e438087931cba139c03081cb19b2045c002879716762ce4202816301c6145c2868f2d044e3e147ac8d5b19a231446d98cd51dde06e20b1c16308e2019c5998a711ce637546d486b51a8e27e438087931cba139c59a86ab0f5a249c03088bf000a089c4148f851eb23b1c34d8d5b05823364668879718a20e4c66a8517179a399c6808e7d0f72319c4448ed31dce3bbc173830d0d2e1dc438a416380ce2ccc5388b35124e018445f8005167220a459b87b515de282c484841b0d2e1aec147866912e601140b98b3b080a195c26a871f0bb20cf419b80a90ffe2f9c0f2827504c233f20afcd2b06be26c462e867882b72cec202866d18ba30fa033cb39096e032c0028b3b00ce0efa074c2f30c2209b2033c7f309ed01866a389f9198a0dd43cb83931b521ad43808793000a2cec32b8e73166a3e147ac8ec700c22ccc72e86ab0f3a1eb40338f2d09e21434074821112d21c3c5e68e671a0239f46338eef046503a67398da90d6a351c4fc87010f2633141ba87970726018472e879d166a2ccc35587ad1d6214dc033850d1e5a001459d8b39080a3e147ac8dd50a2e2f546668eef14ca319c73e8e67011325a461f406796722cd40308b330d5639cc6d486b51a8e27e43808793198a0dd43cb83931cba1e743d682271ab61aa46288db306aa2f54680806714e219ac5168a2b105200147ac8dd519123364777815a80cf2cd40308b331a8e33141138d5b14e219ac5168a2b000a3e147ac89651d8e2cd459986ab1ce636a435a89f90e021e4c1ba8797072639743ce87ad0d5231446d9835517aa34047588ccd1da61efc4148dd51912335466c8e670ea233e411d85910fd6237c77782e680c32ce441480cb000a2cec2028657096e010c1a684f10b7e19b40af88e104fa17f411e80e910022f9c0b6806704da188467e814f00c2053434285230a6618a411781530111057e33685bf096e20a40658c0f05ea09b45ca893b17ce082c3d0415b88e23b1c3dc8b3516661aac72e8cc506ea089c3548c511b662cec20286571ce63e145dc8e671cfa319c4448ed31dce0b9c57288df0746164467c8ced0d22207c31b86850d0233f427881470277237462e412584ba069208ec0cb008612dc59d8cd3183209e4402861e822339cc59a8bcd0eb5010602185bf062e0e32002c04109060012040c40508121fd2035c9fd1671017659c80cb077d00160408a3d106a020400288bf0e41001600280410cca2ce402e8019003e073a02ec04102222ccc59a8927180e049441a808104fa001408e805d11d6168403585c704da00f45c9405d966a04445998927106a020413e8041024a04740d381a9000a2ce42598665030e017428588ed0ac2205c1d7405d966a04445998927106a020413e8041024a04740d3800516721b0402e887a824b19940c38125129623ac28586c08257146c295411d885e2462088c081147a272a084c82511d9020600280410cca2ce41f782b50f4900160028a3d000a22f441a810916721f1c5868b35008219943d284d50102044400288bd106a042459c87c700820bac056812b026e2cd458684d50bb2337428486650f4a061c236811d0a1621ac49d85e102b61d9a08ecb3502122ce45868005117a20d43e384d50102010431580550cca1e9452e88eb127617cc4124111966629e42da87f88213001451e8041166a001459b8c9f129622f441a80ad021229e449385e7167224ec3e389dc82132ccc02080ad05d6001459b8c9f129622f441a8043167206d43e389dd0256069416e82e3022102063068c0480cb09f40324005966e04240024009951e193a002cb3909aa01040568665000a002458689ab08b60d044708ae1166a20d40ed8997049e26540b1866b0f2217043ee8b33124e2aa4382400980822ce406584d5015a2b840ed81f70fa622b40c080810352))) (q (q (ReplayFast.packedGroup 6 0x281c339888305310a3e6a38cf90b223af476a8ee705ce195c4aa88a31d62207c40282690a962372137c00500162ce42cd86e109e22f5a08ecb390076010c25b80cb00160014370859b051e1a045de86850fe60b645458b57183204744c482690c061b1413b826f100a26c43228203061e2c84498826c851f00142cd8b39096e32ba133c5370f7905663c2826880172ce4065800a80df399c18a8e5c80170a3c285800b0d9e0a3c5168a2b00de2c941a4406f90520a3c5168a2b19162ce400281610b362cdc0058dd512ca089c66c8cc5110e0afc63785fb19aa1e5c1c981ef02b2397475986b51b521c043c984e710ee14dc06e85e3051e28a47c28eef09663d640af806f0eaa099c002859b166e18c402d8b3909b220a42f183f9096622f4164809308663294179842d0226346c17b42679a8e1d446ad415f966e18c40e783f90b52178c1d3839b198217b42af817d03062734282400b8016057c599400b851e28a42858b39166e1b4400540f78aae28ba005c28f145a28ac6538829051e28b45158c8b12ca2ce400281610b3637541138b35124e356c355828f14523e146008eef166e0fe42598f59039e002c6a385e711ca18dc049881101ee10c40e18266851f2ce4002859b051e2cdc1fc84b30fe6239418c884e851f0a3c59c80050b362cdc1fc8295167200140b0859b166e0a3c53883f90966297c1b384d109490a564a78b32851f0a3c599815f9672032c002859b00762cdc3f9815e851f058459a8a71124e297a13cccd10f121aa213ac1a703062912139cb25098506e65998e5d037108760d582eb0439058659c800502c21a242cd4161967205840028829126630ba0b0c161166d099e0898b6e82e705cc34b87770a6109860d0877c8483399c061c8591d7501be7598e7513223aec76a8d2d0f820b9c4f78c2d094e0902005ccc50ef2358c637879707261aa462881ef1d6636a46d986b519b21d445fb81111ce6002c3c983890f5a14dc59b80c300de093e6628cf90dcd01be75d89ef1daa34b43e082e6809320d400288bf060e2cd44938c950e4e07ac0378049076908fe4f88714847727c41b982b88473249c424842a8467238c4a0422b86b6325a0f7cda90d6a19520b3c8bf16921724375413d917e1ccc38c87150e4e163c2e840b18bc6016c00280b106b6136459b873315de03d404b80d30ec20cb430a813d0f661be41668726827b17441e289ec816312bc1fc88bf06b6136469c8714812f22fc65d40819baa2a5c66a405781022cda002cb39000a13bc02b80050cca2a1c04b80b1019628f406440f385da2f7a04bc00500ae249404b8b3881930bac51c409f89de199419b856b0ac9025e0d5848f0651015e02b8b3880c339745998b351ce61aac6674057800a015c59b84b307de22aa02bc057016228f40308005186a2ce404b84d50196039c599806100ae00140588ae1117a175441a87ab0c2228e43a68c1d12a2022c58689ad07560c2c325865f17060ddc6a982b9097612342c68a370b021b7450a889103de0f6a04bc00509aa032c0738057016222f432b87ab1839018602b80b1147a018400287590baa032444784ef1606199c59c83630d0e1a0c26a80cb01c60c240c187250875018602b8b3300c22a0404b80b080c3015c0588a3d1672015c5998a7909aa032c0738005166602c43ac805715c222f441a858b0f5628e43a68c1d135a0eac5c184c705720be4192844a80af015c0028061035608aa030cb3900c22cdc02b816080cb09b419b89e480c302c441a80611666015c57081db03ee321c5c1899511c200140d585d509de16cc17d8b35154e07ac1ac8a4d0a9e094c057809e80c302c45708b3300ae001441a8aeb00c20204514899515e62be455a84c70e2605440f5845280c32ccc0028aeb0d56375435a8da91a8e27e438087931cba139c66c81170f2e0e4c28b8877016220d402b8ae100ca39cc5ea8d0109aa032c07389651e7a06ac1138ec71e5a14342d980610b6606ac57484ef09aa032c07385d50cae170c202834b040a241c239804f128a2d640b38a0e80c33e0c11983ab04723bbc0b080f30f723ac466287c3199a17ec7698cd51dce399c57288591d760182032c36f16fd015e59c8065166e0fbc09e8005096e015c058883511c208ea032c0b100ae2b8409e800506c61a6c0d588350b3a076c0fb8b830e6a14bc032413d800a2ce409e8b3709660fbc058883500ae238411dc1ab15d2247413e835912321cac53d858708d504f6058805715c2001459c86830d0e20d459988e10356162c2ce81db0fb607dc5c1852f154e2ba40f5827d06b2293448c897b166a249c2a7809f8d361f143c78791047d015e00280b10eb220d402b8b3906c6135406580e30892039c5868b3715c208ca02bcdd51a8e27e466c81170c121e5c1c985171cba21dc59c80cb000a2ecc26a84491d6214dc0588b3715c22ccc57586ab01ce1a0c3438eef12ca1d647c18f3d035620d4763850d0b6604f45998aeb0356249c2778ae10196175419f805b00ae1f641168b831216295451b8695013e21ca09ece7317aa333476987bf04660eac26380f303d633141cc8cd51cce216409e8ebb15ca3b3c11c83a31dc601f45298f2d0cee1c4c2a7815084732c2c520423383562ba4277890b0e9a08141798b5f17f508ae2818b3881e705c4079421b840e) (ReplayFast.packedGroup 6 0x2c659c808105920bcc41488bd0d0a1a0406580b109b220dc0a18ca481632ce416482f314f213c40658b35124e179c26a80e70cae24ec30881de81032ce42028b3901960204278802f000a135432b834d05b22f5c47d89a704ba06d40d28c64812f20a40588004810302042028b38810329e445e84f11672032c21385e70101020e2f18256810313540738bd70cae24ec3d58611040901be03789ca80fb33446ad406f96562cd453c84f1124e179c59c80cb09aa039c32b893b05920d34074402f805e2ccc0878b38805f002c59c8b37005e20a447080050e921a6c065806e80e717a40d2406f87f212cc58781cf00f900be0178b39166e0fe406584d900b62f6c251868500de194429c84ff04060612037c00b16722cdc1fc802f09b201cc5958b0f0c623cb427885e3120601bc3ff8275110a1eec04b83250ee21dd437a86f10b8216b40408d7080df089c28684f11656397459c8b3701962f6c6ea86b519b2169c3808da90f26139c34283f912923d6426c84a312ca12cc7598eef198a073c0af8b55057e39d468a87970bf60e4c0f78cd510ee037473385371cfa01bc7448e8b01b20f5c627816d02fa0552037cc671d762a547c286130c0e12c413b806e81030f74660407381962cdc099808f157601cc219406f8f0a2212017c02f0396089c66c85a7167204f40178d5b1ac631bc59b800b120618c4278811b0302031c0b983c70d1220a40b382eb1baa3d6479e8b3507f212cc759800500de351c2a8841504f2145c72e806118a20204309823b0cd61b042e089110105020659a86ab1ce608dc3d685370a1a3bbc59c8f2d1f0a02041208d2e82372ce409e8dd519b2169c113802f1ab6358c63787970726145c7598b350d5639cc08d87ad0a6e1a2441481671eb22cdc005890309e23cf431883f909663cb4002872705e601bc6a3827918a2047c309823b0cd617042d683c7010600f45c940838962032c59b84b31ae209c40478083063210cc134807300aa04ba08fc50d1d662cdc7778b391f0a02040888d2f1d762164733810f1cb901be39382f3166e240c27889270c6229e42f3806f166e18c408f8b9f064a0582037c06f1982013c10a898503d2071424c853c80df2dbc0e28d70805f002c59c8b37027a1a24342806f005e238441485c309e212cc00280cb06b209f43b1817b0cc204fa0bdc6d11671048e18c8be6805f170c59a84b30196031c0c0890309e218c40b98a2f037624446608bbb087200bc09182d703e505ce0b6817b0ada34f4134406f966a2ce4414806f000a1d244708b370016249c25980cb039e01f2061c0c31a5d01f648184f10c6209f45dd8a2f041e17b40be81a50b82222c2f383c90ac101be6d48cc50ef22ce409e8dd50d123d64113800b0a1a3cf459a86ab1ce62cdc7598eef1e5a336415f818f12ca31bc3d687970bf614dc1c981ef19aa04440378b39027a032c342800b0b8613c459b8631096605ca037cd4700de216475d8ed51a5a1f04572838115221f247a18f510a6a13ac1a78c47074a24f4798807d13de093c6ad41738b9e05c42a581d90a85058653c86e51496091a07bc0cb096603da09ecb39166e12cc657411d800a23bc058c167047502ae1a98c6e801702ac005800502c2166c59c882901ea04745de813d166a02c45998a7110ce059c587861514bd04760028b390b3602ac065811d02e60d9c5a08866823b04740b9c00516662ce425b8caf0b3504760558b390196002c002859b10ce04742cd886707f229c406586e102e6233c1b2835f0a2104765ed8b34815702ac1008b33023a249c6ae411d8016080459c8261097a02ac599890914e204742f18709067e08b2130cb39000a166c1308bbd023a02ac5ec4261823a2ce405580050b361364409849d0fe60f3a055c0ab02c20804599800500161d141b38199055d02ae59c811d17620d9c0b0800b000a0804599890914e2166c0658261008a316443984c714be31b42858963195e1a04342865704ee02ac55d42619672032c08e8bb106d600142f1859b04c212ec2458487024e09ba130c16106ce08045998a7114be142c59c80cb023a2ec400288290bc6166c13086810d0a09cc10186a284ef080c2f1833502fa1572139cce101f509be44f839f01ce050a130c005195e166a100cb3901962ce4002859b04022ef44a7811c84030474002859b16720d6c62d411d800a2ce408e800b0dc22a5a08ec00b000a058459a871915de2ce4414811d0e8a23843a48a1d190a09f4100811d1052002c0028161166a1d1413e8b3911c232140218ccb04ee2dd40cc88010c2a2ed2100cb3314e224244938c6d14be0abc5478a89145a1d943798273131e1cc469988c1008a04043eb83bd01f6025425e83ec823b002c0028b350b362ce4065811d166629c448489270fe60b641378201097a122c0a88c5912ba26145a98cc109e217b432b89551a95080659c800502c2166c13786850d02002c3598b35023a2ccc3558e73198a1de43808da90d6a1e4c11382bf18de1e5c44e8e5d0f3a1eb46ad85dd18a207bc5ea8d011baa3354733885903c21ef43f98eef0196259466c86e11f0a3d641478b33124e2424538882915de166c45e87b70d3e1f9c35383e1053a09840f58a8f077a0a54599890914e2249c1f088bd05b22bbc2e783a918b2103c45989c304010a561ce8b1f1476)) (q (ReplayFast.packedGroup 6 0x16ec0f94059966a178c02c8371060905ee76784a7188505d64628cba825b2ce426c806e80db280c096807100da09ea0b9ce7517a9059e2388167166d05b66ca891b161629640b3c7e516121ca209fc13f1d7505867a8816082c723a426884a480bf09a41fa805e82130424134416181d230aa0afceb100c105660028b3082af2ccc53c89b713720be20aac4d501cd050e2f38218827f06f40dc413d81420d3a097c99d09c2230a093cf590a6904967a8867a823f2ccc49388f880270c94009411d8c661d0a08dc22713cd043e044834e820f17042f340f79d9e067462140ab844e02aa079ce73166a1eb467d887681d32a443e540e59daa3ba2071ced30f7d03267698ee8818f1c043c940c38e021e2a058cf830fa1029e7c1877281433e0c3b740979f0a1f42047cf850ee502267c2876e80fb198c079406f84562ce202ac01102c5014e0718b3880931a14093404782ea2cea017c5b30871004e4728b36801703940884005800a002c0178b3b008e002c01780130009011e53d883503321c5c42e842480272cec41a840110be1c82005c013005e2cec41a8005105e2bec59b800b1672032c02380a717ca136402d829f0106142c27a8b510a09002e002802f105e2cdc59c83ef000a00bc417800b178e2cca005cb3516720014017882f166e12cc59d8afb0196004c41a8f831dde002c02a806f07fa0fdc1fd83d1160235bc5f3850b15aa014c10e85b314ae012410740539d662cd43558e7319b2169c11380890f2e351c03e86ad0e021e2c6ea851707121eb429b800b1e5a3d6404b8cc500a6356a037c02f167200144178b37096622ac002802f105e3acc59a86ab1ce633642d38b3b044e02243cb80551a8e01f435687010f16375428b83890f5a14dc009818705d63e0c777800b1e5a3d640378097198a014c6ad406f96762cd44938005046620d420089af15b62b540f586c10472114c33f8a1713be1c12029cd471d662cdc2868f3d12ca33645c0811100a634ba02ac92716720014017882f166e12cc59d8afb0026061c17580cb106a002c53c861d0bce0bdc02a804f00de0ff41fd83d1076635bc41289f104ea074c107406f80260bac493802f167629e42f3818705ee013c02a8b39000a20bc59b84b30196002c03782ef035616cc5f0899b099a08840e4820d165101be4938a790bce061c06588350ff2047428581cf0bda2e442b0829b05220a8c25881a50dfa03dc198826880270014017801316762bec41a874911c221f459d883510aa21442008a7b0e2d004e002802f105e004c1048b3280272ce4002802f105e2cec57d883500262cdc1f780cb068e024c23584330886111458e817d13b9004e59a86ab1ce62ce4002802f105e2cdc25983ef11563d6455a800b0a1a3cf466c85a71d663e0c7778f2d1baa089c00980891a8e1e5c304807d07261eb40f78cd50a6e0444697806f1d75004e0178b3b19b2169c11380891baa001459a8233124e2ce44178b3709663acc57d88351f063bbc00588bd14f218743d581eb0bce356c05881ab1ace2ecc10a8013039e023c3728c95047e1dd42008b5115aa0f9c2c14013800a20bc59b84ef17fe09b40508012816339cc59a86ab19b2169c30487ad0a6e1e5c1c98517124e002c2868f3d106a3cb47ac811d198a17743128cd5022207b406140a187ee0c42044cc6f1ab6358a009c5b3035600144178b3709de2ffc2ea8b3b15f620d445e87ab042a17b45cc8d3f089a004c11f81d503ae0eba037c8591cce272c72e402f81122ce4037802f000a02c454b408980de0224470882918f9022632b8b3901422ccc27885c3000a01bc3a488e11052031c342869b0112178c409889f0552062c0c48c71028e212c4f089db0192214c42a871081132ce406388871baa01bc5ba82c10c12028472e87970726145c43b800b080a001401780b10112399c43c8ae71f0a1a247ac8b330a1a3bbc7968b3501d22ce4063806f000a00bc058869b0d0a195c27885c30966084416c87f30496099440f80fd04d2051c46e40e990b21aac5d140c9896624a40ac40c78cae2ce420280a1166613c4002806f0e922384414802f096a031c1548bdb14920624638884b13c2276c338870d109a1c82063cb39166613c40028bd7166a287447088290e8a07ec5638afb0eca1bcc43486d7084502c60ed89a0814301bc5ba89ca80df01bc5998b390076002c2df8043096e032c27882d902e21fcc18181f5153a0d441348081810e17d2037c06f05d62ce406584f10cb2020402380a10105020659c806f09e219640c3886b0b86020434280b0810301bc59c8005018e00bc04089a7020d031e03784f1087902c606584d5015a252c43189dd17d20692040cb35124e13c40658a790bce0324350406f9672032c04086810d0a01bc26c85e301ce062c2f680e9028101be0378e5d167202046ea8cd90162351c160822700fa33547338da90b4e1c0435a879309ce1e5c1c9851710ee1a247ac800b0a1a032c0178eef1e5a001459a8e73124e1aac5ea8d0110b2078426a80e70cae0d343ff82d902e2031c5328f85134e2b840da8a8318ca2884597892281d30f5466040c785b22ef400584f1019612cc04980c7162e049203ec07d18a1031e049800b120612cc319817105b213c406580051342184c04b8287177628bc10780fd02ae0b0c2dd81390b25) (ReplayFast.packedGroup 6 0x2ce44aa84b71362017202fc16b0d8500c66898b30802716fc0334007800e032c59c4007800e199c02f83f30026301c31381ad04962d0a009c05f01262fb455e8ab9103a2bec1f982d9000e199c59682af00622cb402f809315f60fcc16c800715722ce42598a7112e201dc59881db000a2cd45f6875d0b5620b43bf87810a9e33dc009895a80ef05546bb809480632ce4259881f14e2247c4b880f70d9200c40b88337023232f43814031923e03f4136803100ee0cf462e40f7855e02e406086170275025658b8b6e80bf001c603800700be29c40b88b3905b2199c3ac8095166e242425e8c590b6620045964095892e20e43cf405f800e001459a8ab90cce1a7c3ac805f166e242459c898b012a2cc459b84fb000a2cd457c8af317da25fc4c0854f16d6235c36c4095854a131c24b88390f3d017e55c8007000a2cd434f85010eb2206c12582491685001e55c8abd15f62fb43338007166e0fcc3208b2d00be23bc3138a9b04962d0a003cb2d000e2ae45f68abd0c822bec1f9866700be23bc3138a9b04962d0a02fc4f10a5e0abc0498d7505b205c40b6809504f611bc501807100be280401b8102812b29040b882d90ffe297c2e081231441001e2868f2d1baa001459a86ab1ce62abc55c8abd15f63b1c79e8af915e62fb47588b3903b221243fc8d4705822cb46ad85c313f21e5c15782271b2a307c16c817113962bc40798e5d0a2e018410981f90d0a31fc04a8eef0f861f2400384f111a6170452f40078bbe282c5048673198a001c35480d7124203dc6218ae51d9e20c4118821d069e08ac7a78915050211dc0c0847e83f33ac40028b35157207643fc8d4713f20b043cb8b2d055e36545788dd501e62bec76389cb0a2e01841098e5d17da2af427886671672356c4248aaf03ee143479686ab1ce63cf457c8af303f234ec4b48da9124203dc62183811d9e1f247778dd516622b944188231047e3d3c48a8281022627ec3548cd1198a336445d81ba83b32ce43338759165a165c5bf416d8c661cea089cec705022fac0b68722817702ec6aa4005957200141b385d30cce2ae4557833f167207dc268886d03b2032c002837106d60ae462e82bb022609b401e84f111f6170c13c818a857713c459c800506e20dac62e8afb155e2ae40fb866703b2032c268833f0ac6019401e8979190609e447d42b989e22d8a13cc48b0d0a0b640a38103010e2cb444f8268800b2abc55c8b3903ee032c2688abd089225342278b370c262834598827905b20c944cf88fd000a2cb213ccb2d113e204c57d827883b32abc55c8afb0cce076459c42af800a2cc2151c00b18063332150c0f715c90a7e598800516590a76572829583d603da04bc26719921f0c57287c91062025c11882948533032c3a7429581120d3a07bc9211d8e03da0e7c1cb039d055e0ab89d68523281409f8c31188508ee5868832819339cc5ea8eb11d8e248408880e90f860a1c57288d9047603220cfc9bd199a067a0f3c5bb03cd0a3e4de80dd033f1f0c46c828e81ef03dc0cf80c8851f2b94143cf3d0a1a02c2101cccd040505ee10088d481933b1c7588b3711b203240bd88ae84fb0d8435e427993aa271a07bceb101ba24847588b3711b2032407b85ca84ef17b46a4427599a2035a075c5b302e203ac4784203849e310c0e5820284e704d40998d7084e3067450a426f8d26196c5d742659d8e11c461e420d95ca03966648b3f01c900d601a86c6837f39cc5e6820c83470f340d18257037d09862868f4e84bb2ee441180d6824b2d7409240d781ae0aec4c6882084af0f342538bf0839f0e040e7423995ca08e2120cae511b203240b6824084730e8c11c420d9ce62cd4106821119f62482100ce73166a281410042038f862b94058413f8d26196a074c20316f20862058c83101d202c209ece73027d02c6058823102790906349865b1d9d08ee0018bf4839f2b940e78831122a3d3c093c7cd024e0902100c49519f60802087c495188608ec0e5810e849f11c41014241845608741a7423f843a08ac1ae423b88e2099a087c7c315ca043a11bcb2d1ab608da11cca270f9a025c1a780890a1a08c211bc2270d1d043e41880e9011e08c408741dd83ba1a34734834482371de408d8b2c84672cb42d3863a824f3d4c09340a79ea2029a047cf51011d08c67a88126845f3ccc79f422b9eb2312204bcf59012d02c67ac80b0843b3d643b640e39a02038a10cc7b101c5084e29b80e2842334043dc420d8f621ee2101c7b10f790806613888883c331cc59840ab815607820bac1751661063e0c78b3083f7084c59a404180822cca02ac00f00a901262f08048815702ac48040f38a2e171407941f3966205d421a869e83df2ac438b41998b9a0fa40cc40ab81562cb20f6c01f003605f44a840b5965a05f405a843a805b00b459641df965a356c0ef40ad80aa1354056823083d73b1c23888d883d3339c66c41e1844e28fa0efc2271365076e56b8a7f064d06f60de826a83b307dc4bd41d7867e178c2ad41d5945a297a0e3c1c714cd074e4978a5e839f1dec6ab41cb88e233220e4c895113106f625084910ae906ee3ae87168373050428941b594ee19aa0d2c5bf13fd01f62ed807c815f1754343865f015d06762dd853d0a8604642bc826c8333159c2dc822e831f2384629412382462e720c2c5930303)))) (q (q (ReplayFast.packedGroup 6 0x351c66c8cd1044e035c2e287a3006a1dd43b889f115f22bcc5f6872711ae05c401f87fb0cd629442c14069966e024c25988a712de2c5c136816b0cd600fe16c808a806b089c15782d91b2a3b1c79689cb16663974355886f006a00fc0d88471012612cc1f78d4312de084458b8da904da2fc43e18c4b02fa1d541438b1d02f5017e0698eef1672375459682af1b2a356c1a1802d05822bc428b85c5044e0b646a3800515f63b1c3338cc50d52035c3d1806901a62ce4596802d05b228a403f84b70086306411e80b506ce249c07b805f0cd502d625b82d9008608f460c8a29016a301c0b88a50816b03dc52f85c100be2ab44d8407f8cce2bec01680d3167220645998927016901a679689cb16663974355892710de00d40d9866715f600146ea8b2d005a0abc6ca8d5b06860b0457885171dde3cb42e282271a8e331435480d70f46272c72e886f16661aac0b8850d16720b647638f3d0b82200401e803700d2048c04d803f1d622fd44e482a30422046446c87c31b522b9462588310eaa09bc0b04069855e05c416c8801007a3cb44e58e5d006a21bc1138ec700fe21bc79682d91b2a3b1c04385f31b52312c0a98eb108e22db45ce821100d2107418f87c308c62fc40b2828680ff032448d82110f860a1c57288d900fe0a8c1f78eb0819305c416c8801007a17b401b89cb1cba3cb45cb8825010623740648be70bed06ce0d989cb1cba21bc59981710a1a3cb47778b3905b23cf42ea81ab013616cc09d85eb17ea048c02282111d6221cc3e182a311b22b944188161122a0a047678c43124239cc19f836f045906ce0d88471012612cc6a18211123e34346d487c310e6312c143898315ca310446c87550d2612520d8c2af1d8e3ac40a98da909060ad4064407f811a007c0b882d90362007c03f8a0312be18fc06441b192f6276425980c882cb1d540bd415390de0a8c10987c304820a1a07bc1ab01ed02d65968a7116720b6405a8b3909aa229c60340b5966e242460381ab070a22ac6b38753097a054c62c833716a609b2045c5c11a6a200201fc17105b2026c27785b31622081201ac2af02e2143411382d91b2a3b1c79e8b371d6611c40498d4301ba26f46d481eb0f86312c5728287106213bc2d98b1102c214bc5f889150eaa04fc132402d9672356c59682af1b2a0d0c6ea8b31000a2bec7638af915e62fb401685091e5a032c0458af10a2e171401f803510ee1c9c123887111ae21944f88eef1b52370433581b50ff2224c536885716662ee4104886f0c9e08443e1828715ca236415184951d6224841f7812d1ce500d601f816512ca336459682af1b2a37546ad8343005a022c2e28af10a2e1424796800515f63b1c66285dd01561e8c0d880351d62084c05a83670c1a01ac77781310f8639cc0d940b583622cb41578d951baa356c1a18b31005a022c2e28af10a2e05944b28cc519b2177405587a315f63b1c01a8eb104262cdc01f85091e5a001457c8af317da1f9c77787c3050e2b9446c80e513f604fc5b580b5087d06ce1508286806b2cb46ad802d02ca14247968eef006906c66ea8b2d055e36546ad8343005a022c578851702ca25946628cd90bba02ac01f886f0a123cb41518eb11dde00d201fce5f1cba249c25b802d17da032c596866709c623bc475850b146e28d449d852f04a232240aa83c704da00fc4c44035855e36546ea83431662022c2e28af10a2e25946628cd90bba02ac3d18bed01962bec0aa80051d8e199c238809309660fbc31f896f006a09b45f8817d02de2c7473981bf179a1f0c1438ae511b2080405a8755087e081c58d8da882cb2cc40168bed11c222a453d87e10cd502d61578d9510e221946d48dc10435022e08d823303d23312025c3790366012a016c4d50196229c01640358c22247c17087aa805b13540658b3115f22bcc5f68b37005a2ecc01a808b11521c8425280530ec61d943c3879114f622e446384bd0c1a2ccc0ed8a790362153c4eb8a8905fe2dac39686e281172cb42ea8afb005a168c2ce80b50cce00d43418bb3015e032c4ac808a806b2cb42ea85a30b3a02d40658667080e100c244852f03ee0f1c0658b2d0baa2fb40c7872113120b840b2826d006a060c51841f782aa09b4201840709aa032c2ea8135006a2aec0c184470ab1022e29783c709aa032c0aa8abb0282019405488dd01162b8a016cb2d005a2dfa0edcb331662209c5988b3309f6001457c8af317da22a439087630f0e1e4453d88b903621b542a78a8906561c2c5b5402d966e2cc40028af915e62fb41b38363166613ec01688e1104e10fc45488b90ec61e1c3c8854f03622a245b586730e160a944da89bf0d4900b60658b2d02aa02bc26a85d50cce167c2d280b5040a00b409a804f1a2e0ba44a28377030628c42b0840b133901de1ba8893186e365403b86a8818f031c06186b51b2a0332091cb3904a613bc04984b3114e113409180fc83b3032c54e41ad826a00f416c89f3133a12f44cf415389aa2e14626826d15fe11940a9806482cb023409980fc827716cc4ba412389a6051a08cc5f302ca2cb207bc2d91666010c2db87f7143e09f431140958c7e16ba03bc2af1ab1001e4b38da8800b2ce40028b33155e2ae40fb800706ce014a02fc5c11a6a1ac434f899d071e017c4004005800e00144938b34800f2cb43f980071666) (q (ReplayFast.packedGroup 6 0x297a036c26d176a057a033c00d16660414360405b89e22cb402d8021003a195c041405b965a2ce416c840500ce0abc3198b3902e2016c598883f001e0034599810500da01bc3fc8a790b3228dc644406f855e04140b68b3910262afc598883f001a2ccc0078927011a178c098833b000201cc1368c8902be28dc606406d96720abc0b681710c66290c63f88e91299016e26c805b00da016c59c84d9055e05b44098abf0b86178c09887f3067601241b587f100e60f0c303826d07aa06e2033c0cb1671004e17988e109b2032c02d8cb4801f003c59a8b39165a204c00b8130802308bc1308126801f0abc596400d966220fc00682af1659003616c8b39020a12dc5988633165a272c03388c5048e1f1c4f88163165601242788b350a121fe433585bf00de004c0a68085177a01fc0828b3100ce2cb44e582470eba2cac59a85bf0c66142446287c702c613c4037812d0e4e0bcc006800f00222a4a03fc07f16722cc40828067165a272c123875d16562cd428484f10e4e0bcc46287c70c6605a451c853e80ff020418b835f00fe2b3c5c586f71a7224342b48b7c81030204134408596722cc40338b2d139618cc46287c702c633c2040c08501010536340862e80cf2ce403384b700b9019e59c8105165a272c16c83671a62032c1af836509e20aac62e8633096e2da4033801d123e06640978087029e05344d8816904fe14fc0bb859319e1019e27882ab0c6612dc033416589e20aac31984b701961f3c5ab806780ce22841bf816901f2021c4d84163967212dc30c824b0492184c24f41619662001441f899482bf00f45c9412f896e04ba009c021003a004a0acc26d0c220bcc1ac413182da1fcc134412d826604d420f412395ba28a44ca412191da2d8c0fe81ff149d04661578a9b02da268a089ca7905f10416319875916721014678883909aa127207bc2810d66044a075c2d901d503ce208824281df12e459d40e388060cba06ac135148d02664908098819306b413640c18312096a05ec3470b5d012e068804a81770b640d58b33153216dc25b804316ae1f3c3ff8bdd04d902d65e980b481732ccc59a86ab1ce639747638bd50422038c238815e80d701ac59a40b7966612dc13489b100721ac205acd0d0dd902a60b18b388133365462181a30521022e5058bee80ff0d7c27e80ee80df02ec0b7853e80a3014459d406395e203ca028c005108900d6598801f965a007c01a80d31a1d007e31f803501a62ce441f8005003e28a41e885a9025a0d9c6038b32803f01440ac8093167212cc01a80d309b23bbc41f800502de018c72e806f0b52225c00f850b0bc624ea00fc2f105b209ec63f82cb0c9a375475981591b2a33642d380cd1a8e045c5788517161205bc23c8da911262ee406e886f01861e7443b801b003e15fc796896500b6354479e85e307c615f43938cc51ab608dc1be81dd027e093c0e7406f87de2ce2031cb3909b220fc002806f06420f4428582c6806b2ce4028806305b20564049805b02de18fc05c827b016600d454680d4806b056405c80350132178c52240639672032c035405185b218fc41f88e1055e024c028800501720a6c0b7827b059621f43c68358806b02dc01a4051867e0abc0be85e316c6156c2858093107e001469182d9018100160028b38804f2e4c0b88027104a245a014cb35163a060c0be85e309a20cfc04588e910c1001600280291aba2cb2014c66715f6001459a833f00fe00a459a88e906e205e42b688250ab900a659a833f00fe23a459685e300b604c40c1855b00a20aa4014821680a32cd4268812100c601440fd408b966a0cfc02c845c80ff101c626406b820a2ce2034c0cd15e2227464d89e680cb13cc1ef405f9e5a2f54763805e80af0fbc02b403f966e0c643fe400789de07b42978006806b02f413d402d827212fc0814007809609b2002ceef1672375459682af1b2a356c1a1802d05822bc428b85c5044e0b640028afb1d8e3cf43338035007e3cb428689cb02e22ccc72e86ab10ee01a403f81ab0bd613bc5fa852f17e201ac06b886f04221f0c0038afb17da199c1f78064800f3ac406e88d915ca20c40b0891505023b3c09f8c430eaa248462580071ce501fe59682af1b2a37546ad8343005a0b042e28af10a2e00fc4e58e5d10ee2ccc3558f2d1dde2ce4113800515f63b1c333808b08e201fc7398bd504221f0c1438ae511b21254490806b01ad022e59682af1b2a37546ad8343005a0b042e28af10a2e00fc4e58e5d10ee3cb47778227000a2bec59b806b01ae06c203fc2af05b2024c5b6833f09a2204c58e892903a22ea2035c02d1a8e356c66886a919b2063c6624069855e36547638b0903da05f42b682b503ae36a4739889317aa2ee402fc921092a08643e1829d050d00fe3338bed15f600b459c803510322cb401f805f00cb2cb40d585d51662032c1ac82f311c219f414c81550c222dc40548d6715fe019201fcb3916622bec40c8bed0cce170469a8a71007e2ab4599816b096e0d6417988e1053202a44d8806a80bf28a4335403596623bbc59c8dd5165a0abc6ca8d5b068600b41608af10a2e171411382d91a8e001457d866701a6017c3ae89f119b2055426a8cd101ae1e8c01a881900d2199c57d80051baa2cb401682af1b2a356c1a182c115e2145c59c8eef1662034c02f875d02aa) (ReplayFast.packedGroup 6 0xabc28584b3166218fc0b882d90126034c04280691022247c0d8820f05e62c3c0e0817d0b82050a02fc3e511261bc45dc86df1a1a05e402f41bb96722cc40a78181000a1934285863f16f606345e041b5936e2704369418f93722714369418d800a1934033807f1912303a04ac50b055e024c16c863f03022ce44e58b3302e206ac2d98b150276025452a8a5b0a7a280c0658325011631620c0cb3916620abc16c8171166e000c049893f0c7e12cc04781ab0b662c54277813b012a09ec420853d14060244002832508660f4442380cb00fe295452d87d518b21e040c6417f811633ca0bbc5c10e86057c2f640eb835603aa0a2cce5167104967968124824f0abc596400380062ce206dc33b0abd00fe3938c7d123d000e00182af1659000e00181270d0a2cdc31885c307f212cc6ba816d01260b640b8803f086609ec427826902fe00dc081814501b62cb45908b4517ce079a093c003024e2cda034cb2d0ffe142c59682af09662cc40a7863f02e20b640498727102227640d8827302fa2c3c2e081c10bce2912001cb3701260b645968003055e350a001cda9166e2ce4598814f00d2000c59888e106b1000e065800280d32cdc0de818116720b640b88b2d1baa2f1c72e818f09ce356c6d48b311dde1ff418f84b3029e034c00180d3166e18fc04982af04f636546d488e10eba331448f877902362fc41678069112605dc0da4003965a060459b81bd16721ff418f809308660b640b8863f055e09ec0488d950142356c77784b3178e39747968dd503763acc66c8b170b4e08cc5f8826d0afe01a444980350a2e2ee459a8e7300c621bc35589211e7a000a0c0cb37037606f45878181037501ae1b3892700d506f659c83ef166d06ee59b81bb07de2ce20ddcbc7166506e66ea8bb8836f08341434159803600740ac41b5966e11c47598e5d1e5a3b1c1aa8877051e37545dc41b18c7e247c07e8a03001903e604380cf01f104660678d0a8063098c12f8030814f008c18d408f8d120462044c089011e029a087c1b1166d03d607a8b328007080c001810e82630abc09841b383762cc2055c0ab165900d601a8b3a835b194c0018b4c81eb03d4505851904d5068e4938a7914c106660028198811302241a74199818e135a0c7cd5b165a0abc0db40a19ab62cb41578d95068502260508003011100ae0158b3a8247048c59d401f803e2cea002c0051675025e00180968303301c59d415782ae2cea0bdc0030471023e001808e82f306f459d417795ea2cea0b7c7ab1675056e001815a82d714ec59d416380061442023c003008d05860018554829f30ec59d414d8a122cea096c003187d049e0018520823b0eec59d410d800630ba082c83f1675027604e8b3a81e7000c67e40f196962cea076c003152d03260018bd6818f29ec59d40c193ae2cea059c8a9167502164f88b3a8107000c15940818006187a03fca35167501be5148b3a80cf28dc59d402b95b229dc46386ee801f0c4c2f7400d8c7e278a001cb2d1672032c001824500ce18cc32c8a37146a2b0c285800d1666003c49382af030e0bac0248b23056201bc53c82510bce04342b083c704da00ac473899d0452102a037c003030e091432c82eb0562019c5148633055e2c8c59c80f30a160034599800f124e0b64036856b0bda246448889e902bd000e3198003004200640338a29146e28d45618b3900de0b640b8808d140625dc13d8071058a2cb42e180cb19122aec26d84cd03022d12037c2af1659000e00182af1659000e0828067146e28d45148ab315862b04285800f001a2ccc59c80030c1601bc271825101962cb4475807f0c26186460d8b390bda15ac2b683c70ad201242e182d916421ea44f982e904b20c0203fc5130ac205f42a2832501da0322037c0030c26092c305861900ce28a451b8a351586142c59682d91672170c02d806d0ace15a42f680cb1912013c0248c1b16c20932036c5130a8a037c0768be71231016e16c856d058e087c28980df02622f9c47f400380ce142c0068b33000605bc2b6827f0e8602cc0068b33001e249c59680670a16179c21d400380062cb4008c6570699000e16c806d04da08d4082814b1b2a019c5148f2d146e28d455c8ab315862b042858f3d00b639cc0068b33001e397459c8b311baa3bbc49f82831d620044001892714f209440658b2d0bce06b448288d30392071449c40119a8e27e406680cb1912336408b86cd0a2e018400889f102b22cb2008cdd51b2a27e40668cc506ea1b3428b8bd50d5636a406384e70f5a032c6448cd9070e06b406b89051242337c0748c4306fa1f0c0728d5b16262b9417e8a27002101b649f8b3680cf13c40068b33001e2cb4493806700de00345998105001e2cb40338245124e23bc036406f8d4204744b8406d855e0ad415b856b00d9019e59c840516622cb431980670ad620fc002807f01e203b40378a8480ff195c289406f82461512033c00d166604140078633124e01bc0068b3316722cc4082800f165a0abc49388ef02e218cc41f800505b215b4036808d00f209ec30c860b0122019c091843280cf04140078067151e23ac2b6800d16662ce45988b2d055e249c47781710c6620fc00287f305b2032c33585c114ea057c5c98c6904da00dc192808d140604c41e7803f01be0584045855915a603045e1406f8e86))) (q (q (ReplayFast.packedGroup 6 0x17c285817100022ce400181c503861504192803d034629e4475804105b212dc18b806c808300745f3828b0cea35b450682f8807b00040e181c51666315c02b401d8626037c039826c8037017c0b882d900023cb459c803d0036017c03280008037010405082af1b2a356c662811b15e2142c03781c51baa171428b8019124e331400d801d029600f416c82af1dde2ce40018cd90bba011c09a8cc1015620440978989130a1e8c72e8a0d054a043c1928acd01e22c02037c1a311d6249c53c803d04462ce40018953026a330410a8989130a05bc5068aa080832ccc02085bf096e0e0c036c0f917cd019646280851555017e0018105000a193202bcb33008601040b882d917ce358454f85ed04da27fc27a80b680532c4c014404781962ce2010c8e10e3500660018429000a02cc063864c802f2ce4036840500f6005c03782450106238404682d902e2015c162809100e218cc3ef8a03003200844bb824900f2195c278804700ca13242ec8467165a0cf4427805e81072ce40658155165901ee1578b2c80f301b4420882900df023465c406d88522ce403680cb02aa2cb2036c003000a193406380b2802f005c599804305b22ce425b81d880af09ec5cd8284802f2ce4538800300ae020c00b8a2d145601b44208c8880db0a7c16c808d11f9015e0378aed03a6210c04e8927125a2cd4077833f09a2015c2008b84802f101432b808300062424538813309aa032c03680cb0266028c2028657000624245388cdb00f62cac596889f102601e416c80170116071a036cb35053e249c16c808d011601d462c8103096e13a42a4806d03661c6442084610d71020e051813309aa032c55d8b2c80a3000c0378aed00a101e61e7811904d101de06e8266809b05c416c8b3d009901b6001875d0a921b6c0f7400b9242310c005809680d304cc138405b9672316c5de894e809f084c5bc8266806b2cd419f84d103160f042f6400f8b26003a014cf3d02f5009e04984c10205003e5c3808280032ce401a84f10c6606044e58b330052009c0bb805b00020a4c0be856d058e1e9c1928069166a178c40980db026100060c08b39055e00d40148b3100b6272c5998a0b09e218cc013817702da0b640b8800f167200d402782af13962ce401a822103022ccc02d8a0b09e218cc013817702da2cc416c8171124e01e440081e517ce00bc000851915623244065872705e6195c51c88dc809f2cd440980170261003e036892700f2200403b85bb1666249c505863302e2000401780f50a3220ec0f080cb0e4e0bcc00780491666249c2e184f1009e330409a8129130a133438483250d7d003e007826c80ef2f9c008891880db2cd44098017026101a65998a0b124e33a41b484e903421cbc3a087770795016e157803509e2272c0c080290d663cf459c80ed1b52170c0478e5d1b2a351c4fc80cd01863754273850d1e5a089c662837500ee2bc428b88771dde016c04a8eb100d2064c0c8819505a22ee406e8097027e1d540ef4069806a009c02d80af00b601a40138b39006a170c157816d09e218cc16c8171003a057c01e85bb0196026c5c3808300da15a403240af802209b204dc4ad1a5203ea04ac2d902e2024c25980cb0361016e157803502da13c4319865700b501e601e827718b101a601a84051671009e15782d902e200d4319808d04f601c40488029167203b43f984f103022cc432b8405008e009c4278493067a119a013c405055e0b640b88633011a09ec04882c5003200841678079108225dc501816d13962ccc045815511c2212c0c482a910d62cd42c98927095a13242768103094a26140228957004d019634285c30309017e425818910d6164c256872701f900a615780350c662ce416c81710cae10140238029011a280c13d809100e2118422f8493090a0cf40818037026100a615789cb16662ce401a865702da10140148927025a2104278863300b600440d680470b862cc416c8177123209b40368be702be00f40a380cb0bce0cf4032812109162384393899c806b2cc42148b390302272c59982d902e20014326850b00fe019c02f8c89019600d40d585b3013604ec1298a5514b60b4c0f18045044a21cc575815509aa02bc4c280eb15a2191c4e78b18806b272c59c8181000a193403f80671912032c5998155006a0d9c4938d5c806b089c6ea82af1b2a351c59c8181000a193403f80671912336408b809501ae272c72e89f9019a030c2738af10a2e21dc065805f0bda3bbc2858035166605c4796810f068e05dc0ce85430bce16f4034409599b233446ad4069844e0abc6ca80d7021e24ec10284d50c96197c22c8c6280bf2cc459c8181000a1934777806700fe00d475882af139639746ca8d4713f203340618dd509ce2ccc16c8f2d044e057c5fd8b150b8206a40d38c8919b2045c578851710ee01a40438269002e249c0178d5b19a2035c06e810f0d6603d402f4069800a193403f806705b23224065801913e602140ac405f84ce0e443e1813f036d00d659c82d9012612cc01a80cb162d00d60c08b391662053c157809305b2350c00281b502e2272c5998e5d0c7e193404a818d031e3bbc033807f0a1636a42598d951a8e27e406680c31baa139c0dd85c10bda00342a28293004600d45848417166a39cc44e80cb0d56249c3d68517016a0b0402f8b2d0ffe) (ReplayFast.packedGroup 6 0xc029804d005e010401a802b166a008c02c801305162ccc53c863f012601442858017167212cc06583ef00d602a43788169002a04d44f1402b966629e40018b310062002401540318022068c4938a89151e1c24018897f168d00b666c82331ab500660168b3100b60062016cb3716620044002802d005f0124011402d96620044016819b191100b659b802f1662010c016405b967212cc1f788aa8097012c59c405982262cca025c04b0651015e004800c8033002400c405180120142029c00903690136004818e809300240334047801201fa022c0090245010e0048198803f002400f400580120012020c00902ad00fe004819e807b00240a9403b801202c201bc009029900d60048738805f0024060402d801202ca014c0090109009e00486d2804700243264013801235b2008c4290013002459c400f81ca072c59b400b9b2a224c12e809880130024068815b00150026004800b06b6016a005c00b021a2cc400480170c662cb42f1840500b203cc01a836b18b9002e005800f00022cb2007c10d16622ccc53c892709e200240018405019204b43538841165a23ac4b18011127621cc00987e30db1002e59680091026227c2f182af02da062c4748529138d0026013810d166a0a7c004802d080a00bc5998b2d044e356c79e8003121229c449386ab1baa002c0768d951a8e27e406686cd0a2e018c05c800f1d62018472e8ec71b5239cc777812d108225a44908295188605ec767802901ee00f43548023198900be01389cb165900b601b802d166612dc657402d805e04340018009166a1c64598892714e200b40ea8b24805f009c6a3829f1b2a002c6ea8cd9005e043400186b31baa002c076829f1b2a009c6a389f9019a1b3428b8063001236a459a800f1d6239cc0888267165a089c01d8b331cba1aac5388921188603940148d5b007b33646ca8cd118961d541c887e511ea33a201bc03719b204340018009166a1c643598dd5001603b414f8d95004e351c4fc80cd0d9a145c031800f1d622cc4596822700762ccc030892714e231b413381d51ab600bc07a8391027a0394014403b965a1fcc06584b709ee0efa01bcbbd021a000c0048b350e320b64598803701a61d743b28763164a1854146866b14e22ccc25b8c191a0e26c408a84a4806f2cc4470810d0006002459a8719005a24d45588358805b2cc459a8009021a03b43a48a1d11c2000c38c86b31baa002c14f8d95004e351c4fc80cd0d9a145c03182d91b52224c0078eb11ce60d6465d883b107a2ac415386f3008a1dfc06587991a6633140f8899d1a0e153425e8b331cba018441081510d5601dc490897d188624dc07287550051009e59a810d004e00240168b310d3e28ac5bb8b25197631dc0cb8bf90fc60a9a013c02709e20322013cd5b165a375400580ed053e365466c85a7019a1b3428b8063021a00245398da911262cd40078eb11ce6000c5de86850d0207cc34f8cc50a161774103825d02222f3401380370cae032c004810d000636fc5848907025a096412a8074806f1d5409e8a0501ca03a4014805306ca056a013c0371669002e005810d00120b040f98b348017331408d8d5a801300ec42080cb1662043459a8017006e2cb46ad8011007e09b40208727198a046c086829f166200ec42080ed01962cd45968017002200dc01f826d008236a46ca8dd5112600245dc8dbf04b22bf2004c4050076210436c872705c200240b2805280132cc401e829f021a00ec42086d91172009c6ea8b3501da028436685171b2a018c01b87e70a1a3cf4796800f1d6239cc777800316663974355873f0012002a020c2f311c2184201fc4f11276041c0fa403d80022cb201dc4f10c66195c0404037819634da014cb35001e3ac40868eef00061644014402f965a356c1138274805b2cc434f8b7718da28ac49a8c76804f2cc446386d8801f003c0868b3109e2009c00b865702c2317459685ed11b9009e086800f166213c40498637002e0fe425980cb165a012432b805d09aa0584251884118ba2374070843708d205043d488e105aa00fa00ac0450dca03fa007cb31021a005c00a829f09e20344049863707f212cc16c803712062c5c2e18171005a040c0ce8977026e003a011c0030a9206ca00ac01516660434001890914e2034449384b3006e173c2a486970ee232ea00ac023002a2cb2011cb3106be0d940b1810d09360a7c62e80930c6e005c25983d3012618dc25980a6802b0abc6ba803b07f212dc16c80430046005406783ad13ee042c013402384d2201440a401d8b622d9c046817100862c540d58d6104da0c7438e839680370234026400d80be0034042800102e9003600b801b0bda017c285817100020abc6ca8f2d1dde2ce40018cc50ef20334061801d0b7e16f40178e5d023e23ac6ad800502362bc43ce843b031205f40c3826d001a36a45858eb101963104449835510ee0cdc10287d90cbe008c2148171023a0d1c228845900d22aea011cec703720a3a00ec03d002e006c2f6805f00ce142c0b88001167215042a183250c8618e431e801d00ce142c16c8b39002e000c1458087019e35b42f88a8b1666068c53c86dd11d605fc17c8873026e28344c2813916de073414b8b450046197c102401d80ae068c475801d000a10ec001818304d210a414480c10da500f600b801b0bda)) (q (ReplayFast.packedGroup 5 0x2cca000c0010006002c004816a800b272c0008003006e002a000c4ef000200144a58b2c800b2cb40008925000219940008b390652012c2eb815d109e2ce40018001053e015400381870baa13bc046812b0876149413f86051af5000e59c80011662003c2f98b2d00062ccc25b89cb0cca19b4002825302ba01f42d881ed019613bc543804b065202b40a3800d0072023401080fe800b002c59880571659000e0058b31165a015c0058b39166200044938b2d001e17cc129815d00fa000c53c892503da032c2f38665030e027c05684ef017e012c194826d087621ac2eb808d014a00842b48147018a11d423e82e505aa00940804003967200042f98b2d02ba0ddc03e8253035e05c40d58b150b6613e40028b590bae000c1128639000208843ff8b21014a11f40a480c4801f2cc4005800f00ae2cb2007cb2d16720004129815d09de061c2ea85f300fa027c33280cb124a27d455181090096110422b8147000e175c062400d800217542778ad11a3e09b2005cb350002259a002c0e31671000e00082af003603aa000c00116622ce40658011000a01440228145166d000600180011659000e0058003166e00646ea8da9024e00b46ca889304ba001459880110046356c598820b118a00a465d400b9662000c005800d166a2cdc0198b2c801b049c596800b02e216cc16c8b111662000c59b8033003233642d38d95019a3ac459c80cb1dde00446ea80051e7a14342778045005e00b40118f2d0d9a018c023851704a2044405d804f0d561f0c006801d1515003602280331ce62ce40658eef1cba047c4908c43001e2b9400684d501ce22bc05e82ac801b1f245138089008a0492005cb3100a2002c02b8b2c8017375400c8cd90b4e2cc401687970d9a145c0018eb1001a397400a80dd1dde3cf40288f2d0a1a2cdc6d481271b2a224c0088005005e008c02382510b8a21dc00986b300ee1f0c01d8ae5001e142c00b8b351cea002c19f89210416310c6ac80d90bc601ca00acb310032000c0938da91b2a00b44498dd50022001459b802f0046011c1288cc510422cb41038d5a80273cb45988eef1baa3b1c00a8bb9165a095c0b38012802b3b1c7778dd5007a082c6ad401380ae05cc01f400d966200440028003166e008c28580511672032c25b80130ece190c013823b166a2cb4004800c80272cc40288017167212dc0658011000a000c59b802f0046011c12880d50bda142c0d2826c80072cc459c80cb0022001425980031672032c0a240038006014401780230a16011c128863f00260c8406a87670d91004e59880050022000c0268053005e010401a802b166a007c5988011000a) (ReplayFast.packedGroup 0 0x8b2d000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000840040000000080440000000000000000a00080000004202000a0000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000840040000000080440000000000000000a00080000004202000a0000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000840040000000080440000000000000000a00080000004202000a0000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 31, 45, 53, 58, 87, 101, 103, 170, 174, 183, 218, 230, 235, 250] 0x4000840040000000080440000000000000000a00080000004202000a0000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j11.mp hpred)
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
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
