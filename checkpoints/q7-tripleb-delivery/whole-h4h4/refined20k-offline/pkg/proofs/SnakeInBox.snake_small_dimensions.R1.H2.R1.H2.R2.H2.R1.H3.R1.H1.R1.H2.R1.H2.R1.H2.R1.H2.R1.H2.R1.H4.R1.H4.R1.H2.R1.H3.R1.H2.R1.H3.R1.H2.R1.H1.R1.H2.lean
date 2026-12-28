import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1576a7290)) (leaf 0x14227c4b81f)) (.fork (leaf 0xba14426845) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d61ec3686b) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xf21642a819) (leaf 0x11d80a))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1021fc3b86f) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x17a6ed2a4)) (leaf 0x1622a453889)) (.fork (leaf 0xe616c2b853) (leaf 0xd219c32863))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xd619c31823) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1aa2744a893) (leaf 0x13ee76282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1656c3584)) (leaf 0x14227c48821)) (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1bc3384f) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x17a2ec5583b)) (.fork (leaf 0xfa1742681d) (leaf 0xcd593242))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x15a2744688b) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0xbe15c29817) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1e639c718c3)) (.fork (leaf 0xee1cc2b837) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b232462889)) (.fork (leaf 0x390360680ca18822024) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x10ea1b)) (.fork (leaf 0x17627c4d893) (leaf 0x149e8c288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 47 6 (by decide))⟩,(up h 79 [80, 75, 15] (by decide))⟩,⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(inc h 57 6 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 51 6 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x15e6b5568)) (leaf 0x1be2fc4f81f)) (.fork (leaf 0xde14427847) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xe21b43284d) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1722dc5a839)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x11f88e))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1de3b4758ab)) (.fork (leaf 0x13224444809) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1568fc)) (leaf 0x1622b45588d)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x2023846f8dd)) (.fork (leaf 0xf21d432835) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ca354648c5)) (.fork (leaf 0xca18c22825) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1141f5)) (.fork (leaf 0x1422644b889) (leaf 0x144e82502)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x16f6d729e)) (leaf 0x15a2a4528a3)) (.fork (leaf 0xe214426849) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1be36c6589b)) (.fork (leaf 0xf61dc39863) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1be17c2781f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023c4778b1)) (.fork (leaf 0x10d18f) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1762d459893)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1da39452865)) (.fork (leaf 0xfa1ec3583b) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1be33c6388f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x87)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14f69752c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 49 6 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 54 5 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x15aeae292)) (leaf 0x17e27c4b88f)) (.fork (leaf 0x3303605c0a01342500c) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e636c69893)) (.fork (leaf 0x1d61ac2582b) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1b617c2d853) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1d239c728c9)) (.fork (leaf 0x2022043c871) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1816fb2a8)) (leaf 0x1d62b4558a3)) (.fork (leaf 0xba1642a815) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1be36c6b89f)) (.fork (leaf 0xf21d439835) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1c631461883)) (.fork (leaf 0xd219431825) (leaf 0x12689c))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1ae2644b893) (leaf 0x141e7c4f6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1696cb594)) (leaf 0x14227448821)) (.fork (leaf 0xe21442784d) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1c23646a899)) (.fork (leaf 0x1021c434851) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1822f45d8ad)) (.fork (leaf 0xfe17c2d84f) (leaf 0xd159b244))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x10f1ed)) (.fork (leaf 0x19e2444788b) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3603c0600b115c2a048030)) (.fork (leaf 0x1ae1dc2b847) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1da3a472865)) (.fork (leaf 0x1021e43a859) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1d636c658c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0x129822))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023f470881)) (.fork (leaf 0x1422744d895) (leaf 0x14ce9228a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 48 6 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(inc h 59 6 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(prev h 52 7 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x161ebc576)) (leaf 0x14227c4e899)) (.fork (leaf 0x19e13c25847) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xe21bc3582f) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1f22e45b839)) (.fork (leaf 0xfa1742d81d) (leaf 0x120890))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1d638c5586b)) (.fork (leaf 0x15623445883) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x2b3)) (leaf 0x1da2c45688d)) (.fork (leaf 0xbe1642b817) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1d6394718c3)) (.fork (leaf 0xf21dc39857) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ca1b432845) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x151872)) (leaf 0x1ca2d4568a5)) (.fork (leaf 0xae15429813) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1e61ec39863) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xce19431823) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16228448889) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1e62dc598a3)) (.fork (leaf 0xc21642b819) (leaf 0xb956b236))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1de3a4738a7)) (.fork (leaf 0xf61cc3585b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d21c434865) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x610a212422843084)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(prev h 50 6 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(start h 1 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1596ab292)) (leaf 0x1be2fc5089f)) (.fork (leaf 0xba1442680d) (leaf 0x19222424809))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1b635c69893)) (.fork (leaf 0x1d61ac3184b) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x16e29c4b837)) (.fork (leaf 0x1b61742d84b) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x2022043f879) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x17def42a6)) (leaf 0x1722c454889)) (.fork (leaf 0x1a61cc2b853) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1c237c6d89f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x2023045e8a1)) (.fork (leaf 0xe61ac31823) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x140e7a284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1686c929a)) (leaf 0x1c22844e899)) (.fork (leaf 0x3383705e0a013c25046) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f23646b8c9)) (.fork (leaf 0x108a0f) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1762cc5583b)) (.fork (leaf 0xc217c2781f) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1622b454831)) (.fork (leaf 0x1ae15c29817) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1d633c658c3)) (.fork (leaf 0x1ce1a433863) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023fc778bf)) (.fork (leaf 0x17627c4d81b) (leaf 0x14be9028a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 48 3 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 58 6 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(inc h 52 5 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x160eba296)) (leaf 0x3785f0a013e2684b01e)) (.fork (leaf 0xde1442780f) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1ba35462855)) (.fork (leaf 0xda1942682d) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xfa1742d855) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1de3ac658ab)) (.fork (leaf 0x19226444809) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1578fe)) (leaf 0x17a2b45582d)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e639c728e3)) (.fork (leaf 0xfa1d42a835) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1131c5)) (.fork (leaf 0x1ca1b434865) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x145e84506)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1508f0)) (leaf 0x1ca2b4528a3)) (.fork (leaf 0x1a214426811) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1e61dc39863) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ee3cc69873)) (.fork (leaf 0x14224447889) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e62d459893)) (.fork (leaf 0xf21642b855) (leaf 0x11b806))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfe1ec3983b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1be33c4784f)) (.fork (leaf 0xd219c32829) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x5702e)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 50 4 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x15d6b3564)) (leaf 0x1be27c4b81f)) (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ea35469895)) (.fork (leaf 0xda1ac3282d) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1b61ec2d853) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f23a473869)) (.fork (leaf 0x18622c41803) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x184f022aa)) (leaf 0x1d62ec558a3)) (.fork (leaf 0x1aa1742a815) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1be35c6789f)) (.fork (leaf 0xea1cc32855) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1aa324628c3)) (.fork (leaf 0xda19431825) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x142e7e4fa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x16c6d129c)) (leaf 0x15629451883)) (.fork (leaf 0xc214427811) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ba36c6985b)) (.fork (leaf 0xf61d439863) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1be17c2b84f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1de3ac738cf)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x16e2d4598a3)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x19e32c6388f)) (.fork (leaf 0x1ce1dc37867) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x20238460881)) (.fork (leaf 0x1ba2844e895) (leaf 0x14685c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 49 4 (by decide))⟩,(up h 79 [75, 111, 15] (by decide))⟩,⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 60 6 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 53 6 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 89 [90, 91, 81] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340680b) (leaf 0x14c8e8)) (leaf 0x14227c4e821)) (.fork (leaf 0xde13c2580f) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1be35c4b857)) (.fork (leaf 0xde1ac3382f) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1722d44c839)) (.fork (leaf 0xfa1742a84d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x15626c45883) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x2bb)) (leaf 0x1da2b44682d)) (.fork (leaf 0x1ae1642b847) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1e63ac738e3)) (.fork (leaf 0xfe1dc39857) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1ca19422825) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1762744d88b) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1776e72a2)) (leaf 0x1ce2dc538a3)) (.fork (leaf 0xb615429813) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1e61cc31853) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1c61ac32863) (leaf 0x12581a))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x17a2d459835)) (.fork (leaf 0x1b21642b819) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1de39c638a7)) (.fork (leaf 0x1021f43d875) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1b6354698c3)) (.fork (leaf 0x1d21a432849) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xda13425845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14227c4d897) (leaf 0x1488e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 38, 70] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(start h 5 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(inc h 56 7 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 90 [89, 94, 26] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x149862)) (leaf 0x1be2844f88f)) (.fork (leaf 0xa21342280d) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b635c698c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x16e2cc53837)) (.fork (leaf 0x1b617c2e85b) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x153876)) (leaf 0x1d22a453889)) (.fork (leaf 0xe615c29843) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x2023045f8b1)) (.fork (leaf 0xe619c31823) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16a2744c895) (leaf 0x13f6774ec)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x165ec4586)) (leaf 0x1c22844f821)) (.fork (leaf 0x3383705009e1282300e) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1bc2782f) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x17e2ec5983b)) (.fork (leaf 0xc217c2b84f) (leaf 0xce595242))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x15a2744680d) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0xae14c23817) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e639c71863)) (.fork (leaf 0xee19c2b837) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14585a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 48 0 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(prev h 51 7 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x15eeb656a)) (leaf 0x3785f0a013e2584701e)) (.fork (leaf 0xde17c2884f) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ea3646a855)) (.fork (leaf 0xe21b42682d) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1822e45b899)) (.fork (leaf 0xc21742d84d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1da3ac658ab)) (.fork (leaf 0x19224444809) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x188f0a2ac)) (leaf 0x1622b45582d)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfa1d432855) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x10e1c5)) (.fork (leaf 0x1ca19431825) (leaf 0x12781e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1422644a889) (leaf 0x145683504)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1706d929e)) (leaf 0x1ca2a4528a3)) (.fork (leaf 0xc214426811) (leaf 0xba15426845))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1b634c6589b)) (.fork (leaf 0x1e61ec3b873) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1822f45689d)) (.fork (leaf 0x1021842c851) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x11318f) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1762d459833)) (.fork (leaf 0xc21642b855) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ea39462865)) (.fork (leaf 0xfe1ec3986b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1de37c6788f)) (.fork (leaf 0xf21a433865) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd613425843) (leaf 0x4f01e)) (.fork (leaf 0x1ba2744a81d) (leaf 0x15069928c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(prev h 49 7 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 61 7 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 54 7 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x14a8e4)) (leaf 0x1be2fc4f897)) (.fork (leaf 0x3302e05009a1282200c) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1b235469855)) (.fork (leaf 0xe21b43584d) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1d239c72869)) (.fork (leaf 0x12622c41803) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x15587a)) (leaf 0x1d62ec568ab)) (.fork (leaf 0xb215422815) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1be36c6789f)) (.fork (leaf 0xfa1d439855) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c634c61883)) (.fork (leaf 0xea1b432863) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14267d4f8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x14e8ec)) (leaf 0x1c22844e821)) (.fork (leaf 0x1a21442784d) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1b23544c859)) (.fork (leaf 0xee1d439863) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xfe17c2b84f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x1e23bc758cf)) (.fork (leaf 0x19e27c4788b) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1101b1)) (.fork (leaf 0x1ae1dc2b817) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ea3a472865)) (.fork (leaf 0x1021e434839) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1d636c6584b)) (.fork (leaf 0x1ce19c31847) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023c470881)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x14d69328a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 79 [75, 95, 111] (by decide))⟩,⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(bitC h 23 1 1 (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1626bd578)) (leaf 0x1822844f89d)) (.fork (leaf 0xbe13c2580f) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1be35c63857)) (.fork (leaf 0xe21bc2782f) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1722d454839)) (.fork (leaf 0xc21742a81d) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x15623c45883) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x2b7)) (leaf 0x15a2944682d)) (.fork (leaf 0xee1642b847) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1e6394718c3)) (.fork (leaf 0xf21dc33857) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1ca1d432845) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1762744d893) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x176ee62a2)) (leaf 0x1ce2a4538a3)) (.fork (leaf 0xb615429843) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1e61ec39853) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1822fc5b89f)) (.fork (leaf 0xd619431843) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16625c49883) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1b21642b849) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xf61cc2d83b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21a432829) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x640a813024043084)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1546a128e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 50 7 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨(up h 39 [37, 47, 7] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(start h 3 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 56 6 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x159eac556)) (leaf 0x1be2844f81f)) (.fork (leaf 0x3303605c0a01342200c) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e635c69893)) (.fork (leaf 0x1d61ec3584b) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1b61742d81b) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x2022043f841) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x154878)) (leaf 0x3a05c0b015229852028)) (.fork (leaf 0xe616c29813) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xf21d439865) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xea1a432863) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x13e2644b893) (leaf 0x14167b4f4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x168eca592)) (leaf 0x1822844e891)) (.fork (leaf 0xa213c26849) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f23646b899)) (.fork (leaf 0x1021c437851) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xfe17c2d857) (leaf 0x122894))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1da3ac5686d)) (.fork (leaf 0x10f18d) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1622b448831)) (.fork (leaf 0x1ae1dc2f857) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1021e43b875) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b633c6588b)) (.fork (leaf 0x1ce1dc34867) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14c69128a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 48 4 (by decide))⟩,(up h 79 [80, 111, 15] (by decide))⟩,⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(pinD h 59 0 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(prev h 52 6 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1616bb574)) (leaf 0x2f85009f1342584701e)) (.fork (leaf 0xde13c25847) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1ea3746a855)) (.fork (leaf 0xfa1b42682d) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1f22e45b899)) (.fork (leaf 0xfa1742d84d) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1de3ac5586b)) (.fork (leaf 0x11e23445883) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x18c7112ae)) (leaf 0x1622b45288d)) (.fork (leaf 0xbe1642b847) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ea1d432855) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ca1a432825) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13e2744d88b) (leaf 0x146685508)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1736df2a0)) (leaf 0x1ca2b4548a5)) (.fork (leaf 0xae15429843) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf61cc31853) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1fa2f45689d)) (.fork (leaf 0xe619c32863) (leaf 0x124898))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1e638c69873)) (.fork (leaf 0x14224446889) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1762dc59893)) (.fork (leaf 0x1b21642b855) (leaf 0xb8569236))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xfe1ec3583b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1a233c64851)) (.fork (leaf 0xe21a432849) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x79072)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15269d28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(prev h 50 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(inc h 62 7 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 55 6 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x15deb4566)) (leaf 0x17e27c4781f)) (.fork (leaf 0xa213c2580f) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0xde0c417827) (leaf 0x1aa34c4a855)) (.fork (leaf 0xfa1b43582d) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1722dc5a899)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1d239c54869)) (.fork (leaf 0x18624c41803) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x185703604)) (leaf 0x1622b4558a5)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xea1cc2a835) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ca354628c3)) (.fork (leaf 0xea19431845) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x144681286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x14f86e)) (leaf 0x1662ac51883)) (.fork (leaf 0x1a214427811) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1e61ec3a873) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1be17c2b81f) (leaf 0x123896))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xb4561234))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ea3b472865)) (.fork (leaf 0xfa1ec3983b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1de33c6588f)) (.fork (leaf 0x1ce1dc33827) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x85)) (.fork (leaf 0x1422744681d) (leaf 0x14ee9628c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 49 5 (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩,⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(prev h 60 7 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 89 [90, 91, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x164ec2582)) (leaf 0x1c22844f899)) (.fork (leaf 0x19e1bc27847) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1bc3582f) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x17a2ec598ab)) (.fork (leaf 0x1ba1742a84d) (leaf 0x121812))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x13a2444688b) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2bf)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0x1ae1dc2c857) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1d639c718a3)) (.fork (leaf 0xee1cc33857) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1101c7)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1288a0))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x152874)) (leaf 0x34c2d8570a814e28843026)) (.fork (leaf 0xe615429813) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e61cc29833) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xe619431823) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16a2644a893) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1ea2d452895)) (.fork (leaf 0xf21642a849) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1de39c53867)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1b635469893)) (.fork (leaf 0x1d61bc3686b) (leaf 0x12c828))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x12620c09803)) (.fork (leaf 0x17e2844f897) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(prev h 51 5 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(start h 7 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(pinD h 57 0 (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x157ea8290)) (leaf 0x17e2844f88f)) (.fork (leaf 0xda14426845) (leaf 0x12222408809))) (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1e635469893)) (.fork (leaf 0x1d61bc35863) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x17e2dc598a7)) (.fork (leaf 0x1b21642a819) (leaf 0x11d88a))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1021fc3783f) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x17aeee2a4)) (leaf 0x1722a453889)) (.fork (leaf 0xb615c29813) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fa3746d89d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x10d1bf)) (.fork (leaf 0xe619c31843) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13f677282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x165ec4298)) (leaf 0x1822844f821)) (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1b235c6a899)) (.fork (leaf 0xde19c2782f) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x17e2ec598ab)) (.fork (leaf 0xc217c2d81f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x15a2744888d) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0xee15c29847) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e639c718a3)) (.fork (leaf 0xfe1dc2b837) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1d232462889)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x110a1f)) (.fork (leaf 0x1b627c4d893) (leaf 0x149e8c516)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 47 7 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 91 [89, 95, 83] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 57 7 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(bitC h 30 1 0 (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 51 7 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x15eeb6294)) (leaf 0x3785f09f1342584701e)) (.fork (leaf 0xa213c2380f) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ba3646a855)) (.fork (leaf 0xe21b43282d) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1da3ac718cb)) (.fork (leaf 0x15224444809) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1887092ac)) (leaf 0x1da2c4568ab)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x2023846f8a1)) (.fork (leaf 0xf21d42a835) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0x1ca19431845) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1722644b889) (leaf 0x145683286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x16fed829e)) (leaf 0x16a2a4528a3)) (.fork (leaf 0x1a214426849) (leaf 0x20230440841))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1be36c6585b)) (.fork (leaf 0xf61dc39853) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1822f45a89d)) (.fork (leaf 0x1021842e851) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023c4768e9)) (.fork (leaf 0x11018f) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ea394628a5)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1be33c6384f)) (.fork (leaf 0xe21a433865) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xb613425843) (leaf 0x4e01c)) (.fork (leaf 0x17a2744a81d) (leaf 0x14fe9828c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 49 7 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(inc h 61 6 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 54 6 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x15b6af292)) (leaf 0x1be27c4b88f)) (.fork (leaf 0x3303605009a1282200c) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x620bc15827) (leaf 0x1b235469895)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1b617c2d84b) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1d239c728a9)) (.fork (leaf 0x2022043c861) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x181efc2a8)) (leaf 0x1762b45588b)) (.fork (leaf 0xea1642a845) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xfa1d439865) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1a632c61883)) (.fork (leaf 0x1ca1a432863) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16e27c4c897) (leaf 0x14267d284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x14e86c)) (leaf 0x1822844e821)) (.fork (leaf 0xa213c26811) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1b235464859)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1822f45d89d)) (.fork (leaf 0xbe16c2781f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x19e27c4888f) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x10e1b1)) (.fork (leaf 0x1ae15c23817) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1021e434859) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1d636c6588b)) (.fork (leaf 0x1ce1dc33863) (leaf 0x1298a2))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023e470881)) (.fork (leaf 0x1ba2744d895) (leaf 0x14ce92522)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 48 7 (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩,⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 59 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(bitC h 23 1 0 (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1626bd296)) (leaf 0x14227c4e891)) (.fork (leaf 0xde17c2784b) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ae34c63857)) (.fork (leaf 0xe21bc3384f) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1822e45a899)) (.fork (leaf 0xc21742a84d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1d632c5586b)) (.fork (leaf 0x13623c45883) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x2b5)) (leaf 0x1da2f4568a5)) (.fork (leaf 0x1ae17c2c857) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1d6394718a3)) (.fork (leaf 0xf21dc39837) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ca1b432825) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x13e2744d81b) (leaf 0x147e88288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1518f2)) (leaf 0x16e2a4538a3)) (.fork (leaf 0x1a615c2a853) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf61cc29833) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe61ac32863) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1a625449883) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1e62dc59893)) (.fork (leaf 0xf21642b849) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ee3bc738c7)) (.fork (leaf 0xf61cc3583b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ae354698c3)) (.fork (leaf 0xf21a432849) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2402803004003004)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x153ea028e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 50 7 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(start h 2 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x159eac292)) (leaf 0x17e2844f81f)) (.fork (leaf 0xda1742680d) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d61ac3182b) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x2022043f861) (leaf 0x126e4648a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x17e6f52a6)) (leaf 0x1d22e454889)) (.fork (leaf 0xe616c29843) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x202304588a1)) (.fork (leaf 0xda1a432863) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14167b284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x168eca29a)) (leaf 0x1422744c821)) (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1b235c64859)) (.fork (leaf 0x1021c437869) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1762cc4d83b)) (.fork (leaf 0xbe16c2b84f) (leaf 0x122814))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x10e18d) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1822c456831)) (.fork (leaf 0x1ae17c2b847) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1da39471865)) (.fork (leaf 0x106a0b) (leaf 0x118629450)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1d636c678cb)) (.fork (leaf 0x1ce1bc34867) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14be9051e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 48 4 (by decide))⟩,(up h 79 [80, 95, 15] (by decide))⟩,⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 58 7 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 52 6 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1616bb296)) (leaf 0x3785009f1342584701e)) (.fork (leaf 0x19e1bc2884f) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1ea3746a895)) (.fork (leaf 0x1da1b43284d) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1722dc54839)) (.fork (leaf 0xba16c2a81d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1922a444809) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x18bf102ae)) (leaf 0x15a2ac4682d)) (.fork (leaf 0xb215c29817) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ce394718c3)) (.fork (leaf 0xea1942a835) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ca1d434865) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x13e2744d893) (leaf 0x146685286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x172ede2a0)) (leaf 0x1ca2d4528a3)) (.fork (leaf 0xb615c2a853) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1e61dc39833) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xd619c32863) (leaf 0x124818))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16224447889) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1762dc598a3)) (.fork (leaf 0xb215c2a819) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1d239c718a7)) (.fork (leaf 0xfe1ec3585b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1d21a433865) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x5b036)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1478de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 50 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 62 6 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 55 5 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x15deb4294)) (leaf 0x1be2fc4f88f)) (.fork (leaf 0xde1442784b) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ea35469855)) (.fork (leaf 0xfa1b43584d) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1b616c2981b) (leaf 0xc4581300))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1d239c64869)) (.fork (leaf 0x14624c41803) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1857032aa)) (leaf 0x1d62ec5588b)) (.fork (leaf 0x1aa15422815) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xea1cc32835) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ca1b432863) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1438d6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x16ced229c)) (leaf 0x16629c51883)) (.fork (leaf 0xe214427811) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ba36c6589b)) (.fork (leaf 0xf61d439853) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x17a2ec5689d)) (.fork (leaf 0xfe17c2b81f) (leaf 0x123816))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1de3ac7386f)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x16e2d459893)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x11a804))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ea3b4728a5)) (.fork (leaf 0xfa1ec3985b) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1be33c6584f)) (.fork (leaf 0x1ce1bc33847) (leaf 0xeadce252))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x5)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1468dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 49 5 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(inc h 60 7 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 53 7 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 89 [90, 91, 73] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x164ec2298)) (leaf 0x1822844f899)) (.fork (leaf 0x19e1bc2784b) (leaf 0xda19416825))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfe1bc3584f) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x17e2f45d83b)) (.fork (leaf 0xba1542681d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2bd)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0xee1642b817) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1d639c718c3)) (.fork (leaf 0xfe1dc39837) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x128820))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1b62744d88b) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1776e75cc)) (leaf 0x1ce2dc53827)) (.fork (leaf 0xe615429843) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1c23746d89d)) (.fork (leaf 0x1e61cc31833) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xe619431843) (leaf 0x12589a))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x13a2644a893) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ea2e45a895)) (.fork (leaf 0xc21642a849) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1de39c63867)) (.fork (leaf 0x1021f42e83d) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d21a432829) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x11620c05803)) (.fork (leaf 0x14227c4b88f) (leaf 0x155ea4290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 51 5 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(start h 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(prev h 56 7 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1498e2)) (leaf 0x14227c4781f)) (.fork (leaf 0xda1742884d) (leaf 0x15222414809))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1d61ec35863) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ee2fc5b897)) (.fork (leaf 0x1b61742d853) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x2022043f87d) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1538f6)) (leaf 0x1622a452889)) (.fork (leaf 0xe615c29813) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2023045f8a1)) (.fork (leaf 0xe61ac31843) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1aa2744c895) (leaf 0x1428d4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x14d86a)) (leaf 0x1822844e899)) (.fork (leaf 0x3382f05009e1282300e) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1c23646b899)) (.fork (leaf 0x1de1bc2782f) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x17e2ec5583b)) (.fork (leaf 0xc217c2b81f) (leaf 0xced96242))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1822c4568a9)) (.fork (leaf 0x1ae15c29847) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1ee1dc33857) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b633c658c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14b68f28a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 48 1 (by decide))⟩,(up h 79 [80, 71, 15] (by decide))⟩,⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x14b866)) (leaf 0x3785f0a013e2684701e)) (.fork (leaf 0xbe1442780f) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xfa1b43284d) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1822e45b839)) (.fork (leaf 0xba16c2a84d) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1da3ac6586b)) (.fork (leaf 0x15226444809) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x15787e)) (leaf 0x17a2b4558a5)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1d639c728e3)) (.fork (leaf 0xfa1d432835) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x10f1c5)) (.fork (leaf 0xda1a432825) (leaf 0x12789e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1b22844c889) (leaf 0x145e84286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x150870)) (leaf 0x16a2b4528a3)) (.fork (leaf 0xe214426811) (leaf 0xda19426845))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1b634c6585b)) (.fork (leaf 0xee1cc31833) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x17a2d45689d)) (.fork (leaf 0x1021842c821) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x12223c46889) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e62d4598a3)) (.fork (leaf 0xb215c2a849) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ea39452865)) (.fork (leaf 0xfe1ec3985b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1de37c6784f)) (.fork (leaf 0xd219c32849) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x5602c)) (.fork (leaf 0x1ba2744681d) (leaf 0x150e9a28c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 50 0 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x15d6b3294)) (leaf 0x17e27c4b81f)) (.fork (leaf 0x3303605c0a013425044) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1aa34c62855)) (.fork (leaf 0xda1ac3284d) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1b617c2d81b) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1e23a473869)) (.fork (leaf 0x14622c41803) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1558fa)) (leaf 0x1d62b45588b)) (.fork (leaf 0x1aa1642a815) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfa1d439835) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xda19431845) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16e27c4b893) (leaf 0x142e7e284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x16bed029c)) (leaf 0x14e29451883)) (.fork (leaf 0x1a214427849) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1e61dc3a873) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xbe15c2781f) (leaf 0xd259d338))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x13e23c4580f) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1d239462865)) (.fork (leaf 0x1021e42c839) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1a233c4784f)) (.fork (leaf 0x1ce19c31827) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023c460881)) (.fork (leaf 0x17a2744d81d) (leaf 0x14d693524)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 49 4 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 53 5 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 89 [90, 91, 93] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x14c868)) (leaf 0x1c22844f89d)) (.fork (leaf 0x19e17c2784b) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee37c6b857)) (.fork (leaf 0xde1ac3384f) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f22e45a899)) (.fork (leaf 0xc21742681d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x19623c45883) (leaf 0x13e8cc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x2b9)) (leaf 0x1da2f45682d)) (.fork (leaf 0xb215c23817) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1e6394718a3)) (.fork (leaf 0xf21dc2b837) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ca1d432825) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1b62744d893) (leaf 0x148689510)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x176ee65ca)) (leaf 0x1ce2dc548a7)) (.fork (leaf 0xe616c2a853) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1e61ec39833) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xd619431823) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16626c49883) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x10611b) (leaf 0x1e62ec59893)) (.fork (leaf 0xf21642b819) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1ee3bc73867)) (.fork (leaf 0xf61ac2d83b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ae35469893)) (.fork (leaf 0x1d21e434865) (leaf 0xf15db256))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x148860)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(start h 4 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(prev h 56 6 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 2 (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x15a6ad292)) (leaf 0x13e26c4b88f)) (.fork (leaf 0x3303605c09a1282200c) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e636c698c3)) (.fork (leaf 0x1d61ec3582b) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xbe16c2981b) (leaf 0x11e80c))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1f23a4738e5)) (.fork (leaf 0x2022043e879) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1548f8)) (leaf 0x1762b4558a3)) (.fork (leaf 0xba15429815) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xf21d439855) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x18e31461883)) (.fork (leaf 0xd219431845) (leaf 0x12681c))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16e2644b893) (leaf 0x141e7c284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1696cb29a)) (leaf 0x1c22844e891)) (.fork (leaf 0xc21442784d) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021c436869) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1822f45d8b5)) (.fork (leaf 0xbe16c2b81f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x13e2444788b) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e22c456831)) (.fork (leaf 0xee15c23817) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1021e43b869) (leaf 0x118e2a452)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1d633c6588b)) (.fork (leaf 0x1ce1a433827) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023fc60881)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14c691520)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 48 5 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 52 7 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 88 [86, 120, 24] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x161ebc296)) (leaf 0x3785f0a013e2684b08e)) (.fork (leaf 0x9e12c2380f) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1ea3544a855)) (.fork (leaf 0x1da1b42682d) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1722dc4c839)) (.fork (leaf 0xba16c2681d) (leaf 0x120810))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1d638c6586b)) (.fork (leaf 0x13623445883) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x18ff1862e)) (leaf 0x1da2f4588ad)) (.fork (leaf 0xee17c2c857) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1ea1d432835) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1ca1d436865) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17627c4e89b) (leaf 0x144858)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x173ee02a0)) (leaf 0x1ca2d4548a5)) (.fork (leaf 0xe615c2a853) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf61cc31833) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x17a2b44e83d)) (.fork (leaf 0xce19431843) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e634c59873)) (.fork (leaf 0x16224446889) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xc21642b849) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1de3a4738c7)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1a233c48851)) (.fork (leaf 0xe21a432829) (leaf 0x12b826))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2102202402803004)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x152e9e28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 50 6 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(prev h 63 7 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 55 7 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x15e6b5294)) (leaf 0x1be27c4781f)) (.fork (leaf 0xbe14427847) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xda1ac2682d) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1b616c2581b) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1de3b4758cb)) (.fork (leaf 0x18628c41803) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x15687c)) (leaf 0x17a2c4568ab)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1141df)) (.fork (leaf 0xf21d432855) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ca31461845)) (.fork (leaf 0x1ca1d432863) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x16e27c4b817) (leaf 0x144e82286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x14f8ee)) (leaf 0x388590aa14c29051822)) (.fork (leaf 0xc214426849) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1be36c698cb)) (.fork (leaf 0x1e61d439863) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xfe17c2781f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x114a27)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1762d4598a3)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1da39462865)) (.fork (leaf 0xfa1ec3585b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1de33c6584f)) (.fork (leaf 0x1ce19c23827) (leaf 0x12a824))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x7)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14f69728c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 49 6 (by decide))⟩,(up h 79 [71, 111, 15] (by decide))⟩,⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(pinD h 54 1 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1656c3298)) (leaf 0x14227c4c821)) (.fork (leaf 0x3383705e09e1282300e) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xde1ac2782f) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x17a2ec5983b)) (.fork (leaf 0xfa1742a81d) (leaf 0x121892))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x15a2444688b) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x63e)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0x1ae1642b817) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1d639c71863)) (.fork (leaf 0xee1cc33837) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d232463889)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b62744d81b) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1528f4)) (leaf 0x1101a7)) (.fork (leaf 0xb615c29843) (leaf 0x20238440861))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xd619c31843) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16a2744a893) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ea2d44a835)) (.fork (leaf 0x1b21642a849) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1021fc3d86f) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1b635469853)) (.fork (leaf 0x1d61b435863) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x14620c11803)) (.fork (leaf 0x1be2844f897) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 51 6 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(finish h)⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(pinD h 57 1 (by decide))⟩,(bitC h 18 1 1 (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x217a205cb8f16e50ff610f88671122217a1fcc25f06650fb627584e704250f5e11b8be887ab2fb45c18ba307a72de45f643d195822b0c10143cf975a2fb21e6c7f117c50f2e5428a8f17f10f2653e8a7917f10f1e3fa8be2878b0f9410043bd828a051c109439997d602c416186c9158a2dc21cac47908ea08021c9c44d08a6084a1c8d0af217d0a6614c8ef8871f0a6477b438d85323bd21c5c2991de50e2614c8ef0845b08b47044387845a381a1c2c22d1c090e0e1168e02870308b4700425d84ba37ea1bfc25d1bf10df612e8df686f709746fa437984ba37ca135c26b1bb90dde1358dda86eb09ac6ec437384d6375a1b2c26b1ba90d6e0058dcc86af09fc6ba435584fe35ca1a2c27f1ae10c4613f8d6e861b09946a9427384e6350a180c2731a8109e613c8d34850309e4699425b9a4a0a0412d8d1685fb0a0468942fb97c226ea17ccbdd13450bde5f0875e85eb2f843ae42eb97c21d6a172cbdd0e8d0b8e5368cb914e10b865d682c193722bfa15fc0b1057b155c09b42b9940e2a3453542b78f8e2532159c48304010a8631b83c1087d02ee05d8200853b3c341e18f0e85333bb40008eee852708cc5f4428f826e00e409e428b80ba2fa2144cac71592080a032c40f00ca105a13dc46d09ce0ec426f426f9a9602746a6426b9ba2087c6e9425d9bde37c40d1cbe9034621ec5f542599bbe30f46f042539c163834117c1d717d108b66fe82231bfd04d66de8dbb1b1e30d46c8412b8256369a005c00b1b6e369c0c7800b04fa09fc6db81351aca35d46c3800b04fe09946db81351b7236746cf8d8f1b22360c6b982891ac5063e6bc8c311af504d66d38d5b184a3572005c28b026a09fc6bb827d1ad209ec6ac82731a92063c117825304b20974116800b217a42ec66c400b8016339a116c22d19e909761358cfe84b30974686425384b23472117c22f1a59063e1378d3a826b09fc13e826504e609e46c58d8d1af235ec6ba8d651ace356c6aa8d431a6a04d412d82531a2a345c6888d05031e340a09acd251a3e04d2145c27f04fa09946d08da31b1e36441418d871aea359c144cd531a9630746a642839b22363c6bc8c2d1af50a061408d010432340a140c2531a0909fe6b582211ad909f6132827b1aad099613e827f04ca096c1298d271a52348468a8d171a2234140bd8d0284ff09e469b427d84e6351213dc27b04f209bc69c427b84e6351a13ccd2f000634c2139cd3d043634fa137c22f04ca34aa117c259045e346a12cc25d04b2342a12ec26b04ba33f2135c26b04de42ec85c8cd684df002c672426b845a33ca132c22f04b63462117c259045e342212cc25d04b233ea12ec25d04ca42e485b8cd484cb002c671425d845a33c212dc22f04a6341a117c259045e33e212cc25904b642dc85a8cd284b7002c6704259845a33ba129c22f19ee094c12c90b32162333a12cc00b19b9094e1168cea845f08bc12990b521663342129c00b19bd08be676822d97be33a2005cbdb19b500260048c91001508ae0048c8f001508a60048c8d0015089e0048c8b001508960048c7f0015001e0048c63001500160028c09000d088e0028c07000d08860028c05000d000e0028c03000d00060008c010005087e0008bff0005086e0008bfd000508660008bfb000508565f08bdd17e9084e5ef8bdb17e5080e5ee8be117e108065ed8bdf17dd07fe0058bd9001107f60058bd5001107ee0058bd3001107e60058bd1001107de5e5800a83eb2f2400541f196c6002a0f7caa3001507b64df800683d3264c00141e79322000a0f2c98f0005077e42e8002836f216c00141b58f4a001a0d9c777000506c63b98002835f1db400341ad8ed2001a0d5c767000d06a639c8002834f1cdc00141a58e6a000a0ccc7330005064e3988002831f1cbc001417b8e5a000a0bcc0070e4a00120bac0070e4200120b9c0030e3e00020b8c0030e3a00020b7c0030e3600020b6c0030e3200020b5c0030e2e00020b4c0030e2a00020b3c0090e12002a0b2c6f90011058e36b800882c31b54004415f8da200220abc651001105562b3800882970f5c002414987aa0012099c3d3000904c61e78004825f0f34002412d87960012094c3c90009045e1e38004822b0f14002410f872a0002086c3930001042e1c8800082130e3c0004105871a0002081c389000104061c2800081ff0dfc00440f986f6002207bc375001103d60db800481af06d400240cd83660012065c1b1000903260d78004818f06b400240c583560012061c1a9000903060d38004817f069400240bd82ea000205dc173000102e60b88000816f05bc00040b582da0002051c16b000102860b4800081370334002408781960012041c0c900090206063800480ff0314002407d8186001203dc0c1000901e605f800480ef02f4002407381760012038c083000101be03e800080db01e4000406b80e60012034c0710009019e037800480cb01b4002406380d60012030c069000901260338004808f0194002403980c60012016c061000900ae0168000805300ac000402780520002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x217a163c2c717d50b261648bea858b0b145f542cb85962faa354c8c117cd1a9e45d8be68d4708ac5e346a196ea2fb234ecb7917d91a6e0048bcc8d332dc45f6469796f62fb2340cb7717d90dd65b98bec868b086c3bc427980121c120c7c375031e37146de8dbb068a063c6e281351b7636f46e388391b4e36ac6ca82791af203bc6bd434597c605320c7c681068a369c0c786990d021a5c13c8d971afa0c44316826f06020a0432c82fd1a1e303c68846998d022f8c6c88d950d2e09e20c7cd8f1b2a063c13c46979af203646bd45359f5e14d47d84207840e2f9a34aca7f0f7a0b8a1f7c3ef07ea0802349cbed175e23bc2d9469181d6039c100468f97d207440cd82928d1b2fa40ca824104791a2e1b78057026d1a2623583ed09511a1e2bb82008d0b002437687048cb319646914345868a36ba244c48921051a0e24490808d030d146d8426f84de353a316c62d1abd19fe5a98b3c8cfb2fac058836f058519ee1558c3f055d19e682e8b5b20bd19d60c486748803101c1c984010cef06242dd867581ea0ab2339cf5f08aa3d82338c21b08f2188a337ce9312423a52336c28f042519ae00282128cd33b4c1b68ed08ccf3a847518e931d2a3a1c62f8e7e82332f8c08d8c2902311996000846d0c01198e20b8c0d0825028e05180a1052519861d5849e8cbf2fac362865d81520b0a32dc3ed06b711ac29384a6847708ec5f4435597122e0c5fc430d97220eac2de4283879229c213fc3ab0d5616f2091cbe30246303408f427d83960cec198426b8c7e070430942659122225c101425d9132226c101425984321cea116cbeb10ee246c487414193fa27e4101412b8276308c0a0412789d213945fb40fb94de32f4535400b84b2196c116825d04e637b41358355061a002c132827d04fe37346dd8dcf1af20a0c0938d7b1af236f46dd8d4b1a9a03ec3e88be2824f354c6b3812b1af236ec6ad8126825735d46b18d731b1236740958db2861b0c346c1835b026a36621aac35b026a0d546ce8db50016373a32dc2531c2d09667158e290cb6386412c8e1a8cb709cc6f4837f070e0dde1298e1484e70ddc32d83451b6a09cc1aa8d9e8cb7372c1a28daf1b4e37246de8c371b750d161398d9b1b320a0c13cc25b1afd09ce12d830d1b09096e1a2865b0cba09cc13c865904b519761378d508cb718b46b0465997d2348402f8d1e800f3b7c0038ee08caf3c6c0028f1c8cab3ca44ea8f2a8ca73fa42ac8fea8ca3414c31590548c9f427c11590a086af429c00490a886ab0c346c483570c5a09f46b2430d86aa193c137830c8c9f18b46b1464d85aa025c15542c385862faa325c4370406271c53546498ad61072320c197048208ea31bcbe9048a01441eb463397da1204317c43716e118b66ad80b31ab918966dd8dbd10a2212c10a46238122021230ec46d073e129a11bcbed16f22dec507848084672fa411980c1046d186e11082128c030ee41f783968be32fb44fd85a48bcf00041f185e68bd72d2c59b45e787420e5a2edcb3d19762cda2e6cb1b1611172681b85f1207111a63d687410e75118e2348463042516e631780648b6f2fac2b385b58152084a2d9cbed16e232fc5bc42b388fe0aca166c2cd17d516c65f68bad15722dc2094c4d7025213722d7c28b057916b645e8be68b5720cc10a45a984c2098c10045a3882e01942e285bd0292168a2d2cb8b15522dea2d1c0cb0425167e08b82128b371fcc5f14589983e0ab22c3c2d3030a0aba092c3bd042600f409245858d460b5c155458384c602122c0c9c9139e080a2bec6190aea16f22bdc5e70bd2084a2bcc0db01be08020b1c55908910586002816302c20f622b9c393082115b6195833518c225322b4c2d30595159e16182c90186159616a82128ac72d341d5840e8ac340dc58a90388abf2afc59a455d85523064156454d950e2a4c5fc454990a621545fc45439196233c5fc454197d2135431f848d087e08cc08b80c1042510de50884368a7f421436490868a6f1edc5088a6c8a6b293c52582148a631aac24f4529988208e2290cabd1576080a28fce471cb90b6674982d91d29147641a8837098d145643c85148a371dec22b451797d208f462183d68a2b2ebc1e88513960632d4583450f8c861112113d067044e41a2282cc57065514067d784ed1f6113f681b903916362c7410a445b92b60d8422d44fb984204ea27bcf831f2d08967fb82251ff1133684484cc89e70d9c09d44ef922a2faa271c9b503ce2c1226ac63f088508a61149092899b08a484844cb8f621fba263cba917462fe2260ca0f090d12fe1968c53065112ce5f1895b0f5e1fba255cab9175e21dc57f449b975225ec5e64499912a2cf224bc7ab0ef112563de8a708927128c63484a4891b2fa431f83d6891740dc2f59038891341f4356907e84534234114908e890f23dc47a8202890b0f445b84475941a11d2240c8f311e2080a22ec45d17c511f65f1895b0f5e1fb223dc895167911de55c8aff175e02c45f544759416080a11ec23d17d111be3d88a9514dd11763f68c9f0fd5116e4b783f888b3170463485c288af284447987b70ef110e65038a8d14e907a60f48202886f283c101443397da2ae459e442f91de2fb2215c367066510a61708bec883f0f841ed8200883b16f42e280cb0bce084a1e2c3eb0789106610f88e710ce) (ReplayFast.packedGroup 6 0x1d7a3cecbe30f0e20c41e6479992aa1b3e44a894c89df13bc65486ce8ef32aac3bc435186a22fda3adc0e30eb51e56364869884a3092c12883ec8f232c4458982148f1f2e341ba478997ce091401f82088f0b307c252478397d60b2c61382cc8a532fa429483d68d5b1ab41ba477b912a2d245a04779933a1b9a343c5750d0d0dc65d78bea86bb0d741b88bf68eef062c31483ab04fe32042dd4775873e1af2070c03301c206fc1ec4773830e08323b8c0370eb91dbe1d186bc8edb090412283ec8ed7066c35d476997ce18a40c58767840a311410347658482091410947638132127a3b0c0ed0ebf153c291475d875618a4207475b86c20d040de83348dbb02bc04686dc8d672f9c01f82450d651d5e5f3834b02fe081a3a9cbed17162abc1ba41d9806a07641ec474f8f820d123a5cab5156e080a3a4c9b30d951d1e4e98a6a84e309c40bf82a68e8b14047de473f812a047a39dd01720510e2e8058fdf07151c067da8fc8800f001c7d246ff9f163e9237ecf8b1f3d1bee7b28f7a8df33cec7a746559e763d521c4c3890ca91bd674c8eac8de73a64759438187023a0a334ce6d1d05195e7368e8886f30de472e437b9c3e38e2180ce1f1c650a7600387011f41001e00386ff1f19001e00386fd1ef9001e00386691ecd001e00386571ea1001e14e830106f6001c781429d853a3cf2180c6f306021bec76246f38de21be475746f18dd61bd474d46eb87021bcc742438187021bc4737438186f21bac72f437984a60e04724425384a60de471a425386ca094c710402f801e003410c8059083e00ba39cc5591539021610d80db011e09dc042451582de05ac28a451b84361e3c28d470b96be26a2328cb5f0ec9193e5e189bc89132f0c3b1425b84b61c2a140c25b1b560a043288dc286cb096c1b2864f1b59089e11384888e0f089c38347038e061c1a39bd03520891cd681990448e6740d48214731a066410a397d01320491cb680990228e573f541c747299f5a3f0a393cfab1f851c967d68fc08e473eac7e047219f063e6238fcf5b1ee11c767ae8f708e373d747b94719870a3d1a14cceb905311c5e75d82988e2b3a4475247139d1e3a92388ce911d4d1c3e7328e788017002c72a470d8016394a385cdab06c9096e385825b1b011c2e6be8d9686af425c1ab4387a12a0d5a1bfd09721350dde84a909a831f063c71e42fd831e38ea005c18f001638fa139c2fd1c45063e3858377070e0dfc0c782731bd51c2e17e8e268e130bf47124357a1320d5a114d08b0451122683d84888e0f41e42444683a0ee1a0a382d0750d05089e82882268e07413c1134659a09a1962329d04b0cb118b6824862c871f3f9c1c7438d9fca0e32112cfe3044a194c7f84225844a3ffa380cf890dff3de437ecf630cd33d3432bc29d1e710e16784838487073c1c1c1437d9e0a0df232acf0106f50a7600386550cae3bfc14e8f108caf195c78f46558caa3cb214ccecd05310dce764837286233b1c18843899d860c02003c6fb0712001c76086691da9001e0038ee28df73aac37cce970deb3a04379ce6b0de3396c375ce45070338c41bcc2531c390d966e0828084a71944129838106f2378c6df836484a7094c70746519b52193e6be8d9284df344413743919a1e09ba1abc39106ae193c852435786ae42b21c8c3910ca2193c851465186ae42aa113c22720ca194482d4227844e41ba32cc65920c6194482c4659844e41b2316c62d20c2194482b462d844e41aa1c7c38f0ca63fd21c7c22520050e361c686531fe50e36112900087170e2c3298fee871708947fe4385870a0e2c14e8f188717195c79343858caa3cd21c1c383070a0a7478b43858cae3c921c1c6551e650df61be8383053a3c521c1c6571e450df632a8f3086f70dec1be829d1e250df632b8f2086f71954797429985320dec3348edc86f7001c7754373871e0dcc3348eda86e7001c7744311871a0c443348ed88623001c773430187160c043348ed68603001c77242fd85fa0e140c78de706f90bf61298e1285030a041c1837b06e63792140c2531c2109be188862d04de0c0414082fd0cb1167e3a2804317c50e5e7ec853d1fb5078e000841700ca167c1cb41e183c2078c06685728acf159c5f54583843602ac2c14177843e07440cd81768dd30cec0c582ac8b9b26bc2e646e78002271c4da89968c03000430046e5843e15c40c0817681a3086c06880ab01090c365c6830c8b130b4c0c285890b0d11a610c84688dbf086c05780848dbb086c2c145a58b4a2fb22b4cbeb032a15a236dc001074215bc1cb449b843e073c0ce8176892f086c24b44578436115a004c009093510ce37b84328db32d145a98b3a8daf0cf41fc463b89ba31b426f462381ca086c056847104d2188a2a8c63b0012154437587048dab138461184da8da72f8c3f78c99078d1b465368ca514e9082e1958c49065d08265f382091872082a27dc4fb027d033e11080ce8d9f24445f546cd91862f9a365c001132d08ae11586fc823f047c5f146c78fda2f8a360c7ef17c51afe11087a88d7b00041cb46bb843e05da35cc21b0109046e08d8be2823b04745f1412182422f8a1ecc219005d08e611c8be8844700141ec41b9844606e211ac23517d1083e1078be68d6b08245f34075800601d2102c20517cd1ace1058be6841b08345f346b1843e))) (q (ReplayFast.packedGroup 6 0x3665f18d9101b235ec3ee499786c604f2160cb59058126560e281c90401264e099821293230a9c03f82ac8a073ebc2818fb0931f2fac73e866f1d0e3a724c6cbe31b221f72320c64117d110e615c8ca10871262e1228210931329d46508a6a930f0a244e886ca8acb0b4c2b24985940a28241014825873e0f6c4124983806a103a4c0c6ab07521922333cea30cce39f474342a187be0a824bfcaa90f222c1a4bac44518d6110a4b5c3b908da1dba4b1cbad0b4925865f5836305ae1adc05882c892b303a41ec49538e8209624a1c8190fe2085249ec9fb127729fc536472b8a7a1caa49cc0e5126524de2098c65082124d630b85728cc314f453f8660926702b435c490d8bf2084c58d890c926314f4538492f9162407a488c0b1123d071e5f381c7122124ae1d984e0925318fc1494927874a084a491cc650945248609b8c290271247e26e8c6b09b524762538c1b0941246e0cd82c29233017426a454197d215045f480550c7e110c035848c922f255c3c586c692232f9c30f8910922b29c417181629227238c5c78b7c92230104103457387be15ca487c03d02392436001821492170eac2d14909936e1b2a1afcbe900a20d7c11e464b85722a344e6864a84732fa411c8c130475241e0bf834b054d150602e85408e8f29ac3a389d1090d240e016812a920300f410948f9814205dc1b848eb86de0a4a472caa9175a2df2470c0b10271235609d8077026d234e3e7843691a32ebc34c484388d6038c2a58842919f155c05884d68f0b11b41cf87850c3916ae41885aa91930eac30b840e918f081c06386b4918b2fb45d7823691870a9c06482aa91830e9420b48bf88da0efc3ba48bd97ce21c45a486a69117272c07c47b397c61ecc1e648618c2e09fa422cbe7031600dc0e48206890b2fb45d78484852b0a5414885bc8fbb0d94422472b881a31c420a439187221272384c09911161aac1c8cc75093d03e654a87c714d503de07c80f707ad09ce1c88e2f17d22f9c70d824904e638dc72546798cf21f721cbc3970e550e2e4308397071518b633c862c844b0e5c11246f187221c221c4c5e507110df62f2837c84df0e4413786f11d650e0e2f283828e33179438c42fd87220bf245dc39104e5063e1c8818e87030e4413783808dd70e4413786ea853b09bc2f28391053922de13783910de23ab2129c39104de094a1b2c39104de0d9209ac39104de04d2387c00b0e1d001e1c885e504de001a381c6790e05089e33c82268e0f19e438346598cf21962329c6790ca51cbe430872e8e5b2184396438d872e0e321c7c3971fae0e3a45ac861201d22c643090108f6b1ed43dc8202915f1f0c5088a6a915b081c031820c9157073c0e9820091530eac293846b093d229e1988c330665076e0ed81dd040122965f38629040e0104022845c91470b6475046cd8c72067414945ad97ce1b3465385ac914308d4625823c913f2f9c020834b0ed1227674982f31d292236229803d08290f8e1f183e90401222e04c86ab093922265f688ef17621a62105c33d0415221e2958492910b36f441c8dba85033e1c280828091072fac36281a1058922060ea8361066121fe1b180d5065d0de613783911c5e0de243eca7f0f7629b243dcaaf0d2d21be227845117ed04865468a76823b2f8c08e8c1902411fce35587f290db19cc7b4485f84521c14266885e90d7097459a485d8a9611ac26b470d8ab22a5421f400b87221c344358e2d10ca2174005486b85fa002a432c2491c3121868028abf200d0e466ef818d1bc109be430826f0b3e0e42430cbe707220114137485fa13a0d5a42ec273031d216e3e18797068918665f68baf15720f4a019cbe70066186442cc18b040d013e027803107b1215e0ea81d7166d1dce120877290ab14f429586d08a1f0f0428746d5975e2ae45be43b7876e139c36a48459b7a05346dd41ed83da2c1a421c52b0a4521063e187c5040520fe101852110f20ff241ecc970d8120ee41a883717f10136018804d07b120be31c8612892f1e5c24b482d83aa20ae1b384be90530e8c412482797d2016c5f486430342074c149482587761af2411c03707b1140e0a58503042507b60f68afe8fcb0d843f2481fa07e4104245902720551fce04c87f284af390412b8e4290333a4c4958e94902f38bc18048138c4e204a40ac3ab0819204e352822a85033e3c12dcfa31f7104d612d81350501025604a876490230fa41f187ec901f3da4406cf3f1ea5047e72088c91c85046e08f80610235200604a84eb0925092672082491c8513e67d784f91f611fe605881368feb39a473847f383160a9a3f5c2650fd51fc6749892f1d291fbe13a827704011fb613382690401179677d83ad1df9178e2f285e28fd7218435847e986ce04da3f3cfa71f791f960ea832881c3016c07047e3968a2d2c5fc47e184ca2cda3efd02f207d13fe27f82128fbb1c0c32982290e0a0ddc26683868bc7178c5fb47db86d22fda3ecce711d0d1f5e3bf83448fab19f43e887d383462bfa3e8cbeb0d8a068433e47cb933e1b9a3e4c61f0082103a163c2c718820b223e0cbe70d6a30ec10747ad97d60b4c0ca87828f57071c10047a986c20cd23d3c893111e080a3d2c5710ade080236ec2010b521e8a06ec48301ba1b723d1c17f03761aea3d0c41118ce10523cfcbeb05aa02a4163475f8d22) (q (ReplayFast.packedGroup 6 0x216057847101090d0e1a185e6972301143634b838686049a5bcc0c501ea1e0a5bbc3ab082d2dd60d181ec96e715941098097055d2dc626f8c2709c12dbe29d8708931b155c02e898c930b080c4c286ca931b18fc1ef843e82ef060c0bb42cd8aca0b321b2cb6d06ca26325b6cd791af603ba559ce731d0e2aca5b5c09d07992a8e0588aa2910b191c7ab42e987260ba4437436586ca04d44428da696d303c42a58aea96cb07543d44331869e24fc1984b6391321ac25b0cb05196e2c1a5afc06100d2104a5aec049005a104a384c3ab0e112d6e2cd83cd137a01141a7820688af02cc058845717d52d5627580a70c75118e7af84631ec12d361888e9d1d612d0e5f3803f0d6a2cee033804702711436077853d0a1a0b8a598c46d04012ca60668212964f02e41614b2589ae31d426c43f986760fe2585cb0b0d310a0614089c496230fb41db84dd014e084a587c25f114d2c360c085bc8dcb127c04084a6833f067c372431195020c421c4ca8107110dce54083728e2f2a0438b429995020a62585ccaf0d2d26663d8899895fb1abc34b4af988da0ec61d886bc88df14f44e5846f0a762f8a57bcab915eb2d6459f4af18d0e185c30940c1818202fc10640eb81d6015c1ec4095894e128c1d28094932f02c44cb45e183421782576c05f05252bae293846b0a452b8619d87a895bf10dc10f83ee95b311ac23982e288172fb44fd840a95af01743f44acf83160cec3f68091054d2b2e5f68a070d312b1e3d7895712992b160c485e90b851fd675086670cde1fd2560c05d02552ade35582a6956b220461587e4919b39044668e4295670b6474e473ba07640f42b090150e7529d681b9039163a29d2472cb8b11c925764a8895d17f12ab65f583630592030c1614aab85a60ab2552c0cb0b892a8e1b182c2954302944df4a9d85ae0b445fb47c593a61f1254dc8e711d2080a54cc64300ba10fa549c9910cea084a547c8790d611b5646e86d48f8b1f1452045fd86a617f459e4a8b88e61a623cec6af0d391e1e5f1878719261e72543c0b10a9e135a426cbed155e1f82423c847109a13f2540cebf069e3af20c7c18f1c5e38da53ccf7708e63dd253ad037121a40e20efc6af1716128a0d9c1b303be080a539c6af0d390a9604c834b054e31441524a698c2e0e842074a6580ba154c21f4a63848e090c5fb4a618426159404b89c39382270c4f480ce94bf2cfc6558b3494b7153c147493b8a4e0eac03240398072019c11a45059c360dec5f38e4b1c9a09247168300865b038c1a08505065905060a0893a8d372ed434d47a984be1ea2367c9770f5e1b3a52ac25d12ee294e3d7894c94a311cc2ac8c791311293e1568991019a0e4a526c09d078d292e022825894930a2c149446982da11a2523c33d01c60caa3c3cbe30f0e20c42cd4a45855a307c1574a4387da25ba3f0c9fb0fc10956076882c849b093412a83ec9483281c5488a6a88d309942344a199d260bbc74a496f894a307c253491393a2274c2404331865630bc19847e197161cba38acb490fc11c4638a87111d263a547458e7f18be39f2458c9d3166d06d636081b50d8d1cbe5f6837519661a5a396c18309351796159854f025219b21cbc3970bc90e3e1c785e486fb0e3c396431186220df217ec2fd1c9d063e0c78e508bcb22c4397438591624082112c2251f6a3f3a1c1c3830bca0e147a448b587063d12323c3831e85089611288b4871b3f4c1c640f181e228621a9c64717d10d3e1a78be706a625bc5f148f982e62b1c2c083ad0d9521ee5f6826d11a10fbe1f782010d0e25aa271c6f7067a038c0ea87a883cf079c4da84e319522c22414c9fb12251d8e3558762816f02dc47c47738ee62f9a366c87b17d907460e886cc8adf15bc41447cb95561f2a51fc6170c5218ac5f388950bb528f65f68b8b15522dca0ecc3eb03b10efe2b783bf0edd22fe3578b9e907f05cc41f457f87ca15fc45f490d8bf62432300c57508da0e8c30048a191422fa2409c27701e2120c36f45e78a72204a23fc56f08fe0efc2f34a3b91be219c44786b08ef327e43bc432984da08bc4a4832885f30eb417c437b8de20dea3cdc7810f36115a51cca7f0f6229c239fc73f17c528de10f82009467274c4e8820294632eb434b413f827e30bc09c49a386ce268a515cb8f0d0128965d886809447238c1ba4a1f9fa20e3250ec05b07b1286e19f833717ed28660798200942f167c2074a1597ce1d0445e4a138b6627fe55c8bec93fb2fac1b0819b05990b8655c8b5905c127de5cd86a291b320fc101473d8e7a096241fc16f02d6236441f49f381ca03a4100413d827a304c09f49ef872e1cb202fc05f17d127b653f8a7093d301cc03c82aa93cf2f8c049812293b72a9c5ac877a93af3ee44e2c8b51f9a08922a1ce410a86390a279c05d09e50b1e1638bea9387020404d82aa938301f404182aa937f008400c8beb06c6159a4decbe3079a324c2cd49bb92ee25324d9c53d14fe0eac24e49b19b7a36ec0a949ad93962a5453549ab93962622380cf5f18e63d821c5c701071526a65fb8635048e0f5a4d3c9d104b926962b0902b202a406a4d1c05d027126865f481d51251267e3e787cd0a41266e44c8abd1669266654a8a7f14ed1f765f3820f182208323dfc9850406274453540d981b21efc6bd81351b4e221406a8d8f06c9) (ReplayFast.packedGroup 6 0xef409d41ad8f6a06b439e40eb87d203aa2c1c0910b0506ee5f381bb0ead027e04f8c4695c306f457041bf837e06ec10048b7916e0e22075c1bf01d5033e04b80ce98f731ec81b4b17962e40e2052c153014932d64e58b348597235c4a64079858601e41654209880e082263bcc7717cd2e465c8841299673a74379445f96ba2d7c27d431188be1592137c26f0621245e48b8be2996323541c94cad952229c229fcfbd0a7d2c3e19d8b0e995704b422343af8726084c1d7844693572a344d54ca78a3e195a37ac38105b21bd2652cb870d2d306653f87b11831133632984cc8a0b0c5418f82c284b7096c1c6427384e630220b2c5051811057e0b2815f17ed1a0e6de81591b751336113862d04521a0c1bf84cd06ad05060b7814097eb03a45fa4bb586ce0cd20aec1bb1769056e0ad815c992b32541c4461ba06e40e427e85fb0bf2186a651c1a3160d328601f8bbe8e7310843ef41f786de04da0f7c1ef03ee202439c4c9f806e104a64ec5f90b89326e1c2902e993306041004c97808a1b1a17bc05f05ed325663486f499273cdc7a586730df106be0d786c6921b2c744864c919c362f9c640cbe91c5e09246404c8f86c60fe25e5c98f05b23a72107cbe700822f2a01dc03b041d323675a83729327025c344406b80d6264a645ce4b1811106e20d840e991311344604c158fda3052606cf691819321e1b782be990b024c1c9441b8836103222fc45f15393206180851e82831edc0a04c7f889a088a162cc51058931f65f58261033619f263dc82b207124ce34889328a7f287c29f4c39855230e41554c79834608f263bc17f18b131ce28f8e7298e302a41634c6d8eca08f2635c3c315fd31a628f866898c711ac630c3ed0b692f4e5e98bec98bf1a0c2664c5d9ed230347c747818f02303262dc4c716f931665f3833b037a1f7262ac3b3089a111a4a1c3b913e50bbe17780051285263e739898e908b2f9c19d884497b700dc103498f9cfa263c7438bda8b6b138426e83b30b69312e75883109893084c1c98222988f022435c4c43815e1b7c0948089042530f601f8453082530ee0588aac986f2fb455c8baf122616ca61ac82b0b7530c65f68a9b081505760ae8bf6982302c4345487587721af2407c80f18191f7e20b8c11082914fe398892f0fbe14fa431c1090b5120ae2fc85fb04250d46076882a86930d241a841d99f223e8c2808fb8827b029c09e40d380ae034c0ec474d90c621d45b1448989121d32617cb8f0da930b60588920933f00d41ec46fb965e267c53646f98df21bea091cbe30cc6048c0a483bc94472fb45c78a2298570a242d94c2993962d02612c7ad0b6d308e5d18696984318fc5f44c1f84be21ec5f54c03975e300a60ec1830d7513c6519893c82a3029c0a884f1019d26fe0538beb0f2a26fa551caa317d5306e3a188330da51b3e47786ce9563041c207477b954e1dea0d7c1af07990cae13688ef06760caa472c1290acd203e7a58f370ce6203a42fca7f0d8d1d262c08748841310241044749933a2ac43a446598cb2217a440c25f110113d627c82131f5e13d47d8486d93ea23923c0cf4b1e823d4c436412193e204822a6c54d14ed125e3c084968b4b1b242d24bdf869e256c5ef42ef9d260bbc74a4c1994662a4453b47518ea21cf612e873d040530560bf86ba90ef21dc2894c13844208525f9c9cb1331012e5f983cc806300c40254c0f962e2c645fc4c039806080a5d9c18d0419236e46d84968e77409c815873a96db068c28947058e0a1332540c045082529e64f88a91147119e63578b8b0b790de65d98b6d06f114fe29f86788df729e437d426f96da2ecc137472194f21c8227bca7909ed0e065b68bb307011bae5b68bb30dd50a7653c8bb316da2a0414e48b796da2ecc45b425396da094a09acb6d0269147e5d9851e8e1f2ecc387400b9766002c7328e7a800f29e45d98b6d1502001a114c53f0451133629f84cc981b29e47bf4c0b9766398a604cbb31cc1301e53c8f80980b105c03281490ac90d1e1a3824304192e465c884168243272c0904c038a42300643c8afe97ff26e4584404b80960f625c8c53d17212ff653f8bfb8f7a29b25fac037005d0296052813897e714f42074bf183021aea075c03701d5048653f87bd02412fbe3de894c8f9314bc3e4485f8a7e1c1c42f4be585b239f25efcbe7030a1f7406682ac97bb1abc04c839097b73a7c734866897b32d2444a8b368ea72fb44fd875297af2a545eac9cb14dd2576544895c8de71bcc1884bd395721a4a5e8c62b166d2f3e5f68b8d14452f365f38181179718a41034bc983062ada064c0c90f052f1e3408cc915152f160a580f504252f0e4bb88d70f312f060438069132509e62aa8278977f18a42064a2b97da27ec5154bbd83162ada380c7011e9514fe29f90851772421a29fc53f17d5199e746866684a32fb455c869c849b0944126812697772fb435786ad199a1a02179cbed0d3a1a8c26342ef85e60bbc1094bb783862fa25dac1810ed52ece72b826d1cb1228e5f58e7f1d16228a5d5c5c5187e17025d3c5650cf52e7e361827880a702c4029815902852e6e1dc8200973300fc22989368ae700fc2b94b97925e40ba4e3c9c7139a080a5cac045081d260e29d89828f5707343d54b738b122dca5c9c6f5071124d6109803d126901162cf804517cd)))) (q (q (ReplayFast.packedGroup 6 0x2fcc47b88f504da334c55f869317d633bc08a8cf717c6256c641863f06c21eb404486c917522e8c2a88a230b3e1b4c41a883718e1022667e8bed17e623dc47a8cef17c62664669860b0c0e2afc67e86970d5e1a4c5f583610a962fcc13685770aea18fc3bd8a230d6e1b0c07880890f520cfc19b829710de204c4ba805b0d0d33fe5fc8ced8fc633b267ec9fb17d92fce6698abf19de2fb42d9854b0d262fac3648be306c218fc12f8a2313f62fca669c63f0c2e33a2638c7e30b022d645a04a238f5a1dec669459f97d6167c50b84130a5a0e4c5118c7099f72d4c28e4cef99de138c5f545e1998e178267cc18919ea16ea67bc0ef0f8e01746438bed17d62ae4349474b8e960dd2552caa50b7933d606b80c5047d33ce1e88a8e990b110c08b843e93c70f0c4f1843e85e30db4178455d8cc60ba42ae867b03123212676cb5316810b2e4bb82ca97871f1c5e14ce192ee23bc5294cdf890e0dd23bdc44d0ef5335627b87228c2b1854228866285d3113422982e89447114418849c3832a084a3edc1c10eca08fa176c3590fb50ba617682e88ef70ecc224468f86de1a3a150c09d08f904561ef8115157e040c150805d0aee1a4c5f589f3190d193602e8abf0aee1a443498c8717d516765f688e308150a861508beb022a2afc5f6877b13f61f1c511825f0b3a16841d380890d2a0b8c5f1833d0c9902265f5836104be1eb431f8ccf011216dc1098451089e1b0c35b8a1b13211dee1508beb022a040c5f6863f0aee16742d0877b17c627ec65f83a703aa0d8437b825f01e20cd43d68337067e2fcc0448ccf0b6e1b0c35b886e811318fc66789750aca084c02d82a901121a1a3bdc2a109c62faa37dca330ef5100e36182788543045455f8692822b2fb431f8ced19e627ec6708cf30f8e2fb44fd8ced0c7e04545f1895b14721a5466a8ccf0aca0a8402d81770742225410085a9043602bc20188f509e1100e4a6897715721e5416342a18c7e2fb467989fb022a2f8c34a8ccf19da28e466a8a7f0f8e24f42ab8975087e0a8420183c306c21bec47a88f709e11bee31f889512b61f1c0ea8cdf129a0c7c4bb89c30df53386097805d0aae2f8c6438695087e04040bb89f2997f2fb44718b8f1985270e3d68bb90b6d045667987c717da33b431f89c304da238c47a88f719c2333c08a805b02ee0e9c1d082010aca023419e867a822b18fc5f689c311ea33cc3e388f719c2333c47788e304da33b408a897508a2113c1b083498aca1eb410985b701261b0c35b83490cf5270e6798bed13f633b466186af171e0e9c19e89c304be33b24e1c7c70c7e331c2f08ccf0c9a0b8a2f0c5651386084a052c0a5197d0aee36285e0856b0ad415d82ac99e718fc6338ce882ef09840bb45e187821782678c2010b5205da677cbed15721a4a676cbed17d62ae43494a5392b6294a675c36f17d528965f688ef144926664e3899899d3075437b8612849f093c1094ce78ab2154c24a496397da27d44b14ce5968a2d02671c2db10dd338654a89c701f5337e0ea861299bb031406b82388df70db431f86fb16562bfc178c1a305250bb617882ed04250b3e0ca82ce99b7205c4328c8a825f01741b78c2c822b045409784449387024c4e149db9396276a49ac1310ac9193629e864d198e24d266cc0af123d335e0c4821299ab0454097816284d7187c135481786f6205c5e3490987a224221f4c23307d1331e1698cc6985b155c6164cd3999e16da58bcb17206d33465448282999f01542298974998f06242ae4cc58a96148a661c681199a0dd2654ce9d06e52f2e5848ca916090bde3238bca85cf122417b41b985ce06e265fc159042513be2778bea997b2fb44778baf04a132ee7b68720996f2e4c3378464870311941c0866f17250ca607683670651327e5f3833b193d32964fd8bec993f062c1064c5f87c2327a509cbaf14251a8647786a090b3027c100435786962162114c22906ad311e4ab8bee9837238c5f6453f98f614fa1c6cfb907192c3e1b08b0e981f07641c64c0b80521a2a40cc8190c490cb60e5832c981322d47ab4bff9b7a15246dd47c987ce1f221c3cbad17fd0dde1bb8386976b27cc5da4c07826a0c025e5cf57159f3db45f0462d91ae2b1a113d01d20564104329822704520d5c62f862d091640ea55ece691ce2195c5e549879f523ef23dcc6910d15119673486eb17262f9445b4311953a119418842e985d20b9c437474991321d2412e47518f7205a43a840958a7602523a6c015001a2b3a367c95b0d9d1cb60b68171130d05060b481408e2f2af446f874c8ae315c4133872c87071c5c1c1429985320e0a38cc7170e310dfe14c8718845308a41bf437784520dda390cc070e412fd66038f9497c3301c7c942fd85fa302a0c7c18f18150dce75b8372978f39346044bb997721b245f54b6987ba2da2029c55700a52f166528bec95f3306c5f14ab393f62fca1a3c34717cd263e5e38bec93032a342ac805d088511a60b484688fc31f845f648f982e223e246dc021003a2602271c25f09c51ed63bf88da866309b4198439b87362be22fec62b0bf902de05c80b683a307445f443bf88da0efa17ac05f05e91d6602f8be10eb10bae02f82ea85f70f0c17d475781362f1237acab3131d06ce0d481b2839307245fa43898dea0e22068c08d01a11cf6607903887d3) (q (ReplayFast.packedGroup 6 0x21ae4f5825908aa2302288cab916b221aa264c26d0d3106a60cc816b02d2192c1ef86f700be1d545f4876101da144426487e8833327343dd8199035222fa657cbad146232bc34c4ba1867a1fb419948bf97c626e45468ab916b22cd45a089eb07be115431583ab0cc51ca60d189a08e173e3c39442f985f222fc3858ba0819f02a4067494b81de252c1994d5184be331a6a7c84703ed052e098814b0b7534a61f3893a9a3f1dfc10143c7808a0f1a679c79519df10dc5f64c4f86961fca621c6af0d711e3602682008efb2fb423a85b0868b1df43c68344905f07044174ac58d56347a2cfcac518ce167a3f8c2d90fe22faa5cac3df17292fee253891d0a7a149c5fd8be285fb0bf4720818f1176386c70c8c4f1c852d3e3158b4e85cb0114172473987b61ce260cc2631885270e4e18be8814b20e405249f193e2306252ac8ef14a91fae0b787ea99c300446704bdf82d633ca484c95717bd05c60b889088ea305b43a84b7b92b634a2409cbad1025185630a8be8899b2d6467742bb8c860aea135c3df04d5089e11384cc8c5b25dc31649e396f62fb236dc3db0db5216e508885a82ef15dc0bb43f38ab2278a070c3f301c1034613180d08e5b283c39644ff89fe3eba6a6c5270ee1352e04b8922946328c45f64d49803a00641274d478046007c1274d4597d616a41664d43874a139c4b74d4194221f5a004ca9716ae002269fc62b09b9241e3578b8d0132241a1a4c437069134f65f48051047a019c0a14d3b8d861adc5314c5b87da2dc205dc35518b500ae086802b0175296e0588a5a9527062c19d8c1f152534e65f68baf0c6534de0c58d368e730e7c39c87749a6f18a413f47678ece2f9a593cb2717d934d630b8064973f2e7c0934b27890212123a5caa9146102f605e8b268d931d2c5f646bb83120ab20c8c6c90d762eb40c88c609a670d4c59e4d318726112266fccdf17d92ca611d80471651246e5f58361123511262238c170891330e6618bec9a5f25b43514d2d875614c22bec6ab074615f232cd03b20e21962196c6f7065934ae0488263054d34a61a7888089ff3ec427c84fe855716a41554d2791c62e3434e4d2597ce256c50b86a6918301142084133874a2304099896e9a470eac3b14d21873e127a45ec05507ad18de5f483670c6d21ce5f3896711791cfe0a2873e8fd721cc3f54d1f812e0aa268ecbe903aa18fc1b089c38a5208ec02a89c296732ae468540478476011c14944dd89ba2ce268dc2f11a33311411a4d17812e13ac251488991122fb22c3c26d11de238c2c38bea9a2b2d240208be69a27190c02e844115312f665578bd89a231b9403584a6859b0b345f54a2597da281c444ca2519922222687c47313f625ba350cbed175e1a8211fc2011156016c11f4b778c2e2dda36dc3bb0db5343604b8c388b5f02c42d747299f521ca44f787310e0608a43828653207e40bc4978a1f0a023ef2685cb591396297a2c4c25f067616220b1c55902c6305c223476b84be073c0c1876a994315642a78a6e955b2ab4109481988a632821c0c38110322e4a42dc8f310b5342629e841687a72fb446e8baf07a51a9629c86a50756129a20ec213074e107207cc9c701f1341e0ca823b172303343c142cf85a60b3a450c061005a04e2233c0bf018e2282230c66317210c4616982d5062211842338212947327ec51c45738c3e006400d8572924f14f41f68923094e025c4934d05889a0ecc6828a9502c53416537853d118108e65f487650426065c11c488b9116226444d84369a0703041f64d0187a2080c21b86e699fb27ec34a4cdb80fe336a04ac76d01291f6e0ca87da992f127c207809d192d33de37285a299e314f42d1473b97d2070431f86148afb062c2be44cda04e4074815873b20821332347cbe90c7e01743474cef86a60a2c21f844198de110226ecccb166d02061cf841f10e901ce040807309b9339e100841f19c322ac50e49239246128266dc09b12462f92669c6f117d238bc71b8cda995b39c44518e8d0fe931c600f8019014e0fb426e4c2d985a04fc043807d094130b6039807b09412fce5f1878b14fe0f325f2c09b00fe1282565c7b1195922de5a48b368a7f154c0768ad689eb090412284f50a7d04f60a2813c8e7b39fc45b41f78e7a40da055c0ab03ed26663438cf08d732fb421b837484af024435c424f9c82390c5f48257049d23465f581950cf921fe5f688ef11a1204e5d78bb917d602c4094474b91de1a62283c4a108e6128424e89b30a0e29b2379c47308d61b42369cbed140e16c2326cbed175a2b2a1abc35717cd00ce5f3834b0065185612280550a5117a637186ef17ed147e19e825f10fd09be1b286f11c6e322c180851f157a39a4375826f17ca1bca165c7c7059502261ef8088822b04b4220408997da02244fd8cbe8113045402e8089157e15d42bb869317d627cc643408997da045402e808913f618fc2f481770c2a2f8c53f869519ce10fc64383b913e518562f4811506ce017461645e997da2fac55c86928b3f06242f485be8aa32fb45c5874a822b225404487c717da27ec31f811517c6338449e86950aae2fac1b0825f13a2288c55c89d30693121c3ca4115822a185c30a86630aa2114c227844d17d6097c1b083488aa32fb455c86928113022431f85510c2e33a22a8c5750c99022644a854b17da) (ReplayFast.packedGroup 6 0xc9c18e831301de0c241d585e70b0a0eac355831d061214ec083888d1aa21e842268a608b0b0bcc04e867b054e230c2c282d505a206341c9856f0c56188435380450f4214cc5fb8d5708050bce4ad89bd0a7a0bca1cdc09d075618a41c98d0916b50bce35589bb078e2fac3d0844d08a6159435d8a60817f03b41d58957004a03bc32e80bf112a269c5f3877f0c520e6c02540bf864602fc1938be9018e19744e980091572255c4718ac70cfe25cc38582f31512125423984371046087c4f94717849a270a179c35505e51c2e53d8d708cbb02fc5f4895711c600941938323061203bc06383ab157213746b6889b11322f9c62184370c5230f4368877307360fb402585c1813a26ca063c6170c7e184a05fc62b12ae0094191831301de0eac1cd804b013a1dfc2b784530b8202fc1c98c3f031a26fc1d5895711c60c7418980ef07da141c4e88b23146629540638b6317d62ee40d1865c8c83281c56540c795160fb449140bf818e02fc11d45c1875618ac5f4832306260c24320877309362d242e046418c5603bc0128957137e0eac2b7831d06120e4c3208b49155e2f3c5f3847317c91906315827e8adf105c29e815c80970f1c025449b81ae031411d439b8a762ac20aec413008a198c3604025804a2f9c1cd8895061203bc18e862b16920574529880a88fb41c4385415d87561b3c5f5889511c623dc47a86ab04fe2eac0c4815d0cf60b5460283930a7a149c2098045146629b45378437100a359a0aec09d0132025c2d183930a7a104c022847c804b0e6c3158323063a0c24012864117d200944df8ab911c61e741cd862b06460c4c07783ab02ba126c1d588e30a7a149c3ff8ac7101221d423981a88937105c2268a8b0eea1b9439c84230add0576077831d064620cc418839b004a255c4df8ab911c61e745f4849b07561c5c3158bf102ba2c340d18beb12fe2c844dd47178c562e6418980f10e2e255c07789bb1136226421b86c88e2f2fac38b88e31136226421b86988e2f2b1c404871717d201c4036892307da06546af47178402086402d877118be1a3429e81a9072629bc239843719b62c7c38b878316ea16aa320cbbd0d56062c04e86e90c820eac69b893f11de171c5a488a517d614f460246419a6e2b74128456f8eca0f5a24dcbe9004a26fc55c88e30f3a0e6c315831d173215bc24d831306462fa4321864112ae238c07780f11ad201c403683ed124535a610088270ee22fac29e87ff1375126e0c0849a8adf15bc54548bd97d2091445e4025804a0e8c2368874804b0c745f48371073620dc41a832306122ee43158bad17522e8c3f18773031622b410383ed004a0804038806f123d0dc60ae837087370e6c0764be58d56062c04b8be50561345e1d5835a8f6b062c35583ab18b2293c3ef439b9ade26fc1938323063a0c2455c83ab0c520e6c44d89491282225444c8d6917d21dcc6218d171136226421b8ab918862fa41d58629187a002441b883501de1ffc29e8a83082e1dc405d839316a61b9459f8071134e1ed45f5815d07da18741004d17977a062c64f809d149e3424452439b86120c9c0778d6f063a002455c8837106a0e6c1358be88737137433f88b1167a274424383530736255c1aa8d7105e50e6e1d58629187a2ef4355818b00da025c2e386750726084c1cd8c5f1a1204b41008d1712291ffe44d8899086e125436887ff0fae269a6b8ca8314ae02ea3dac85b0f6a02745de4d6f864e0c8c5f38d6f11ee23d45198d6c9adf2f9c4ad889501de25344054d6d912a2ae455d8b410c2e0d4c3094c218c2e3084309439d873a0ec24c5c03f131535ae5f68ab9146126fe0778bed01aa2f8c53f89fb01da24f426c8cfd092a0c741898be917a62ae45f5879518fa26fc3d689f307260ee40b144d991ee23d451942dd92e60ada04dcbeb072602a416482dd013621bc2018555084213626b4cbe904d622545f34d6793a609626b2c35316b225d264ec61f07be2e623d3c3a919391cde1d58818812b025435a42278e6e089a20cc6af07560e4210dc1a30336080410d87a704060f4420c4d638a1614f43684d618b76065406b823c947b27ec51e4bdb97ce187c343818b17b5357e5f4876d0475208e1d08874839b07341f588229abb2f9c19d87669ab72fb45548bce99c3191411a403581be00d4670423b97d208ec60b823c9577225426e45219576099429089d309b92aee55d89d1167d148613285211679304e4d68f4b1e6e221208fc11f1826093a6acc76b06e126ee47789ba9aaf2ae42fe4d55941e284421b8265116130c64e889d3186114d6117889517d20d8419944ff8a6a000c27f4d538402345e10f84368d0b068c5b1455b8ab61a12417c61f078a20ba638c6310c7a2fda556cbb9175e204c6388aac976708043438bf0965b2b845f542118482061c10842cd97d602c4166455197da27ec2a84a8d8d6210645d949eb8d5e1a724e6cdbd014a36ea498c55707822a62435cbb706a6185222ac62b0c2e13721c3cb59070d06a629389308333281c54689cd033229dc55c81a880ef01dc16341a98332273422a88c107be14f44dc8a8d16b22d0431581a910d5230655c864b96b22cd222ac16b033205a432589b9151a0f740d2853d139a230459689eb08aa2dda460c53d15ee2d6431589eb08aa0eac20b48bf88d6345a162c2c50585))) (q (ReplayFast.packedGroup 6 0xf5467680ba80db026c2cc80b5031601b41f680cb021a27ca065c0ef0756019429e8a6f1012041a036c89517c6294c077893d0756141c036809d02ce14f4687878514d6080440483e105e5026e5f186cf17d21eb444a8a5312e62fac4ad893d0bce0eac3558abf055a0a9c4c88d2b05ae02740b3853d14f62a0c04d83ab157e139c1f680cb17d20d4c5ac8ccf165202e420f40cb94be10543048064813725bc6878a8b14d61e5426388090136060436c4027822a2f8c077893d075614047c38f370d560364378818f00163f147cd8025157e0c9c191831306122f9c0b280cb031618a473b904700de1f7445687111e962fa4648876d048219cc7398507004e199c04e8097204e1c643b2839320e21c7c1d9822309ee164c391901513de13d47d38be11eda3d5c3238373157a1bd44ab8e7f114a2ebc545892683c7328c11d41b5895e12c454e82c8835b2f8c367895b17d20eac0c8c7ad17c606b453f853d0722064420b41ad8f5a2fac0d6847313f60fb4491809d012e1b1c1c98a80835b1e545388c250ab20ecc22684488323025c1c94163957e06342cc85a1031606245f386cf112a256c5298beb17d2058c03284530a7a15bc209880900c6125411d8685086d058e0b1818d08e627ec21b8b6307da068c0c8892282c71e5461283b3089a105c0b1853d09290646148878280530434014820083030f1c395417d86a6297a0b3ca6f101226f208ac0250d562afc5b7859d0b6614ec01280db157e2dbc3498beb1aa22ee4193831d06260c2408a8599016a1684115841f0aba198c0b3809a822b0c2418e8099054d042e5f3818b041d03fe2f380a1049a1b3c322840317d503060d18a3a81432f9c31480a080e32fa40d182f1047a1914126406f93960302036c07100de01b4491879d1772247a013c5d30ba217542eb8293004e1e94038806f09b502860508be6819700946418abf06460c741848be717b6327c0c5807100da22b415882a7019a1674061c3ed1245009606180e5004a2754191831d06260f7c20f8bed043e0eac471855715722fa402e80ff06a6133414980a30786177c0d1819b17d62ebc3ce8b030216226c44a843717ce032c36a410b89ba18ac56885bc81ff238c10f8b3f14be2cd43158be7113606041b88437061a2df2065c6290619030e07280250196045418480ef063a0c8c01280ed13aa03545f180c317da1aac1d58be70c5234dc5de818b0dd2171c4568aa9012e081c58a875707fe0fdc687896f14d6042c2ac89f3183a2fa40d18d590a2603fa065c9d507be107c0c180ca822b0094072841f0ae22fa207fcbe700ba31dc3b2821d0229032e55d8b490c5609fa061c93d17d9030644588c081431dcc3b683ed007e1f02012c6ab01ca03a4012896b040100964df802501da2fb406083ab01aa032c191831d062603bc18480ff02fa0094076853d061203bc189831d064626fc06a8bed019603041d580ff0aae0e44050844d076611245f440a197da030c5f688e3112a2ae443f8cc30d322fac5dc80b115460b24050807f07360c32061c895012e060c60e82ad0186084c1cd806482fb29b426c8ab910fe1a645f58bb91546066c5f440ff843e22545f18a1108e610dc519874104b2155c02f8c2d18aa03fc29e8191112a0e6c0be41918306307415680c30726197207fc21f142228cc5f184370e82225412c8a07141e256c36386c114de02740d68bc911c61e640f78a9f0ca20baa060c3ab06120c7419180d512d627cc2ab8be717e2068c0c08bed0c521ce45e687dd187a2c342e380c1008a2a9c58a80ff036a356c5c68473197a09440c88bea836b2f245278991082e084c2478813025a133458340ff863a03bc184893f11c609c4527809d1a121b1a065cbed01da03545f180e501d226fc191831d0612272c21c83ab157228fc0658be701fe032c5f383bf01da2fb455c8a3f06462d6418483ab01aa2f8c4e580e501d20c74077853d0a1a29bc29b8ad9141e09744608b41036a0ee43b741b593e62ecc10f8b0d179a068c21b8ad11496278458240ff8fbe019407f8be707562c340c08bf10fba171c0608d11029211cc5e78a9281ff0804236876f0c3a1b9425b83ed095a078c60d8aad030e0c3412840cb877e00940768bed157228fc193832316b20c244df85e7075603545f189cb08720394074831d062603bc4ed8b390b7a171457880cb01fe0eac5f68ab9147e276c0c185bc81ff0804000846d07621dbc1e180ff13b616f40c685c517c6256c44a8bed1572272c4778baf151e18cc25585cd0ea21d0410a822119e206d207fccf70a7a14cc6508beb01622fa407f81a304622bfc09c8b5f155903fe5f48beb0cfa1e0c35b8cdb18e2084c07f835e877f2fb455c8a3f07560394074832706460c741df89f30e72276c59c85c50b962bc239ccbe717e206745f446bb8516110a32ec3ab082e2ddc69f458595ce349220ac62b0c2e2cf20bec3ab082e242c1c9887302fa2fc406285c687372ae42fe828b04660f5c1c9821300c610520f1c1e30cea06242e34025804a2fb2064c195019100960128be3137e2dba05fc53b00821d72012c31d0612009405f839b128222545f48be70fe62ef404e87b30a7a1ed21cdc0bf004a041c05f86ab004a0c8c18e80ef06121fcc5de818b013a025c1d5862907362424025410797ce1b3c5f5895b0d56) (q (ReplayFast.packedGroup 6 0x1cf2341c05d015519ae5a2867e8c4b26c4341866b0c4919ee3d58bb288eb017464341e98042006419e85650126097c33d417182e611d40b841b1836207a242ccbed0512102a067c2d509d6033a27dc099156d01a615988588093012403484fa90b70184481483d8a76348a2cbcbe900ba190c2cb4833840200dc673449791e6125a298c0910a61208e1ef81d5018d204e00a80131265202e02e848c8fff2f8c3de89168b3b2fb42ce8ccd14551fde35783d307a22fb20cfc7ef033e08023f9c6f7148d1f0624086988f6b1bdc421459b907a166a252c5fd1731057e04e808d0799055624f84a502aa057a3d9cbe900ba26823d1c53d0a4e2f5a3b9cd1905251dbe7a586730e3d1d5e1d38212822f0d4c5ac828b0a5210fc5f48443022e1d9235dc5fd0d751d464e58af483c307841024351837a0d4238ec1bd0855085e10b8e2f0e39095637b82548e732ae460f471d9c82163a38dc47309ce2dc226fc47309d6137a37ac3651b1e051236cc96712b639a475486d5995a323234ac6f7194a1a52164cbe9037a0b2227acbe30f7a13d235ac54b14451a3e0e08928832305b40b481908d0b2a54457462f975e237455c883f0c5d0d1650883448c3b1abc65e45ff8032008453045d787da352c10945d5997a2faa064c0c917d5174e1648be8821f0ee40878b7085630ac45f345d197d2341c5f545cd87be333a2e5cbb90be23e1a2e2c9b7130916b65f387410b5916c6314889517cd168638d871d0e023d5a2ccc05d0c7e10fa180c365060105160a280a70285165e5f481a111d5163e71b8c8a8b17163c81b455f98762faa2aec13506ca369c3d88d908aab274c23445459552193228ec6ab198d143e1f589828a0f2e3455482d6891f0084011848e8613008c00e830889eb217c5f144cb97c616ac26544db96b230a2256c53b095913662a7899689af2c0c6658b0089833a2c75042ef8d060bba258c9d5173108e631b8238895b2e2c5ee44ab88e6263a08fc8cd023d12562358c5a891f152c04d447b84ba00a220ac94911ee23d4014440194fe1e2c3fb43f7836a026a1dfc9d5139624c21d2c95714aa0e6e3bf885a873323bc34e43718d5e026424f435f93f627b2191c55709990c765a4847a86272e64630430d8d5e29cc26086cc80e70fb4109807312450c261f683a518fd0bce6a18c2485e30d4c31f849885bb253c16e42eb87721dd216bcbb90d390b260ca82410475059629d83db02c90ac601f82450d690a9e6578bec85232a845f5423184622fa2138c95b04b322545f7419d97d201745f4819d0463190c149422b83361e8a10ec68f13e5083e55f85ff17a1078e4f489c1134506d6011801f17ce06143b28c58835b31641228be68323097406541818c562d243c44167819a08ea0b2c62b1a2a103a0b1cb4712be2a0c5c286a282c32fb447a864c822b2fb447b86d2821b2cd41a98292820f29bc6608a6c8207272c51983af146d03fe1a98a48804b00945f64027889a114c530402581ca009c50380250b61009e01380e4805316044604027804e2fb4012c8f711ea25240128abf01d21a1c0658a330aae00a206cc1891555032e5ac8cb481830eac32d40b58a96318a04dc3dd1a6101c65dc8a72804f03b40128abf064e0c8c18e831301de0c2401380d501d203943438bed0136225459c8557005227444e980b513a627444ea8bed1672155c44a8be312b6253455f810f020604242668499082a2d2406089d50aae2fb44678b7117721b0c3ca8cf314e616cc52b8c970bce13ac2ab8be900ba11241268071151a1002060cbeb0d2632f443f8d390d5e295c5f4883f192e01742248c2d080102d64f9821f017234e421b83988137009c0128abf0626026c5f580b1016a226444d8cf3017a27cc0878109119d02d6013809b17d602c45f380e9004a03945f68687157e0c8c18e8313061201b42ab802913a618a45a180c10c522fac0588abf021e040c0848b7109ae13345dc8a73167a094456e83ed16f202d2060c9d113e6087c1a480bc816b061c2dd402981ca0c8c189855f06a60a2c014409b81d200940728bed0d0e2afc191831306122ebc3498cbd10fe2a2c3578a11141e0974036855717d2017404d805d0aae2f9c4ea8a3317be18a41d58c55031a22b43b98c2d0425026e2af835300530a4c05c89f30052042421f406d93962302013cbed004a2afc191831d062603bc18486ab022a2f8c01389d5139627444e9816300da114c04d8abf0bfe18a43158be709320d4c6678be8813722b44ad8be900aa333c28783530c0612645a48b4b168a0eac22980190ade104c2dd88310a3a018c48681e280db03bc189831d064600943558be302c62afc193830900da17fc2c585970c52189c310862b17ce1264367835317d22fac3d6840301362fac01083b30ef631242a281b48137084c2b285b713221e0c0608cf280db03bc189831d064600943558be302c62afc1938309035a2f9c106806d12ae24241568991149e0eac10983b302c22fa422485550a8a179c531406d957e1aac5f483ab032226ec44c8d38804f04545f186ab004a2afc1938323063a0c4c0778309004e1b3c44a8a5317d21eb4036889517c6294c4b98be90d9e2fac07783ab0012009455f832706460c4c184809b09d6139c07f8d1d02fa270a04dcbe3127a1aac283809d02ce14f453d8a831a1e) (ReplayFast.packedGroup 6 0x18fc02d8a1d04661c5c14982170346100c03f87d70ffa1e6203fcbed11c62eec2ce83d1090a1e5451d80f900fe25d2201c02517d2003c006883317cd087607b8bed001e08640068601062a31340128a11086e0f445f4863f00b60a4c0d18a3b10662f9a10bcbe3008a0f1c2e0859a80b3016415f407f87260eac20480a9072201fc16340f7804a03dc5f1833d16ca2fa20edc44d042d03de12f80250c02095c07b83f513322fa207bc601004a097c12b81db0d560fc43de8bed17d2087431f83611332016c50e8ae111ae1ea4201804f01ee08cc0228be7067e1b3c04482a108e626b44ba844d10de1adc61242a18186249c1504257815e11c412b48eb90de104a1f8c3f10c021bdc2bb8b6887e3185c5f483f10c7e33a2027c1dd009d087610e8474875318a449b41eb8eca07ac1d481490b751f46397837504da1f42441cbeb01621f44628888291c3160452f436586ca2f1c717830091af22ac19e87a88ee71dcc5f448bb912a227c5f448b5807a1e8238bc71717d11f065d787c0915f329c5a686f111470b642e148a197d201741b382328ec714ac3b1401d8a9600741d984948e2f13ac27387168d3b0d54263869c911731a4432866890eb0dbc4704817837a2c3a40ac3530c7e2cf2409c245048202d23d9cbe906ce1eca405c02506691fd632b88a28fd70c0463442bd80ba0af22e1ce7d18d116fe2e18c670b7d1c3e5f58e7f05b23a1c6544135826a2f1c7178c0682171c3c08542598016195c38888a304b1040e4ea81028f872eb455647b59ede2f823adcf6f17e91c867b787208eab3db45fa4647916a3d622d0c6470b410dce74f83728de33a7c62542fd85fa39d20c7c18f1ce9195e0c78e768017063c005437986f2195a334c3790cd10dee1bc8e7286cb0d941bd419f86ca1bc209ac13506f501a63488068810326540cf4015802a0202063c3df018d137e50384de8e9f0fc43da474b93f630ba347c68f17d11cfe4058be88e37281c38d47138e962fb22ffc01f0bfd0d163e183448a8b15145f647099a4e2fb21b8cb8b06e110665c784188ab71cfc5f1436b86d6156a1f0c26d129500d61f080348deb28f45f6417382e61faa36ac8f117bd1a864578bec8b07039c2c1417182da05c21f5cb0b17d900c607483eb03ba00c2241c4831025125e50184968b37166c5f1430987660c222aecb4b150634ba28cc79711da1d3a115c2610455132655f84c889832aa4350429995520f4a085c71102150966646829882171b5414c40d184b2386c45d818f0dea096470d88bb031e146438c870901a2096428c837f0e32042c7548bed1c3622ec0c78be717d209cc73b855d0982097c3ad47099cd239d41398cac8deb1c4c38c88a31c3622ec0c782731ced042e0858ea88983386c45d818f17ce09cc2608c81026a1bd44458da682172f9c1a083250215146612c8e1b1176063c139890284b3096471782fc84b3002c3aa80d10e1239a412c837f1d522fb428c88d719862fb45c78b6e8e131c4c38c81251cee2fb4669813506ca369c3848d908eab39d4388837f0e323aa4656812517da1d543678da7026a334a337c9cf0cdd1d566c8836519a51c265598b6e8deb04d41b28da70c5a364228cc9fb08e620f2260ce771ce6199a12cc33d1cd20344481887504be096406a8be90e3a386440b813506ca369c6c884c10a3119be3aa84688a3314ec38444c195662fb212ccbc31b4e04d4669412597d639fc16c84c081a3034437a88bb031e228409280d10dea22ec0c7800b04b2034428c8be71786034401286f51176063c6d38135102e240c38c87f51cfa11d45f442599cd239d43888719195a205c09a83651b4e36445f686cf04e504965f58e7f0e260b6438c8ea11d1639d473b8e69102e09cc5f688e306ca36444ab81351b4e2fa47178e371916351c12c881d1042155409289d507ba0f6c3118d531311049602e8beb06c60cf401281248abb2fac73e866f0981147e46b816f111e219c5ef451981a21bd445d818f0a3204d46d3897706ca36442ae88d7067a311c3cc8bb70215146640b89031cee1c643338c811ce5085e1d3866281a31bd445d818f00162284754837f120621d43898711102e39d4734833d04be035447580d10e3a2fa2068c81517d2085c0e7851f1212146453280d107720802484c55d026a01740e783651b22369c48489d317ce18bc5f649098c46080448480fb14de262429e8473013234b2484c3b90e1920561ed8be90c4622aa37ac6f5102a386237ac6f517d11c4e73f8beb00160b6438948158c5231bc020853b1029240e0058e770e2108463148210915f2ae443f46f58dea1bc40c788af17d639f443a871919a61fd673b8e8b0fe922be4578e1b0dea1bc40c7800b19a639dc3888719195a228c7348bc3025d22be37a86f1031e002c754837f0e22334c73b42eb88da0baa37ac8af026a03541b28d911b4e38641a08e1b17da2fa4717836700ba0bf447586cf17d60b24092c53b0132155c37a8c55024923ae754837f01aa21d41b186d6915f38640de8be8914b23d427848a187c2003401a8be890eb39f45f5800b0e261c443378e691ce91cf635789e284a32ee4128420591422cec10240498092084a375c6eb0e79160e23c8582870f15ec415838685170a2c1a98be9046a311407f487397d20db40d18d1a90bf088463d473d996e))))) (q (q (q (ReplayFast.packedGroup 6 0xfb40a989d5146602fc3bf8d410ff6012a0a9c6d114d62fec29e89b3100a11c4236809d02a620cc20d819b0ee50efe639870e86db237c44c8c46864f251400a42f591321df2173c5dd0bb21dca172cc0d0eb50afe44a8ce4848f272c21c4243949a1982059cab90f7a0c9444a8beb043e066c282810d01663504519421793aa107c0cd810c82233cfc08841f596b223820f7c5d90bba0a4a0d3cc730d6d05ee6398ca682a701041e3414d83860704460413993f630ba09bc0a702a604e2088c647042d0056088801517ce017c1b681a7103a1ef401289d1057e0af45f580b311b235045f64111802a2f9c3de836d00be05345f68895026e00941d5817b12f625cc401881b09ba2ae41ea862b14be1f8c1a98a7b0de629bc29383dd0a96285c207852309660c9437786e30222221c12683d682f7255c00a8be717da04dc01287bd112a0db402f812b09ba2ae41ea8b4b168a297c2ab82bf057a0d4c0fa832317d602b42a483b9076625c431788ab07d22fe40bd8a7b0d8104de09b8977001a2faa09bcbed0f7a075400a895717ce22540a6836d00be00941d5861715720f541218473026e2ae444a8a8314f607bc012836d0b5d07be5f5897112f233fa09bcca10ff204dc5f580ad0c5e32f410c8a150d5e1a1c0f742438d4209043fc8bea83df017c1b6812b0f7a255c1218aa517d607bc28f843702f6020c27383ed077a0564360424382561fe465081ef08ce35820f7c53d094e0fb45e081ee848315642a7898883df216c395407f810a01fa0e8c3e70a4e1d820d5c4af097604da0a6c7bd14fe053440d8a7713f62fb20a6c7bd14fe1e2c1b6805f19422fb4012812b026e053422b817b10b1061e5ac899a802b00542ce414d94fe1ef44ab814d0ffd00563de836d00be00542398187035606a429e85090ab2206c56c8c550eca009446a41ab802a11cc1b68bed15721a845458beb03562ee405882c4830f00545f6847108da06fc239846b0f7a0db44ab805f07ae08f41a981ab0a7606a429e881b15b229b40d381870eb2194455c86d3153e0b940f786c0835711cc23586a117d6066c2018771035627544c441ab8ab2206c0588c0a802b0054293848900be06ac0e889cb13aa0db44bb855718aa1d9401288d483a32fb400a85390a6612243b68beb1a762ae43268910835706ac00a84890a7a1ef4537881b17da1ef453785590e120c8c1d98765004a17520d5cbed0c3e00546328489048214f43de805f001a2fac4bb81ab13aa069c1df82e705ea2eec50887f6835700345f58977002a14ec29c8c6509121db4123853d0f7a0db4536853703a2090c21b87f70a3e06ac04142e7834e277417189d904d728441e841ab83560b9a121c7bd12ae017c0bd83270d82020c376812b0d3e056a0e8c7bd002a14f44bb8ca1091231141b6805f04d6005429e85370f7a29b4537853918ca14cc244876d048627944f081d10c7231c41e8817b0d3e020a0e8c05f10e61ef429e8a6f13ca3284083836d08ee07442b5848d0c7509ae4c683df0d1e09ac1dc8541017227cc2eac0a715ad0f465d7843707a23002246c0ad105d0bd62ab82f48913005429d85270a7a1ef41b6895700be2fb40de83d70a2e08f41a981a309120db402f818689131c2455c847713a2069c17286c10d8e200c3bf825d14661ac401288fd057e175223bc5270f7a14f402f87a313962f5465089e108ee1f5a17acb9918aa30b410942e58356123417a848905c91c2655c8a6d166a266c0d284368c272fb455487088bb70f14309449987862632246c8b909310ce619c8b8285cf0b9c17243c18782155c68942b18c5617f42ed897484af0ac468141878382123200ac947002a2fb455f81bd06da017c0c3870917722ebc5f5868d1a86097c2db88bd030220520c3c1bd0c520eac4b7873707da061c346849b17d616ec35783d2802b2fb40128ab91a6e2e341e98beb04be095c115801510651ff605987e88faf00943f447b5834631b22b4cbb90ad216da3d5cc3d0a122062305cabf176e182c59a403397ce08043d580328f53185c31585b1166d1e3e4fd8b7c80932354024440197d639fc16c8c94829b05342004717908e13f442781f68e0319cc56746b79d0e1a6e16c8b4c8107129c48e84a117c6027429e89570d8d01de04180768ce326c4127450993aa14f42848a6c80eb091402a80748cab0d9c56045c1815a19c21c5cf410ca90e1617684be844f0e2c1c2902f044d106629d8418880711c4598426384c61b7a1fac64311410fc65ab869a86671e3c5f6409f81ca09a404f432f86663134197436b8d860daa1eccbe70382187c3c441d99f3607621dac213072614bc45a42a184021e940c1827e846b31ec399870304521c14329903f205e409c2bd8213076a312210ec2d51a19085e56787b501f31c047a9402d80c600b411a40f7945a3e1a03fc0350401013e058828e802702744de400d801a009423a8be8801b003407b831f004a013c00680130c0226645f4404f84ae0fba006c0f717da00345f183f107ea0c7c03f8025009e0c2c35580d914c20ecc07c82170e1a28e462683d9008a1f1c30b8027108a32244ba82a10a7a2b6210bc63f17d103e602d8be8801b2fa4006803480ff003403f803517d101fe5f1895701ee2fb4471821d17760fc401283f504321f1c300831f062a313437086ed17d2) (q (ReplayFast.packedGroup 6 0xd4c206809d005a0f1c10d8837141e02ea009c1590a7614f4009811303620e4c2038409032a1e0c16d82df019a338447541b19aca0ac459e856f16960f520acc07917ce0014471802508ea06bc1d58035112a073c0e98403060a0c942f3831900e62ae41b0823b02b208e41c981950f060b6c16f80cd19c221ba0acc02508ea06bc1d58531083d044e4ea841f14de1b7c4048b6a80c707c45f1403591c608b43de800500f22f9c44a802508ea0b74623897b035e2ae433581ed00c600d402e40b387562ae45f3865d0f42105c4e8870b008a18ac353845d10ce347a038cc17089a109c21184510726270c5b885d104960c7c17f85e7173d00d603c8be7000a2254471802508ea18b41d58ab90cd6311c4bd84890aaa0b743de895506c201c403c8be7000a2254471802508ea18b41d58ab906c2021401a82170362056423987950a760eac44a88e30f7a25541b0847308da31d42018bbb0fde127405981130ad9056629d880102b101c6038807917ce2ae4471800506c222544ea8217021a02bc0d1819507fa0fb4679891e80e3095c29e801302b20ac46b2856f167a20dc5a5869c80272ae4471801f015209440388b8907aa004c0614257875608ec0ac823884771b9403880a884730ac420b40a9815213ac48f41ed88e612bc11c83550e162a2453841b18562198a0acc4510726065411984bb047619142128421063e0bfc1258b710bce049a031c07917ce001444a822d004a11d455c84890aaa0d8402a8063010a14ec0f64063912a114c55c88e3004a311c3de83ab00c614f42ab80b11042050c69e815914de29c40d181b11379018e44a825713aa2cd43d48353081a018c2944257856201920d8c3fd036108b65f181f1800a01e45f3812f035e2dba0f6c055007a114c10b82b1082106be44a88e312aa0adc4bd82dd0f8e2e3c55c866b1052125423b8ba31512131c3f186a280f306f40d7800506c201e4235854b11c6174c63083ed1772094455c85b30d5e345a0d7c005035e2ae411a41af83da06ba03cc1af12ae238c0028361037a08b401284750ba62ae411a83ed188e25ec3de840f0b3a0eac03c8bb905ae1b140388a8b1712128425386a5013a14f42998d3b079a08ec1ea81a316a619fc0f88b0680f301bc0d78005045a009423a862d037a2ae411a83610ba601e40d788e3000a0d840de822d004a11d42e98ab9046a0fb4623897b05ba275459a8b530472318448f8435015e085a03cc55707da16d4238846d1066066c13a807905860e4c2628448847312bc3798a7b06a908d630a83530bfa12c459a422d835e238c0028361037a3f142078d8f033e002c280824900de3d2c8238f9b1132225444d8e1b04e638bc2e984371e6e0c0432b867318e61c4433387190e3e2ae467981ed07da41c465f8d5b0d423e1c80a83bf09ee0eac4428723159e27bc7d38fbd143e24bc11a80a9123e11c4236802518fa20ca0f6c899113610dc3de803f08a61cdc1d585b10a12104a0d7c40f17c503061d9848e80df08b455c88e3035e01bc5c782d680df07b403788e3037a152c00283610ba60f4455c81af00e218a4060422d96722f9a060cb99018106be0f6806f037a00141b085d3016a01540d780b083db00140128474835f2174409843d07ad04e612f856681071d046b3400597d60014039c07315722f0c02e848d10fd01ce5f18baf02722ae4471879d1786155c02e8a8b107e1ef401287fd15ae35041d58a3314be133425b8bfb01061d0421b400595722fac2498005074a283c43f400597d62ebc47184930f7a00942ab805d0ffa08b41b388d50fd219545f3800511c606f455c8baf151608e2002c1bd157204e454589570f3a103c03983ab099e06ac26684a7124614f404e83cd035e212c10a80050f6a07b2039c3670aae2f9c31483ab00e6191431a82e717ce357c19c825685cf1384041842d08420b9a039c5570c6e22841f6892b00e50b9e0228936847301741b382e70c860edc2ab8b55047112be239837489272f8c5f3834100821da2244c15317c6124c0718489064a073c0e982b307ba14bc6624489895e22542448be309262f0c5f5836100be12cc1ee854b10860c7c0368c5509761306295846b10020ed225dcbeb032a2e4411e44b391c61672257c4af092502565f38041012912be5f18be7008214bc1ee875c8927124c24487c711c61e6444a82dd103625ec55c866b092a2dbc5f1449593f611dc538449397ce103c5f142dd91c60b72246cab908e6238c4fd8a110aae04bc5f58367175e20fc4908a3314be1e741d584cd096e2472244c8e30912283c508825d002a2f8c4fd8b6e802b0054623448982a62f8c2448ab910fd12260978bea88c7006400d846288ef2e3c3c78ba30791119e79b811088af13045f6444197da2ebc30941d983b2271220dc55908821c32207c0410a760eac05f8c6f177d0fa63f7819b0cf50f565f68837106a1a721e8c4310876185424a436da06e162c63d858d0dc90c9e1b787f8834f39fc0d38bea8547252459a415397da054c19388e30b3a149c4ab87bd129a075c1ee802508d633141d5830b112a028424982a3094d0cd61b08025066906963ed821282a70c9c1b68bed11c62ae4623859d034a10dc35c86a10d5e2fac19388e304e22f9c4ab87bd188e075c02f83610d1a00942d8836d034a10dc1d587ab08ea) (ReplayFast.packedGroup 6 0x5e460487010f0211f21b9cda706e508860b788f10909085629382ba82eb0eac81b9039070217ec58d8b1d02ea08542d58221072615ba20bc82b0d5611643d38cd688172f9c19d8bda87eb217c1c0437382f2102a0b5c37302d60fd2209c9fb165e050443e8288881f22bc407440b8ce61be2203cb8118450ff619f886e87eb1e6c4f843f192261b4a1b9cbb10f3627c4478837287a317ec1e6c5f90bad02ce07680b2878f2c941d98566877f1aac3bb437b8df239a430d84fd1a920dea1dbc67319750dde80a9027143e2e5c1c7873504720ddc1168653103e406c28089d686e7125c61541799cd2363c1808c6902f22f8a177cca911460dca158cf91056107765dc85b281e71bdc0ee80f3097d01be03782ee874b0d8c0768a5a86bf03bc619835f197224f21c0d03714ea164416a8ac483eb2f9c16b8d3682f30e040bc81f4819340fc06441d188d61bdc0e8437b98d21fc45c943798c2e0eac2c2435595ca1b9a18cc9f3097d0b5e5f386170d5621143a68686857711e4298420f940e26aa0face6917260bbc375402b881e00aa073c4f700fd032612b8658802709141b3801280ff3e6c28082ba80572dbc03f8abf17ce2fb416b802b041e2fac1b0837b04da23a4473837903ea04bc15389fb18620c6442a83eb14be2ee41a98af30756333c1d28beb06c211ac42180b501521b8c37781950ba22de4064878303ae039c1aa43a58da228a436588410176288a1bdc07f157e102c5b743798c0e2ad2107cb8f11ba2ebc3c7402b96de01fc55f8be717da2754304837917d60d84042802b025e102c4fd83dd10aa1b4452f88e911ce0fac514835315e61b2c1d5841f18de2a6c13288410172083c576840d0087010c6b3437980fe2fb45b78b8f157e0f4a073c5950d3e039c20b4355841e16ea1a2c8b7112e2fb45c688b711221ae203fcb6f17da1d2c5f581530ed601fa1a0c6f714bd06761b3819c86733cfc039807904e90a9e5f68a0715720a9a15dc723057509ce11c8272864b08b41144319954e21c45ce8b490e2a26745748a5f13f22bbc36542798c8a09e209ec36702790c564be8a9707e1047608e89e7120109e61b48278861b035421542c5858a0d92182d0470ca50bfe4e5864a85d707540eb84dc85cf31a4338888a85bf29f44b489f685bb28cc38a42db969218ac67b42bb93de0aea11ec36f048a01445ac860b04790b5e0028bed11c61b4a165c50105631c944c3837d056109ce1398228858b21942c742bd878a33da01ec03d08a6103215dc7e705610ade39a82570916409a128d01b04a10ac63988a1f04722e5c114903f04e509d64f78a1f0e622e5c11c903f06ee09ce329822c844b3ee41124257925e1cca128c92f2061092e7d48fbe84773e9c393400b80161c4211cd0710e0508d68388706845b41c4382421b93522fa20f9c73b046907ae0f981ea842f171410141f197720c32007c00f182907b63e08bec80c718bc5f640118022018a0e6ca9508350076011801c83630fd45f441af858a2faa04ac09506f106ae474834482a70f6c17540bf82de1b5204ac36506f5023e028823c8107353c4248716802b357c66c4005800a00546418083011e021434383ab0a1d023e5f6809517d6147c0418015000a2afc1e9887f086e0864343808f0831020e002800d17c62fac5f6809502a61ef40414095802a00140d58095010a2f9c2bb80be812b2f9c0d5834117da238c2ce8005002a2afc0ea8beb07a62ebc3578a8b190602520d5c1ab17d6003400241ab97c62fb400a8abf10fe283c1d28015000a15dc2ba8be7004a0d9c0d5414580ae073200ac005001a2fac2208005001a005207cc63d06d500560028823035e2fb45f5851f11c607b418a8145004a001400a89d503aa155c09e89cb0a81005600a81af17da2fac00281b1028a00941858baf11c603e429d83ab0c2e183455c89eb0b4507b63e687cf11a612120d8cbeb0a3e2ebc4aa88e312ee0b2c4498437090a1a0428c879711f613ba00acbed035e00545f5414597d62f8c0d78bed0f7a005647188950029020e44a80830c5d00563178015010504f62ab805d028903e609e80f90ab506be69b8be683570af4056883282cf02b415e41599b4e38bc60340bf878a02fa089cceb110503ee35585d681f314f465040e799c60e4a002c00517d901e67cd8078819b15ec15d40bb8ab2152c07d40b38a960f7457540798e8a01c47d340739f36140439140718eaa03e43ad406f9b7a21446dd40638162153c3dc405381ce170201ac3ed00a206aa016ce2f0601004e0288516800b004c002806f00f22f9c4aa8895157219ac1ee8073005a00d42358be306c2152c24488e3004a311c23a8aeb064a25ec4b985270756155412b80b3047601c201acab911c62e3c3c78ba917c622544aa80250f7a311c4fd8bf30aba11d44b98837017500b603983dd06c2030425984c11086065418f832502ce1e0a009c05d00c601e45f3800511c625540128475035e0eac01a8895039e074c2018305064a179c18c82b712f61f1c0398ab90cd60d84009807917ce00144718955004a11d424480630aaa0eac01a8895039e074c2018319056e1f1c55c836108a600b429d853d02260ac42b78052805b114c1d58403112a238c4aa802508ea0adc4bd82dd0f8e2ae43358361047227541ed841f166a17ac3d4807f0dbe))) (q (ReplayFast.packedGroup 6 0x67c734818f003604947548c8d17d60b6473f8da71c3204d47388e87169a30240248be71e6e3cfc4078071084a0e0c3b783b71f8a411c5f4836f00ba409c80a8be31f0e3e3c165903720722c6c2fc811f139a094c2008c930dfe10841258f9b00e6076450f85010dfa27bc113404997d2075400d8be90aae18fc1ef8beb00ba1354642845304be185c1b783ab0d5633e45308049060e03940748af081570ecc38d406793e602aa00dcbe90036155c0de8be906ce2fa400d80670c522f4c1d588ef0d422ae45d78a8b197a1abc0c585bb1a6e031c02e83df0c7e327467a8086818f0eac55c86290316017419d81c90e9a30b44c58a11141e126c12e80870206107c05c810c812b353415d40878aae01ee62a85d680cf2fa400d818b0c5206f419d898b03920d9c02e808717d2006c55c818b0c5206f419d898b00ba2f8c07780ed0d5601f41d585bb0aae019c0108c2d08e62a4a033cbe90036062c31481bd0676262c55c86ab17c603bc076807d075616ec4158c7b1f0e019c8238fc50ce63aa41248baf1b4e409c7a590151b1e067c734818f012a2f8c5f4801b01de03b40c58629037a0cec4c5807d00ce411c7e286731d5209247a58e691b1e067c06380e5157206f41b386d300f6244c20f8a5f051602e469b40c79e6e01ba04ace1b0fba1da409a876503d639c4656810b025a052c646871f099a112427b8b0707fe343c7178699120a05e2043c71d0d56155c13482670fda235420f83a1075e126c2dd407d986e24f2037c42506fe1c7c63d9027202a063c7c384f700fe2b3c4428c8d195a38bc2c7406781ca062c31481bd0676262c0e480c70c0e1aac18d84350b7a26443ab401b8aae2fa45d78be700360094717836711de1aac70c815900ba04ec46a806707be07542a04067a08e2ae45e986a10da62a2c0b384751cfa01bc4ea83db14be22ac03384cc80df3e6c2808f870ce63d2c6c7819f1cd2063c6d38135195a109479b87190e3e13dc3918e711d0e0eac5f4805d204e405462a824f05ce0bbc0378885101e3cfc03c8f8f06fa3e8c1c68b970e6a09cc11c901b0452275c1168fc50ca6299c293903f0f5201941b685a28037155c5f48ab906ce2f9c02e807d09e623540438095003627541ed8a5f099a019c0b388aa80372fa41b3805d00fa23540438ab90d56006c1818317045e059c45583a10772112421f83930bfa19da00dcbe906ce017403e88d5010e025482384f31b1e40548138e190ce63d2c0cf8e69031e369c09a8ea902161c7c6568c8d1ce22f9c00d8ab90da6244c0be823280373e6c23a8c55087a39f4127801b14323a1c63d8b4d18120edc79b880f1e7e01cc03c837d0e6208e4114822d0ca640fc5cb8c0f1c5e0dca033c35311420f5c03383b3042502561ef860f0a81021e5f4807d06ce12fc0e7808702ce107a043cbe717d20d9c03e84bf105a363c70c8ea9010e2bac7e240878ce63d2c0cf8e69031e369c09a810b0e3e32b46468ab91e6e221465d904700ba0d9c46a8ad7202a021c55c86d31226297c26984cc810f04fc0b38a5f11560ee4266407d9b1e40545f48e1915721aac3398f4b033e39a40c78da7026a3aa4085871f195a32341b38be7175e01745f180ef01da0394074807d06420c1c18d81e3010e0f7c26a8687086a0e4a043cf37110a32ec04389d5083e297c49e821f0306133407f8ab7055a0f0c0d180b907560a5426b85bf0c562c6c58c890d09ba355428d88970d2e29b417c8b26810f03b47e2836700ba01ec137407d81da3f1407480e517c6363c80a8be91c322ae435586731e96067c734818f1b4e04d4754810b0e3e32b46468be7175e017406390471e6e221465d807d039e22ac20f83a1010e039445580ed01de2ae43698a07122629b442b8a5f127a14f42668109020a0b6a043c3b9099a297c61b8913027e2a2c616407d97c62f9c55c8be901de03b407280e9018e1aac1b38baf00fa275420f8a5f127a087c0c184cd01fe0f0c0d180b909ae16fc13f8b1b163218ac26e8d55112e1a5c53682f90c6501f63398f4b1b1e067c734818f1b4e386409a8ea902161c7c6568c8d17c62f9c55c901517d2409c07780ed01ca03a40638f37110a32ec8238fc50d560d9c5d7805d00f63e6c137801909f226c444e8137014e1c8c04a89a3169a01f40438f3f101e26cc19c80790c360ddc3a18fa30d823e3c19885b31f0d0be654182f90e5909be8238ab9027e297c1a98232827f2ae43398baf204e30dc48989d31f0e1a6421b8acf10f201fc137845318f501ee07680ef15721aac1b3805d0da6281c489810714be26241a989810466228404b89b3178201ec09f40c783aa1a1c063443d95722ebc1c9821304de019c63c4435831219d42df416786ce03940b3426f9aca31ac224423384660e4c221405981d20162037cda71b1e2f8c659806f04dd10b64fa8a3085770eac2938d3705761a1a213ca930b7507de5f184fd15f225944b681f6856339a4457880f0eaa100464982b085132b2414487bb09e110960c7800a88471aac1d5893b12162a944c9420d869e256c106437b88c60dea210cf87202a0b2c81c8b1d0bf613fc39289ef083740544c386ff143e275c20ccb97203609ce39a881f04e50e0628086ab071a2e5c39a8239045208b4329903f14ea142c45f41799cfa2fac6c783011f0e3d2c6d38e69115e) (q (ReplayFast.packedGroup 6 0x2fac16c8be70ce6409c7a5901501ea03245f4802317d60d8412f8d8f1c322fb45f1801b0f62409c3208a41140e2a44369853d13aa1d1c75480d681933e6c280872313de3cdc4428acf0fce287c5cb8105202a2e5c12f86ab07563f1416c83df0c2e18fc00686ed0c0e333c7548bab169a203c140901b2056032481c85c918f617dc04b85ff143614cc1c84105a08e09cc03f901b206e40e414085f91636203c08f8cb318d238bc18040f59b1e067c734818f1c320d9465684251ce2008c38783830ede3e1c27b8fc51cfe3a1c5f582d917ce19cc8138f4b202a03d47cd85010e463cdc4428acf0fce0414754800d208e09d41bb903720723e8c2fc8b1b1f1e047c4078cb318d238bc1804105a02a409c7e280f50a023e6c3398f871e9639a46c78e1906ca39c40cf818f195a008c3878f37110a2b3c3f38a1f172e10941c1876f09ee1c8c4f78beb04be2fa45f1801b0f6239fc74382d917ce2d340a5880f1f1e0a047d1901b06ee40ac82380c90c2e208c5bd817481eb2fa40118beb06c2097c6c78e1917da2f8c00d87b1204e19045208a0715221b4c29e89d50e8e3aa406bcf871cd20d947388e7f1d0e2fac16c8b4d101e3e3c3398f4b033e063c656870f1e6e2214567842507061dbc27b86ab07563f1480a85010f5a0e44392809713de0e4c5bb90470596106c63d8e2f06020412011c01b17ce2fa40118be317da0c543d880d714fe30dc4fd8ab9175e2f1420386970d9e095452f8b53107628bc4de40d780462fa40608be300362fb45f386cf1d5239a46c78e1906ca39c41d58075049e035c4578e2f0601035e00d802317c62fb45f380d7062a1ec435588a9013a0eac1ad84ed1f3614043398f4b1b1e067c734818f1c320d943678ea902161c7c7c384f70e4632b46468ab9204e405423387e706fa203c7c78fa301661bdc823838110621e4c35f89bd125a249453d8a8314ba2fe45a9834081af2fb45f1801b02d62fb45f4802307561aac1ee854b00ea0d6c27484e5097212f4224809b08a2062406b86e30dde0ba45038a1b0e72291206bc451140e04ec13c873905d2286c522402397da2ebc6c7819f1cd2063c70c8365195a2f9c339801b204e3d2c5f49015084a2f8c7e287b102123cdc38c871f15721b3c03e810d1d523e1c44284f7159e052c011826d18a6099c13487391516035c00c805508a6333c6b2863f14be411c09f855681af2fb45078be7142209940a586731e96067c734818f1c320d9465684251e6e1c6438f8f8709ee1aac80a812d01ae0eac31f81d507de086402d843712ea02fc228844f089a06342eb88610b7633e430385f50bce0bb206bd04700fe40dc1e89038804740547e286731e962f9c70c8bed17c6006c3d88be902123cdc6c7819f1cd2063c1b28cad15720434442807d1f0e109438c871f09ee008c00c805508a6333c6b2863f14be411c09f8556804719cc7a58be71c322fb45f1801b0f62042479b8d8f033e39a40c78365195a2ae4086888500fa3e1c56784250e321c7c27b86cf1d521aac7e28baf204e4054096815900461b8409d402397d2075431f8be317da006c3d8807d07561aac011853d07222ddc048809708a2113c48583930d0e062402d85bb19f217d4176402397c62fb400d87b100fa18045f4863f07562ae43558baf026a035c31f8023089a0ecc68280c312ea24544e9809100b62b7a06bc5d703122a942dd85770cea035c07a80c50bea17bc1a782a9192e0244299813682b3411c03f9037207231ec2fc85fb012e13ac2eb89b30269052e80a8f9b0a021f9c50f8b970ce63d2c0cf8e69031e38641b28cad084a3cdc38c871f1f0e13dc39189ef1ce22f9c1ef904700fe09cc71790372072406c1808b1b0bf20a0408f840e82770cfc2f3413785da08fa09ac6f312262a2a096d0151f3614043f38a1f172e19cc7a5819f1cd2063c70c8365195a109479b87190e3e3e1c27b872313de39c45f38617208e01fc1398e2f0c36406c18088cd081e0a02086c7b117da2ebc64686d91d5226ec3648893111e283c69c410997da2f8c00d87b114820fc45f6410580060dea081c9f30855039644d82f480eb1aac04b84eb08d6128201fc453007e01d2038c03f06761da2033c0610f41012619d871c8037006c5f6402d878613443ea401b805a2fa400d8beb004a11d2016cbe900362fac01680b10a7d00b62ab8be9005a073c00d8beb00ba01245f4802d037a01c2024c3db00cd00b62ab80491f8a363c0cf8e69031e006c09284251d5232341c1876f17d6097c55c90470ce62fa41b7805d1b4e409c7a5901517c6040c0c582490c52323c19d80ef01ca262c05289d5083e24f4115819b1f0e0fd407f83ab0d56162427b8a5f0b76386c28181351e6e39c4442802d0561040e0248ab917d2006c5f5836f00ba2f9c03889d507b6297c07f819b00cd02960528bea818f15942b48afd0dd1029619d86290316097c1d586ab0b122dcc2dd80271955019e033841e80e3006c5f5825f17d20dbc3d68f4b1b1e067c734818f003604947548c8d17d60b6473f8da71c3204d47388e87169a30240248ab917ce3cdc79f880f084a0e0c3b783b71f8a411c5f4836f00ba409c80a8be300e229fc62a89cd0cd22e4c64980c706de01745f1842d145e11d443a80ef014a26f2063cf9b00e601e40ec8c0f13de1062038cf4b1b1e) (ReplayFast.packedGroup 6 0x149c21140318a9e0e841d3869100d219b2008cbe317d2006c00f8be7006200d40288beb04be2afc67e8367004a015c058801100a22fac0128cfd0a9e304426c8b5904be2afc4ad89fb0d0e29fc20384830f7a272c064815f057e214c2a64011882a077405e82910021015e0908be280a32afc349403597c6006c00f803117d22f9c67e8b3903aa1bdc1f38c208063006c00f8be717d200c444a8be313960294460403197d22f9c00d8b390c4600d4343805703aa15dc1e289590062086455f861717c6007c3de83ab0d560d9c0128b591396180c67c807907da0eac355887f08e6283c687826b0bae039c204805080f32fac1938a51124e3282028c3c3044500d6311861717c62fa400d801f0f7a0eac3558367004a256c55288611756060c1e28035009e015c0958051063e0c2c37686e11382084c2d185f3029217b429e815b02b90146311861707561aac552886103060f141b38035009e015c0ea85db0c6218f40828beb04be2d9419389610a8e286a027c6ab0402100c1ce85d6806b01445af812a803f006c5f48367006a0cec0de801f06a203ac40b88a70fda2fac136881104ce0e8450980eb031618a43558d37072a149c55f81330dca2d643b28c5913960d0200fcbe317d2006c01a833b037a0d9c754801f14fe27ec17180ef0f761edc1f083f9090a2faa00fcfc517d2062c31481bd0676262c1248d8f033e39a42128f3706fe006c80a818f17c63e1c35583ab077e34dc04785bb204e2afc8238b39041e386c1b2801f1c5e39c46568c7b060232344578078806b2fa401a825500362ce45f3403597c600d400d89cb02820a244fd887d010e0d7c5f38be906ce2ce439c861703aa181c37686e10c0a0cbc19b804f02261f4459386ab136a23e45d586790b9e178c14b828d008e0544324404f810e006c5f38b390c0a2fa45f1803506be07545ac89cb02820a244fd824110fa0d9c027805718222fac5d78b27136a1f4c149404f97d2006c01a8be3139605044fd887d05122d645f38b390e7207540438607009e087c60e8d010406068c05b810c809f0d7c1b3832f0c1a185c120840306ce013c10080ad013e24e4147829b052e16f41d683a71a02084c11087ac809f00041d083b10d7a07b41e18beb009e0b342b487d2821b079457f4087806a2f9c5f4801b17c6021c12a8b38810f272c59c80871279042614b8287114d00d65f4801b17ce2ce41d586ab06ce2f8c30b81d51396188c01a86070aea15dc18c403590c22a94082818317d60f14058825f021211cc67b853d006a03bc4f98ca10762175c5af8b5d10e900d62158297051a128401a82c68213097c05881830d560eac5528241021203a4286840319ed0426215868b08be0a5c20180c2820b2f8c4e580a515722d643118861031a060c1e280f5020a0864100840307721dd2082c43710c2060c311861706ce09040f68001136a1b2c0f389f3040200c402b88d5082d03d644880be81cf1aac5d784811a722a2c1e6851481af0eac10a40c78d5604ec0938d16818b23dc5068698814b188c355857106ce15ac30b857f0b3e236c15089f30062015c20e85d714a22352047c6ab1a6e1d342be85770d0e27cc0a2408781de20b2008c36f0162004416785e480fb091404740798b4204440734073866e0ff2037c41f0f19019e1dd83db088900de09d83848037006c5f483c080472fac1a6828506ba2de200dcbed0046006c5f48ab903160cec31481bd1316030401b89fb00cd00de0c5833b0c5206f44c583ab0d5616ec32d835b0bea17bc33a80c509ca357c176830f0685006e5f48bed17c6006c3d880230c52062c19d81bd131600dc51c893d13f615644ea8ab9183e01f45f58361014a305c3bd80c680cf18a40c583ab0d56109a01bcbe90046062c19d8629037a262c5f68fc5049219cc00d90271e9640546c7819f1cd210940c78be31f0e0eac3558d370b762afc01b86ab03160cec31481bd13161ec45208a07152227540338a92806f01bc55f86ab0e9a062c19d8629037a262c1ef863f0d0e016c01b897504221134039406fa08e007c63d80791c3606d46ae80a106ca39c46568f3700de1c64754871f09ee01fc56788850e1e2ebc36484731a1e01741ff808680f331ec8238f8717c63f145f6902717d240546c7819f1cd210940c78f3700de3aa436781250e321c7c27b807f159e22143878e711c5e0b12037ce6900dd007e355801f004201ce2eb84731525019e0d48c888047008c5f5801b17ce01e45f18be900e60f7453f87b104be0d843d6854b07561aac293805d01da02c40a18839137a0274344845300cd03265c3855c81672d4c15f407997d201cc0118beb06c2097c35583ab07ba152c1ad80750f5a026c27484e507da12dc25a8ccf058e18d416885e9016501ce00d8be717da2fa45f180c914722a5c3d88a8914fe1e1c0fb893d0ab229e44fd8fc51b1e067c734818f1c320d946568e7100461c3c73f8e8717d60b6480a89d313a2304c0398b4d1d52121c410827080e719cc0cf8e69031e0d9465684251ce21c3c1c1876f19763cdc5f68ab917d60d8412f89d5204e203c79f807300f227bc50f8731172e40fc11a8229045a194c823863f1656333c3bd85650ad21e0c0d1849915fd03266c7819f1cd2063c70c8365195a109473880230e1e0e0c3b78f8709ee2fa47e28e7f1d0e)))) (q (q (ReplayFast.packedGroup 6 0x3f141cb8673037a39fc4e58af70c56155c02e80bd028a275c7d18c5d071605bc5dc83eb015627341c48da708de031200acf4b101a31747d189d7028a409c0d086c50db6209c00a808082df155c4678431062505b65f38beb102e2fa20b4c14504a2409c15b848b02d105465f68c311279052e4eb838f028b326c39a8145045208b40a589a502a105262b08149159e05043f38a1f071e1cc40a28229045a052c64d89d71f46317479b838a82d72e5c12b8169828a052c192415f8fde246a0aecbe313aa0f7449e413b8a0204ea0adc1d7116e2f9a0accbe91c5e0924232412783f207fc093401797d2073c0ce400f802e07140074157833e0b145f44151a0820c120a5d03f060905267a08646828b411c11c414189ee08ea09fccbb0e4504ee3908724827331cc3334137981a3e42038c07117cd04d655781f08267101c5f6412d96960b7a029c0eb00a60802095c7bb12a504a65f68b7f174a1a5a03ec07d17d1019e14e85010449011e5f4864308a6015402380671155049e1e58a7b14ed04865f48597039e0d8c4138a0717c626242ab8a911a260eec4f986830401045e5f481a10f6504165f188f111e60414086c9c7087104161e08be881eb1ef447b88a481e70d84511400197da27ec426872f171e0002074c0e90289039e5f481bd033a27cc41940d7867606f41b380eb114e149c3c287ec81932f9c3148845037a1e2419d8769036a15c405083ab0d56100c4b7874d07fe1e9402740c78666299c1a240c587560cec050896e812b2fa47178094817b004c81340b785ee02b67cd85010fcd029662b88270fdd025612487ea80eb2fb403a8698811f2fb45578698810f05bc0b4834880ff0dbc0d2407997da2eb45548b8b13ea278a03accc90d01004e5f4805d06ce155c0de81b1002607bc588406997da2e3414c4013837a004a02bcf9b0a02096a028c0ef0f6211d2026c0ef0f5e1f92025c553022d00de2808986806b30e42518935093d00c6589887680230064008402190d203d200dc00117d900465f580210f3e3104612400180362f8c0008ab30062149c06b8be317d2000400883bf17ce11fc23580350d9e2fac362825f06c20bcc2b880f111560f8c3c6403587561aac1ad84e909ca01d423f80d70ae203c445583e3040201342bd865b032e06242dd86210c4e00dc37785e9049a06e2018c011077e2f9c0008be3003619bc1d586ab08de1ec41c889ad012e024421b821f1672185c2b583c50b45004600d8be300022acc008401f97ce097c19d81ad16e5004600f801100362fa41d586ab16722f9c0da80710cb5007e008800117d2185c694803107ce02545f383ab0a4e185c69486ab17c62ebc01a8abf003e1ebc477887f12b62a2c52c8c96803f1bdc06b86870c2e0eac35580f306d20d6432d80c70312007a018c3ab0d56196c011cbeb06c2097c3d6401f8bde16ea008cbe300220004559801a8023004455f8be300021ec400d8be90d56007c59c875100da2f5c4d68be70c56070c23981b503161acc493401f803e2fac12f8be906c200441d586ab17c600043d8801b0f5a11bc3048bd7135a34d42398926803f006c0008be30f62004455f861707561aac16b866f16b211bc4e58609135a231413583910d0a283c21b8b67135e027413280f502e616ac02588b309b50046000801b17c62acc5f180010f62006c35583ab1a6e2f9c59c861710c2060c23789ad072211cc04882bc800300041df8010800301445f4801100fe03ac03c86290316007c00d8be30046021c5f5800117d602c41b7854f01d618a40c581c107ce15d42bb83d90d0e181c2d482b30d22098c3de875f0f5a027409085250a5a00c460c8d3b041208342304001811e015c5ac8beb01620dbc2a78abf00022fac058836f157e087c00b8261017231f43c18d451772077416a83a711ee11ec50089b50e7a0292000c2b3015a2ee40ee88f511ee11ec0b68a010e7a2d6455f85b30992121c00089b511f201a405240ad97d623944318a86814b30d4584408f96b22fac1b78abf031627d44dc8bad058213243ea873d034607743c180c511ea0b542c0847b047a23e41c385ba810f2afc349402397d201e403f801101d6014455f86290316006c15d86ab075616ec0118be9002201fc00d80eb0576007c35089cb141e284428840238d56345c27484e51152149c1d589cb0ea20f740a685b90fbe028432d8157004501460288be917d60dbc5f1801b003e004403c807f010e03ac55f854f016204845ac808f157e22545f1895b01d615d42bb86870d220acc131809d09ea22e426d408f94be273c4e4848703ba31f41598129074a04e2028cbe90036007c008807900fe0144043c0eb157e0aec5ac89cb14bd01fe81380110c522fa4124818b003e3cdc00d90151b1e067c7348425031e2f8c7e28cfd0f7a3e1c35583ab0b76091c0438e1b06ca39c4656871900fe021c5f1801b003e01e4008862919fa1aac0c583ab0b762afc5f4808f00e22afc5d788ef15161aac0e0860319ba027c205408f80da064444c843710fd01fe5f58e7f0e1e0b6474385a109ee07d4823806d038638bc3598301011e31a4659811100fd023e3558c7b011e025c27589b315b1027e04880c2811f1aac81c8c7b0bf6025c0614087803600445f4808f167101e669b801080af02c41b7854f0676081201ac3e70c2e) (q (ReplayFast.packedGroup 6 0x2fac59c81bd04be25842ab805d01620dbc5538527102e0f74235801501da1d8418e86c302861b8c6b2804b029e21ba04ecfc51b1e067c0058e69031e04942128beb05b239fc00d8e2f02ae1f64654838316721dbc3398f9b0a023d2c5f48f37110a04fc1cb833b037a097c2ab8113204e02c41b78ea9169a0514406818b0c52275c4c58fa3078e172c62e40779c320c045f4836f04be1eb43398113204e14047cd852701823cdc40682e5015a0e3c0a283ab0d5601dc2008c93026e3e8c112809d0df902867e283971e6e20340a289d71f46317404ecf87000727ec3a985a50005022e2ab800b17d62f9c5f480b106de006c12f862306760724355818b035a007c1e3830904f60ad42c986dc81073f140058be90226409c2808f9b17d60b6400d8be31d52323c5c980ef0ce6052449e8f8681032d245538abb022a05844e882dc80ef35244c9824e80db3e6c2808673027d01965f680f50ea5018640b8bed16722f9a001cbe904da19f40d188d1001631f40898beb06de00444fd8be314fe006c5538003154e342c3bc82ff17ce06cc40b82e2800701442ab815d00ba0e4c62a84471aca30941e183b900062c144f98791009211d43c38be680ab363c7178156805321b447b88f50e9200a200ac3dd17d22fac005801b154e2d241b082f10d69002e153800b000a2fa2005c2a7002a2f8c005805517da01a40318ab911ba2ebc1d5821913a6225c09588b10f3a297c5f4805f0c560d4c191836702ce0ee410088ab014603fc05c85bc80b30d8c02c40558aae2fb400a8baf11ba2ae4034879d17ce18a41d58a8b0e96002c19d818b0b762fa41b3805d037a06d406287890ed20d1c61685d7072614e429983ff076617cc10d86450895002e0058bed002a20fc5f18ab911ba2ebc1cd8a8b0f3a28cc0318be312ce1ec42348741100e0182005cbe70c520eac00a831517c61ec40e48bed15721d2c46e8baf17d20f4c545879d037a2e24005835316a60c8c31b88a107aa0ee41d983ed0426030c253809d011614f464c8b5a80172f9c032901500da3d2c0e4801517da1d2c5f1839b15722ebc46e8a8b0d321e7405e8ea917d209246c78e1b06ca067c32b8e2f060204e464685011f363e1c00583830ede335403b8a0f07a62e241e081bd06ce19cc18a87b1167e2cd402a8fc513de3cdc4428acf015a287c0b5903720722c5c04185fb16362d3c5a8864f05f6300c57f81930346166c03e892680ef3e1c5f685570ce618a41d589d51466299c61e8f37043e3f1444289ef159e02b450f816b206e40e463d85fb014e030c26f808b173501b65f3801517c61ec43d18bed15721d2c46e8baf00da2fa45458bb70189019600a806880c3090c2cd405597ce18a41d5852707ba345c52c8c97069e028200ac015054d011e3d581f3140a2824132401597d22fac7548d8f033e2f8c79b801512ce19cc0288bed15722ce41d58f4b1c5e055c3fa8c8d110a011c02a8bb907d611cc4fd8a0f14223e1c1328acf015a287c7e2852707ba299c52c84dd0c561aac64b405597d62fa41b08055008e00545f68b391e963cdc7548d8f033e38bc0ab87f5191a221455c8be317d22fac028867312ce018440682e5015a015c62e8f8713f630c40968bf307d633ec52f405580b201942ab80b100ed011e00a867317da2ce47a58ea91b1e067c717815704b21c7c7cd85011e6e1fd46468885027e2ae45f1896717d22fac0529015008e2ee43628c2707d6409c23989fb141e28447c38265159e02b41be816902d640dc81c85fb16362c742fc811f00aa363c717815717d6069c1808e19037a07cc07d4055901a31747d189d71f8a14fc29383dd14ce296426e84cb008a158a023cbeb04be029480a80150ce62fb459c8f4b1d52363c0cf8e2f02ae096438f8f9b0a023cdc3fa8c8d110a04fc5f58be906c2011c813806500c2203417280ad06fa05ac0b4903716f20152032cbeb08ea155c0588b251236250a02ad03720722c7458d83ab17c6014433989670a023e6c2d58bf31f0e31747d189d71f8a149c1ee846b016a0194054845300aa18ac53a8d65010102965f68ab9002a2d240528bb90a0e0fac4738d54814b2fb45c680150ce62ce47a58ea91b1e067c717815704b21c7c7cd85011e6e1fd46468885027e2ae45f18be917d60144052801516922fb459c8ab917d62fa41b083dd018e09b447388e90a4228cc1a982eb199e174405a40a59f8a0e5c0558beb06c2209c023826d04ee029425787a5104902ae0a890271f0e05144eb8fa318ba20340304077964a0ee43f7404797d60d8441381a10586197c05787a5008e0332030cbeb04be155c5f580b1164a0ee41d9805d1b1e055c1b0855f123627cc0a18077049e084c0d380610602339c70c847112721cdc2488910810306ac29040159e6e2fa45f58ea91b1e067c5f18be71c3609241b287f5191a05b47e2805117da2ae40a88f87002a287c0568111034e38bc180401597d22fb455c8be7002a11cc1f58bb908da2fac05881c902be100a00acea91b1e067c70d836504b23cdc3fa8c8d0b4214047cd8be317d22fac028816d17da2ae40a88f8719aa3f141cb867317ce06f412483611c5e0c040d380151b1e386c1b28ea917d22f9c1248e2f0602069c5f583610592067c12c8f370fea32342d085011f362f8c028816d17da2ae40a88f8719aa) (ReplayFast.packedGroup 6 0xcec69b857700262f6a00acbed15522ebc5ac89cb00422d245a088971a7210dc1aa8236801f188c35583ab0006185c5f381b5108a03240c580150d0e171c0078b1516d900065f68aa9000100560018623078a185c0ea833b01d2062c343898b009d002e355800317d605dc30b836104be008c0ea8bed17c62f9c1ec884506760fe413e818b07da002c1af801512460244343804e8027100c04f400b88da11c41f48402800f07545da40038016006c5538003000e27545f68baf00261b4c50388f30d9a2fa41b380171692297c38a82eb01fe26dc0b883dd03462b4c0828b02802f004c00389d517da000c369800b00362fa45128367175e281c366826d154e2f8c5f3833b037a229c4c48105146a2b54018401380162fb400d8003000e275455380130d4232f45088a0f04ba2b7459b401397d2001c4ea800b00362a9c01b8be90016006c0018bed175e001c4ea8aa70c460d9c20f821f00262d2452f88b71aaa005c19188970d9a07b41e1803115a61b2a009c0070016006c001884d07ba3f143398d8f033e39a40c78055195a3aa4646810b17d214047cd8f8717ce386c1248f370b42007c003800b0036000c4268623083e2f9c0bf833b17d206d402e836717da2ebc553843b0ea20a4c3158013034600542898473159a1b3200fcf4b0782409c00f802c806f06f40ad401f9c5e0c0400f403197962c0c0d180fe802b081c45683fb07fe290a003cbe917da000c5d780070016006c55381b5169200846aa808f11e60052016c467101a050462e8fa304960e340a540158a4228cc17583531141001e001800b00362a9c0038b4917d20d9c5f68baf167200846aa86cd011e017448988f314be155c175871506a6133400a82930786068c3968ad309ad00a66588442800f000c005801b154e2f9c003861d17d22fb45e986a108e62844507825d019601742ab807b094a333a003c00700162f9c19d800300362a9c2ab8be900ba31545f687e10d5601c40c585d7042611cc39c8990800f002c00d8aa7005200b45f482ff17c62fb4369820f000e0ca2016c0291f0e363c0cf800b1cd2063c70d8365195a3aa4646810b17ce000c00d8aa717c63e6c311850117d209240de875103023cdc33983ed0b42035c7e28bed175e38bc180801f0026409c01881490c4a0eac56e81590d9a369c2378d0e8027004c23680e68053002c00d80031099007e0bd869b0b861bc200acbe900ba2a642ef8230800f002c00d8aa700062f9c076833b002a282c5068473175e2d6400f88ef197a039423d80070865007e5f381bd06ce03ac19d80ed0a4e1c7413687ed13d60e7c690896f0dca1f7c084806b18b10056444887b0e39001e56d80be8007002c00d8aa71b1e067c734818f084a2f8c5f58e7f024a0b64001801f1c5e055c3ec8ca90706005470c8bed0102281c59c8ea912c628c40948f4b0ede2d347c38b850ce630245678f37101a04ec62e8037000e008c5f44007805227541ee8a5f1f8a26240908b5316ae287c1cb8a91150a409c5ff8da70a860514003806680532fa400f8bed16720174005801b154e000c5038a310d5e1b4c1368bad17d60dbc2ab8c5512c200a401684530d8616da016c073004d00a602e85571aca00b4224401580162fac00d801f00062fa45538bed0da6020400a826d009206f419d80ef00ba0eac0c58629008e2dcc2ab8c55076627542668a5e803f2fb40058be917ce00542ab805d17d6006c311818b003e0c2462a85930456107a00acbeb0016000c5038be900362f8c107881700522fa45f580eb0b060dbc293846b022602c46a182e1034606bc25e8785037e01f46a2400397da2fac5f4836f0016006c553804b16922ce402e855704be1eb40018abb063a0bc44ea89d313a213346678a23190a04d40438487098615442eb40038016012c59c8beb0ce63d2c16c8d8f033e39a40c781251cfe01543ec8ca9002a3aa45a68c0900a62fac00580030035014e7c38701015a015c62e8f371019012e0058beb05b2363c0cf8e69031e049473f80550fb232a400a8be900362f8c5f3804b1e9619cc030806500162fac5f4804b0182155c5f3825f003e05fc02981530772043c27583f680cb3f140328a1f1e6e3e1c05b406185b23aa440b8b4d1f8a302450f80ad05ca3cdc406404b9c362f9c0058beb05b2363c0cf8e69031e049473f80550fb232a400a801b17c60254659804b00c22f8c4e5800b00362a9c0258191030e10dc1208be90ea22f9c0a6818117d602c42358aa70322272c0c3843704be10543e1808e80c33f140328a1f1f0e119c056404b80162fa44e58be7029a39a473f80550fb22fac16c8d8f1c360254659819f031e0494654842507063cdc2d08061010500565f6800b0036022c5a48beb17d20dbc5538b3900ba155c12f87ad002a2aec18e82f113aa274c4e884cd199e31545118135090e130c37a85d6802b2fa40458b390016006c5f586731b1e067c734818f024a109416c8e7f1c5e055c3ec8ca907061dbc7a58113204e14047cd8ea9169a302403680a101162ce47a5800b17d60b646c7819f1cd2063c0928e7f003638bc0ab87d919523aa45a68c09084a0e0c3b7806d00ee2fac5f4836f0016022c59c825f0f5a006c2ab805d16922a9c0de833b002a2aec44a82f113aa274c0f98c55144604d4530401581160274005801b17d2))) (q (q (ReplayFast.packedGroup 6 0x9200acbe90002001c04c852b08d6152c4ff80151132226c5db8cef004200dc5f5801d07ba0374008803b02fe006401f888d013603f4080806e80230fb4109808300210056070834b0036026429589ff07ba0304020801508a60ea200ac01513a627445338024802b2cdc3158015073e059200ac0150376061410083ed01ba00ac5f5401f803e2fa2012c0250132019c66f86ab17d602542b2839f0555007e00f8003005b02445b7401f803e2f9c44a802d17c6000400783df022a008c0258b491466041c29e8378805b007c5f3808916dd00ae051802c803f2fa4015806b011a09b400f8043085e28cc5f58a6d0a7a01fc046826d0056313a03fc0010006029c4ff8a3100ba18fc30f857319121abc10e807e8123029444f408d97d201cc44f800916dd01ce369800080d700e4028800108e620f2019c9cb00d6000429d88bb16de00e4004845501222f9c020834b0316006c1ab81c717fa18445348119011a00ca035c9cb00e601ac0568be700122dba056c9cb00e601ac00d88bb012101ae001800f00d6276c5f3403b8696091401d40ab83f607f4093405b80b62f8a030c09900c22fb200bc007002d008e01181608153001c37440a787be000a003c007001500260048bec814b00245f6402180422fb2031c06317d9028e5d78bec814304345f6409f88262fb204ec73917d9025e5ec8bec812b12b45f6409382c62fb2048c8c117d9022e59c8bec810f19e45f6408383be2fb203ec7c517d901ee5208bec80f3283c5f6407385722fb2038ca1117d901b64788bec80bf23cc5f6404391ee2fb201cc9fb17d900be5548bec804b2abc5f6402395862fb200fc8f517d900260368bd317d600241b180d50b5d00360ed844d0d75002600688950012272c460400993f6003455c88950ce601b47a5801f1e6e1f1c0048133004a2f4c5f582d91cfe19ac0038e69067a07a401789d507ba14246378b3517b21ea47e280710da2290449e8a6b17d238bc1a9901507923e6c6c8836100460bf44b98157024a25343ec8ca9110a00e40218af314521b2a021c697144203dc5138fb119aa2b3c36589ef0fce2bec577807a8073121c0218213023a046c01c819b01260234109841f199d00be0368007001a2f4c5f581e9157222543e380090266015c335802f1772017c4e989d119be1abc5c38cc7090e2fa403c8071129a25cc0398bf880bf2fac55c8057166a02ec5f4835301e500be55c8007067a00bc39e869911ea28cc15187a917d20d4c0ed8ccf0bc1010e1d983a7039a103402f804280f7287c813903902d501e606083b4801b00345e98bea80db000403c800e80430264010806d17d501de06a83bd0aae13ca03ac20b17d101ce0fe8cd080e3254444a87c7001219ac4ae828280d3001c005405b828e243a00dc01b00d2072c3f98bed065a2fac37b80e306561ce430c847313f61abc02d8be880db0d2c0c285870d5a0a9200dcbe917da006c5f584e300d1006e034807300e201b400d407393f62ae401b407181c201a2036c06908e62fb455c803709c62faa035c06917da15145038199090e1f2c3e4404b80962fb2034c001001e2fa40348a250a8a2fac13681c106761bdc19a406997d20952033cbed155e00da02dc26904ce02640ea853b078a34843f6857900b6267a031ca0700c5019631f85cc80c700044fd8473107900565a4801480c3077c098837080ab2fb4136825f00aa01d202cc73917d9015e5f6826d04be16cc02acbaf17d5014e44a822f009101465038bec805b2fb4477802d0956077a027c02d17d5012e503871280930cf4186401197da1a5c1ba826d0021011e5f18439000100465dc8baf002100de5f68baf0d9100b60168bec80632fb44838712805f2fb450888f70d3100b65d7839880432fa44778baf0042000c55c8a8b0b6620f2015c0070015008631f81d51141004e3158b491a2a004a00fcf370ce6034438f401b800e1d8c62783a30fd9005e1338bc8802b2f9c1a5862b1a2a1d9a009cbe708220e4c0c288c703c20aba007c01b00170a9c000400780562fa2002c33b0396202c13e400197da00145d780010aae000c1ef8be90b320f0c02e83670e5224c4003801b15522c0c0ea863f0ef6333c00788a10d562b542eb84730e5d001e0028bed00d22ae40094005800a006c5f5800300022fa431f83df199e155c3bd856501620dbc48c84510b320ee40ea836b04be188c0118c2512c227f400582010426130c03989f3005e025c0678007080a10240a78154800b2fac001800117d218fc1ef8ccf0aae1dec2b280b10b320ee448c800503aa0dac12f896113fa01cc081400f97da2ebc0078bed175e2374515400f8be2006a005c003000218fc1ef8ccf0be2155c3bd856880032fb40018001001a2fac5d78be9000a006c5548017002a003a000cbed0016007c005800117d2002c5f68baf155201a400a800e803f2ae4009400b8c462fa41b3805d0aae000c0ea86010756185c1ef8be317d6002c12f817701f20144058899912c227cc02c842b08b6050c03988390add005e012800317da2f8c5c58695011227ec5f384571659004e5f4801b17da2ebc46e8623002e004c00d83d311fe2f8c4b386ab17da23740018617175e018c54582190f761d0434386c704fe0a7c330401780362e3c4fd868080271aac001861703aa2f9c1ec81b5108a) (ReplayFast.packedGroup 5 0x2e9c2d38308800b000400380990012001419e800b0d5e0274461400b97d600144ff872e8013000400a80d500320044002800b001a00245f4801b1ac61b4453f805b0426227c4ff8a5f07660c8a006c001002a2fa4002889f001e154c1ee805913fe0ed4029800c803300045f48009003601dc2ab8018803730dc5f540198002002c5f4889f13fe297c1d984cc802b000400a8be88023000406a80010006001404e8074801f2fa4000800b0116227a005c00100120354002833d17d6028c007861700062fa40ea8367002201245d08057099209b41f283a10d02002c0438287013e048a008c00304a9003e00080d317d1002e0028beb014601542648baa80132dbc0004005800200e4239883c80072fa400180010012227a001cb6f000300040e8800280032fa400780010096000c56a800503461eca002c00500ba000c31f800100a2029c005800f005e0f3c26b8b6107e62cac535400597c61edc00880ef000a0174001863f014e0d9c0ea8557114200a2008c00100a2003c01783cf0d32002c5f1801b0142277c0db8428801701cc0058001020a2fb2005cbeb022e000a002c00b17c600140008a9100a21ec40d48003014e2ddc00c8beb04be1aac37686e1062202a2005cbe3001e000454880510f6206a400180a7119201145bb800b00322fac0258ae715ba097c355801d00022f8c0088a9100a21ec40018b3314d50076353834f01b2009a008c0050dee000a002c011000600645f58be906c2097c0028881069e2f8c026800f17ce2d243f280010c2e0eac0bb88230aea03c4031807b1ad62a440d48b9516662b9c353401b808e2fb200ccbe90006003c0008a2504aa2a445f187b100a20f3c047807d00be01b43df401581aa04f2008c7c70021004e5b78002802300445f18b6f0012227c5f440118022003c0168be88023007c008805100d21b4c6b5826d003a004408a802314661b4c1368a2517d601a44ff801f0032149c0098033010201945f4401387ba2f9c00d800301320d2c0098014803b007400d80210a56000a010c6af144a2fac4b180510036000c04c803117d200d40708394803b014408a8023146602ac5128beb13fe04a46b5809317ce22544ad8b4901021bec0598be916ae0d845fc801d1196075439f401d8d5216b45718216802b2cdc4358b3e802327fc00f803317d200545f3889507ba2d2440a801d199e00cc00f801517ce2fa400080990a5611ac4ff801100e201e4533874f0e29004601b801117d60654169825f06c21e0a00ec0010a5611ac00e8061009d00565f480070a9600044ff801b0696038400a889507ba2d2404b8d3311622744533877b199e)) (q (ReplayFast.packedGroup 2 0x2fa40018361000e004c19e8099002e097c28e800d0dae021445583a303a6100c5de8be70a6a1aac01c8009025e215426e84a90c5600f41f6400d80020352005c0050002000c19e8099002e097c19780df01b615e434383a30cc900260008005000e02644ea825f067a14ec35584fb0a3a0eac013888d0cc6) (ReplayFast.packedGroup 0 0x517d20d8400580050002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008800800100000004000000000000004002000a0a0000820000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008800800100000004000000000000004002000a0a0000820000080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008800800100000004000000000000004002000a0a0000820000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 59, 77, 79, 85, 87, 101, 114, 174, 204, 219, 231, 235, 250] 0x40008800800100000004000000000000004002000a0a0000820000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j13.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j8.mp hpred)
