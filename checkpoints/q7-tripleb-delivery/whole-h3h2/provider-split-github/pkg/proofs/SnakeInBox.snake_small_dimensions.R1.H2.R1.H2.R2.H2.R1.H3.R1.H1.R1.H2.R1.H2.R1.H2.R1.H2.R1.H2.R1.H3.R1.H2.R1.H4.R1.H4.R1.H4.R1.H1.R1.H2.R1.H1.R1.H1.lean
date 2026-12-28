import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d239464869)) (.fork (leaf 0x1a625c49883) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x123816)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x106605262)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ba2844e895) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xeb5cf252)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x11a804)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x1ee1dc2b837) (leaf 0x11e635270)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1722844c889) (leaf 0x145e84286))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xe05b924c)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1622bc5388f) (leaf 0x2bd))) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x11161b434)) (leaf 0x1f63746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x610a212422843084)) (.fork (leaf 0x1822844f899) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xfb5ef25c)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xc4581300)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x19a2444688b) (leaf 0x12de54278)) (leaf 0x1d2394628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 16 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 59 [43, 27, 123] (by decide)),(inc h 31 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(prev h 27 6 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 21 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 5 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(inc h 35 7 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1de39c678af)) (.fork (leaf 0x1ae2644b893) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x12589a)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x2023fc4087f)) (.fork (leaf 0x15e2b45588b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x10ce12266)) (leaf 0x1be35c63897)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x2023fc7e881)) (.fork (leaf 0x1be2844f897) (leaf 0x14a864))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x12c828)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xbcd722e2)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x125e44274)) (leaf 0x2023846c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x17627c4d893) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1288a0)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1a233c668cb)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x116e2626c)) (leaf 0x3e86f0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xba1540e815)) (.fork (leaf 0x16a2a4528a3) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x130830)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0xcbd9031e)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0x19e2bc4788b) (leaf 0x134e6227c)) (leaf 0x3d8770e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 26 4 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 3 5 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 33 5 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 29 3 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(up h 71 [69, 87, 103] (by decide)),(inc h 37 7 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1da3945686d)) (.fork (leaf 0x16a2744c895) (leaf 0x1418d2))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x124818)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xb215c2a853)) (.fork (leaf 0x1722a452889) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x109e0c264)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fe3ec798db)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xeedd63aa)) (leaf 0x1ba3346584d))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xb7d68236)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0x2022043f861) (leaf 0x12263d272)) (leaf 0x1fe37c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x13e2744d81b) (leaf 0x148689510))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xe2dbe37a)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1722dc5a8b3)) (leaf 0x1de2bc5388f)) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x11462126a)) (leaf 0x1f637c6d85b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x18620c21803)) (.fork (leaf 0x1c22844e891) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xfe5f525e)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xc7d8830e)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x19a2744680d) (leaf 0x13e84c)) (leaf 0x1ee3bc748e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 25 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 17 7 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 64 [63, 48, 128] (by decide)),(inc h 32 5 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(prev h 14 4 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 28 5 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16e27c4b817) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xdd5b324a)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x1ea3545a895)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x134838)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x4f01e)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14b866))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xf75e725a)) (leaf 0x1de37c688cf))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xc0d7a2f2)) (leaf 0x1ee2e45b837)) (.fork (.fork (leaf 0x15226444809) (leaf 0x129e4c276)) (leaf 0x1e639471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14685c))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xe7dc8250)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1ea3cc728e3)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x11a62d26e)) (leaf 0x1c23746d89d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x150870))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1035ff3fc)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x122814)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x16224446889) (leaf 0x137e6827e)) (leaf 0x1f23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 4 6 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 34 6 (by decide))⟩,(up h 113 [114, 121, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 15 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(inc h 38 6 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1aa2644a893) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xd55a3246)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xee19c2b847)) (.fork (leaf 0x1622a453889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x1328b4)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x2023e47b8d9)) (.fork (leaf 0x13a2544681d) (leaf 0x148860))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xed5d3254)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xb5d64234)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x1021fc2f83f) (leaf 0x139842)) (leaf 0x1c237c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e638c69873)) (.fork (leaf 0x13e2744d893) (leaf 0x144858))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x12781e)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1de39c578a7)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x1358ba)) (leaf 0x1be36c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822844e899) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xfc5f13e0)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0xc658523e)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x12fe5827a)) (leaf 0x3b0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 17 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(inc h 36 4 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x2023c4778d1)) (.fork (leaf 0x16e27c4b893) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xc214426811) (leaf 0xdc5b124a)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1762bc5588b) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x10de14266)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xf4de2258)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x11d88a)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x13b8c6)) (leaf 0x1ce394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xe6dc6250)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ba36c6a8d3)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x11862926c)) (leaf 0x3786e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xee15c1b817)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1025fd3f8)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0xcdd94242)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0x14224447889) (leaf 0x136e6627e)) (leaf 0x3d8770e81ce38853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 26 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 19 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 15 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(inc h 29 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(inc h 38 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e23bc738af)) (.fork (leaf 0x16a2744a815) (leaf 0x13e675282))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xd8daa248)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xde1ac33863)) (.fork (leaf 0x1d22e454889) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x10ae0e264)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x2023f47d8ed)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x159eac292))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xf0dda256)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xb9d6c236)) (leaf 0x17a2d4598a5)) (.fork (.fork (leaf 0x2022043e841) (leaf 0x13a8c4)) (leaf 0x1fe37c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b62744d88b) (leaf 0x14968b514))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe3dc037e)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ea3946a8c5)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x11562326a)) (leaf 0x1b634c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x19222424809)) (.fork (leaf 0x14e29451883) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xff5f73ec)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0xc9d8c240)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x19e27c4888f) (leaf 0x133e6027c)) (leaf 0x1ee39c718c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 25 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 18 4 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 2 6 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 14 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 28 7 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 71 [72, 79, 103] (by decide)),(inc h 37 5 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1b22644b889) (leaf 0x144e82286))) (.fork (.fork (leaf 0xe615429843) (leaf 0xdf5b724c)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x14227c4e89b)) (.fork (leaf 0x1622bc558a7) (leaf 0x2b5))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x110619430)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x6a054)) (.fork (leaf 0x14227c4e891) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xf95eb25a)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xc2d7e23c)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x13623445883) (leaf 0x12be50278)) (leaf 0x1d2394718a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ba2744d895) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xe95cb252)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xb1d5c2b6)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x11c63126e)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x15a29416825)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x1318b2)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0xd1d9c244)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x1a22c448889) (leaf 0x140850)) (leaf 0x1f23a4738a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 27 4 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 20 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 5 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(inc h 35 3 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e23b4728cd)) (.fork (leaf 0x13a2644a893) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xd45a1246)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x20230440841)) (.fork (leaf 0x16e2bc53827) (leaf 0x152874))) (.fork (.fork (leaf 0xde1b435863) (leaf 0x107607262)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1422744681d) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x12a8a4)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xb4d62234)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11f637270)) (leaf 0x1fa3746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1f63cc69873)) (.fork (leaf 0x1b22e44c889) (leaf 0x146685286))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xe0dba24c)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1622bc5382f) (leaf 0x63e))) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x111e1c436)) (leaf 0x1f63746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x640a813024043084)) (.fork (leaf 0x1822844f891) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xfbdf025c)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0x11f80e)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x13d8ca)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 31 6 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(finish h)⟩⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(prev h 27 7 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 21 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 36 1 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14167b284))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xdbdb024a)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1762b45588b) (leaf 0x15687c))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x10d613266)) (leaf 0x1ee35c63857)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x2023fc70881)) (.fork (leaf 0x17e27c4b88f) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xf3de0258)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xbdd742e6)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x126e46274)) (leaf 0x1e639c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17627c4d88b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xe65c5250)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1be36c678cb)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x11762744c)) (leaf 0x3e86f0dc1b63284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0xbe15c0f817)) (.fork (leaf 0x16a2b4528a3) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x101dfc260)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0x121892)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0x19e2bc4780f) (leaf 0x13f84e)) (leaf 0x3d8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 26 5 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 19 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(prev h 3 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 33 7 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 15 4 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(prev h 29 4 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1da3345686d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13de74282))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xd7da8248)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b23542c855)) (.fork (leaf 0x1722c454889) (leaf 0x154878))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x10a60d264)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x149862))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x12b8a6)) (leaf 0x1da3346584d))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xb8d6a236)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x2022043e879) (leaf 0x12363f272)) (leaf 0x1fe37c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b62744d893) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe35bf37c)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ba354668c5)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x114e2226a)) (leaf 0x1f636c698cb)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1322240c809)) (.fork (leaf 0x1822844e821) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xfedf63ea)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0x109145) (leaf 0x120810)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x15e2444788b) (leaf 0x13365f27c)) (leaf 0x1ee3a4738c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 25 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 64 [62, 60, 128] (by decide)),(inc h 32 7 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 14 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(inc h 28 6 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 4 (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 71 [72, 69, 87] (by decide)),(inc h 37 4 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f63d479873)) (.fork (leaf 0x1422644b889) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x12681c)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1be35c4f897)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x10fe18268)) (leaf 0x1f23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x5a034)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x160eba296))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xf85e925a)) (leaf 0x1be33c6384f))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x11e80c)) (leaf 0x16e2cc4b837)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x13c848)) (leaf 0x1e639c718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1f23dc798b7)) (.fork (leaf 0x17a2844e89b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x129822)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xb0d5a2b2)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x11b62f26e)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1422741081d)) (.fork (leaf 0x15e2a4538a3) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x103e003fe)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0xd0d9a244)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x16228448889) (leaf 0x13866927e)) (leaf 0x1d239c728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(inc h 38 7 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1da394668ad)) (.fork (leaf 0x1aa2744a893) (leaf 0x13be704de))) (.fork (.fork (leaf 0xa213c25847) (leaf 0xd5da4346)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xde1ac2784b)) (.fork (leaf 0x1d22a453889) (leaf 0x153876))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x10960b264)) (leaf 0x1b23544a855)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fa3ec798db)) (.fork (leaf 0x17a2744681d) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xee5d5254)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xb6d66234)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x2022043f87d) (leaf 0x12163b272)) (leaf 0x1be36c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17627c4e89b) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xe25bd24e)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1622bc568ab)) (leaf 0x1de2bc5582f)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x113e2026a)) (leaf 0x1f637c6d8cb)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x12620c09803)) (.fork (leaf 0x1422744c821) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xfcdf23e2)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc758723e)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x130e5a27a)) (leaf 0x3d0760e81ca38862064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 25 4 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 17 6 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 64 [63, 62, 128] (by decide)),(inc h 32 3 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 28 4 (by decide))⟩,(up h 109 [111, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 21 7 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(inc h 36 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14267d284))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xdcdb224a)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1de33c5788f)) (.fork (leaf 0x17a2b44682d) (leaf 0x15787e))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x10e615266)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xf5de4258)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xbfd782ee)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0x15224444809) (leaf 0x128e4a276)) (leaf 0x1e6394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xe75c7250)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f63cc6d8d3)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x13783e)) (leaf 0x3e86f0dc1b63486509a)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x102dfe3fa)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0xced96242)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x13766727e)) (leaf 0x3d8770e81ce388630a6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 19 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 4 4 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 34 4 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 15 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 8 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(inc h 38 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x13e2644b893) (leaf 0x13f677282))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xd9dac248)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2023e440879)) (.fork (leaf 0x15e2b4558a3) (leaf 0x15587a))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x133836)) (leaf 0x1b235c63897)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x2023fc7d8df)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xf1ddc256)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xbbd702de)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x20220438861) (leaf 0x125643274)) (leaf 0x2023846f8d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1762744d81b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe45c1380)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1de39c678c7)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13683c)) (leaf 0x1f636c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xda1341680d)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14e86c))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xffdf83ee)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0xcad8e240)) (leaf 0x17a2ec5983b)) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0x13466127c)) (leaf 0x1ee39c63867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 18 6 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 3 3 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 64 [56, 48, 128] (by decide)),(inc h 33 4 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 14 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(inc h 37 6 (by decide))⟩,(up h 115 [123, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1722644a889) (leaf 0x145683286))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xdfdb824c)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1de2c4578ab) (leaf 0x2b9))) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x110e1a432)) (leaf 0x1be3746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x73066)) (.fork (leaf 0x1c22844f89d) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x12e8ac)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0xc357f2fc)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x12ce52278)) (leaf 0x1ca38c628a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13a26c4681d) (leaf 0x14785e))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xea5cd252)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xb2d5e2ba)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x1388c0)) (leaf 0x1fa3746d89d)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1622b41882d)) (.fork (leaf 0x16e2bc538a3) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x105e04262)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0xd259d338)) (leaf 0x17a2ec5a83d)) (.fork (.fork (leaf 0x12e25449883) (leaf 0x139e6c280)) (leaf 0x1e23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(prev h 27 5 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(prev h 5 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(inc h 35 5 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 16 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨⟨(up h 73 [74, 75, 65] (by decide)),(inc h 39 3 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d239454869)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x123896)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x106e06262)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1422744a81d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12a824)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xb4561234)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x11ee36270)) (leaf 0x1ba3546685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1f63cc71873)) (.fork (leaf 0x1b22844c889) (leaf 0x145e84506))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xe05b9370)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1da394568a5)) (.fork (leaf 0x1de2c4578a7) (leaf 0x2bf))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x111e1c268)) (leaf 0x1ba36c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x2402803004003004)) (.fork (leaf 0x1c22844f899) (leaf 0x14c868))) (.fork (.fork (leaf 0x10aa13) (leaf 0xfb5ef3dc)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0xc4d82302)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x13d84a)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(inc h 31 5 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 27 7 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 21 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(prev h 5 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1de39c6786f)) (.fork (leaf 0x16e27c4c897) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xdb5af24a)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1762b4558a3) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x10a16d) (leaf 0x10ce12422)) (leaf 0x1ee37c6b897)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x2023fc78881)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12c8a8)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xbd5732e4)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x126645274)) (leaf 0x3846f0dc1b034050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b627c4d893) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xe5dc4250)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ba36c668cb)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x11762726c)) (leaf 0x3e86e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x13a2540e815)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x1308b0)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0x121812)) (leaf 0x17e2ec5583b)) (.fork (.fork (leaf 0x19e2bc4f88f) (leaf 0x134e624c2)) (leaf 0x3d8770e81ce31853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(bitC h 53 0 4 (by decide)),(prev h 26 4 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 3 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 33 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 15 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 29 4 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨⟨(up h 71 [79, 87, 103] (by decide)),(prev h 37 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1aa2744c895) (leaf 0x13d673282))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x124898)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xee1cc2b853)) (.fork (leaf 0x1d22a452889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x109e0c416)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x12b826)) (leaf 0x1da3346588d))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xb8569236)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x2022043f841) (leaf 0x122e3e272)) (leaf 0x1be36c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1762744d893) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xe35bf24e)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3cc5b8b3)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x114621440)) (leaf 0x1be36c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x12222408809)) (.fork (leaf 0x14227448821) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xfedf625e)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xc8589310)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x19a2b44680d) (leaf 0x132e5e27c)) (leaf 0x1de3a4738c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 25 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 64 [63, 32, 128] (by decide)),(inc h 32 6 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 14 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(prev h 28 5 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 70 [86, 102, 6] (by decide)),(inc h 37 3 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ee3d479873)) (.fork (leaf 0x13225c4a889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xae15429813) (leaf 0xdd5b3364)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x1348b8)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x5602c)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xf7de825a)) (leaf 0x1be3446784f))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xc157b2f4)) (leaf 0x1ee2dc59897)) (.fork (.fork (leaf 0x19226444809) (leaf 0x12a64d276)) (leaf 0x1e639c718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1422744d895) (leaf 0x1468dc))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xe7dc838e)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1ee3cc738e3)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x11ae2e26e)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ca2d452825) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x103e00260)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0x122894)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x137e684ce)) (leaf 0x1d239c728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 12 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 4 7 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 34 7 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 15 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(prev h 38 6 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x16a2744a893) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xd5da4246)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xda1ac2684b)) (.fork (leaf 0x1722a453889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x108e0a264)) (leaf 0x1ea3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xeddd4254)) (leaf 0x1b633c6584b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xb6565234)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1398c2)) (leaf 0x1c237c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e634c59873)) (.fork (leaf 0x13e2744d88b) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x12789e)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ee39c5b8a7)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x11361f26a)) (leaf 0x1be36c6985b)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x11620c05803)) (.fork (leaf 0x1c22844e899) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xfcdf225c)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0xc6d8623e)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x13065927a)) (leaf 0x3d0760e81ca38852064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 25 3 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 17 5 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(inc h 28 3 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(inc h 36 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2023c4768e9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xdc5b1360)) (leaf 0x17e2dc5783f))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1da2b45582d) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x10de14426)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x85)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xf55e3258)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xbf57723a)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0x13224444809) (leaf 0x128649276)) (leaf 0x1ce39471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17627c4d81b) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xe6dc638a)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ee3cc6b8d3)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x118e2a26c)) (leaf 0x3e86f0dc1b63486505a)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x4207c0e81b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x102dfe260)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xce595242)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x16224447889) (leaf 0x136e664ca)) (leaf 0x3d8770e81ce38863066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 19 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 4 3 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 34 3 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 15 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 29 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 8 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(prev h 38 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e23bc678af)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xd95ab248)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x2023c440871)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x10ae0e41a)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xf15db256)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xba56d236)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0x2022043c841) (leaf 0x124e42274)) (leaf 0x1be33c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe45c124e)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1be35c678c7)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x115623444)) (leaf 0x1f636c6589b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x13a2340e80d)) (.fork (leaf 0x1662ac51883) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xffdf825e)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0xca58d240)) (leaf 0x1f62fc5e8bb)) (.fork (.fork (leaf 0x19e2bc4888f) (leaf 0x133e604be)) (leaf 0x1de39c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 25 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 18 5 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(inc h 2 7 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 64 [60, 32, 128] (by decide)),(inc h 33 3 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 14 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(prev h 28 7 (by decide))⟩,(up h 109 [101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨⟨(up h 71 [72, 87, 103] (by decide)),(prev h 37 5 (by decide))⟩,(up h 115 [119, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f63dc79873)) (.fork (leaf 0x1422644a889) (leaf 0x144e82502))) (.fork (.fork (leaf 0xe615429813) (leaf 0xdf5b736c)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1622bc5588f) (leaf 0x2b7))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x110e1a268)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x72064)) (.fork (leaf 0x1822844f89d) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x12e82c)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0xc357f23c)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x15623445883) (leaf 0x12c651278)) (leaf 0x1da394718a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x17a2744d88d) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xe9dcc252)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0xb255d2b8)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x138840)) (leaf 0x1ba36c6685d)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0xde19c17827)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x151872))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x105603262)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0xd1d9c336)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0x340580a012223846010) (leaf 0x1408d0)) (leaf 0x1e23a4728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 5 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 69 [70, 65, 85] (by decide)),(inc h 35 4 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 16 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e23b4728ad)) (.fork (leaf 0x16a2644a893) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xd4da2246)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0xbe15c27847)) (.fork (leaf 0x15229c52889) (leaf 0x1528f4))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0x132834)) (leaf 0x1e636c69853)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xecdd2254)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xb5563234)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11fe38270)) (leaf 0x1ba3344e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1f63cc59873)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x146685508))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xe0dba372)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x17e2dc578a7)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0x1021c436869) (leaf 0x13583a)) (leaf 0x1ba36c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1c22844f891) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xfbdf03de)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0xa612c21803) (leaf 0x11f88e)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x12f65727a)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 105 [109, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 17 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 31 7 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 13 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 41, 1] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(inc h 36 3 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1de33c5786f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xdbdb035e)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1da3345688d)) (.fork (leaf 0x1762bc558a3) (leaf 0x1568fc))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x10d613424)) (leaf 0x1ae31c4b857)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x2023fc60881)) (.fork (leaf 0x1be27c4b81f) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xf45e1258)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x11d80a)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x13b846)) (leaf 0x1ce394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xe65c5388)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1b235c6a8d3)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x117e2826c)) (leaf 0x3e86f0dc1b63484d05a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1025fd260)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0xcd593242)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x13666527e)) (leaf 0x3b8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 26 5 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 19 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 15 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 29 5 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(inc h 38 3 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0xd85a9248)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x20238440861)) (.fork (leaf 0x1d22c454889) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x10a60d418)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1498e2))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xf05d9256)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xb956b236)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x2022043e861) (leaf 0x13a844)) (leaf 0x1be35c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1762744d88b) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe3dc024e)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1da394668c5)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x114e22442)) (leaf 0x1b634c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x15222414809)) (.fork (leaf 0x1c22844e821) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xff5f725e)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0x120890)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0x13365f4bc)) (leaf 0x1d239c638a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 25 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 18 3 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 64 [62, 48, 128] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 14 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(prev h 28 6 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(prev h 37 4 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1722644b889) (leaf 0x144681286))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xdedb624c)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x2b3))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x110619268)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x5d03a)) (.fork (leaf 0x14227c4e899) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xf8dea25a)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x11e88c)) (leaf 0x1ee2dc4b837)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x13c8c8)) (leaf 0x1d2394718c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13a26c4a88d) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1298a2)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xb155b2b4)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0xfe1dc33857) (leaf 0x11be3026e)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x14227c1081f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x131832)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0xd159b244)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x1a228448889) (leaf 0x1386694d0)) (leaf 0x1d239c72869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 13 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 27 4 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 20 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 59 [63, 51, 43] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(prev h 38 7 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1da3946686d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x141852))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xd65a5348)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1a233c2884f)) (.fork (leaf 0x1622a452889) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x10960b414)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xee5d53a8)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x11b806)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x2022043f879) (leaf 0x121e3c272)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b627c4e89b) (leaf 0x148689288))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xe2dbe24e)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x17e2ec578ab)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x113e2043e)) (leaf 0x1be36c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x14620c11803)) (.fork (leaf 0x1822844e891) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x12f82e)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xc758730c)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x13165b27a)) (leaf 0x3d0760e81ca388620a4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 25 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 17 6 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 64 [63, 60, 128] (by decide)),(inc h 32 4 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 14 4 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(prev h 28 4 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(inc h 36 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x2023c4768b1)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xae15429843) (leaf 0xdcdb2362)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x17a2d44e895)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1578fe))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x10e615428)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x87)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x12d82a)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xc05792f0)) (leaf 0x1ee2e45b897)) (.fork (.fork (leaf 0x19224444809) (leaf 0x12964b276)) (leaf 0x1e6394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ea3945a875)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14d693524))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xe75c738c)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1d239c728e3)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x1378be)) (leaf 0x1c23746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1035ff260)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0xcf597242)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x14224446889) (leaf 0x1376674cc)) (leaf 0x1e23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 4 5 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(inc h 34 5 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 15 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 8 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(prev h 38 5 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fe3bc738af)) (.fork (leaf 0x16e2644b893) (leaf 0x142854))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x12581a)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x2023f44087d)) (.fork (leaf 0x1762bc568ab) (leaf 0x1558fa))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x10c611266)) (leaf 0x1ee3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14227c4d897) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xf25dd256)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xbc5712e0)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x125643484)) (leaf 0x2023846c8d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b62744d81b) (leaf 0x14585a))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x128820)) (leaf 0x19e31c61847))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ee39c6b8c7)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x1368bc)) (leaf 0x1f636c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x1005f93f0)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xcb58f240)) (leaf 0x1f62f45d8ab)) (.fork (.fork (leaf 0x19e27c4788b) (leaf 0x1346614c0)) (leaf 0x1ce31c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 26 3 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 18 7 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 3 4 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(prev h 33 4 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩,⟨⟨(up h 71 [69, 79, 103] (by decide)),(prev h 37 6 (by decide))⟩,(up h 115 [99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1b22644a889) (leaf 0x145683504))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xdfdb836e)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1622bc5582f) (leaf 0x2bb))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x11161b268)) (leaf 0x1be3746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2102202402803004)) (.fork (leaf 0x14227c4e821) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xfadee25c)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x1021041e821) (leaf 0xc3d802fe)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12d653278)) (leaf 0x1da3a4728a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17a2744d81d) (leaf 0x1478de))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xeadce252)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xb355f2bc)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x11de34270)) (leaf 0x1c23746689d)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x105e04406)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd2d9e33a)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x16625c49883) (leaf 0x13a66d280)) (leaf 0x1f23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 13 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 27 6 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 21 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 16, 64] (by decide)),(prev h 5 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 35 6 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 16 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(inc h 31 3 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 73 [75, 65, 89] (by decide)),(inc h 39 4 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10d62e189530b7510ce227841b8f261d9220cc177037e0892209c559129a156a200c6c70d9223221ffc8b30a62253429743fd8d72258435b43f9916614bc35481c3076d0fde32488630f890fd60c488b6830b061445b43f38e0a164c22a840287e30bb448482ee87df1bec3c6876a87db1c0c10f418d831a22da1f5c225076e195435f43b183f20ec21f4c8810b710f9e13a827104450f5644688611026226a1dec8b50d8e1b242cf85a710c2217446485d3077717441db43b990aa25b442843b78d961b1411243b5916e05b40c243b38e5a1cbc11243b183ea0872122c0e701d2088a11dc2450486087211cc23b047208721d7cd351a890d0e1a18b94875b0d0c5c943ab86862e421d4c343171d0e9e1a18b8c850b0a1455643a5850a2aaa1d1c28515510e861428aa6873f0a14552429b85362a7a1cec29b15390e6e14d8a9a87330a6c54c439785362a5a153c2a715010e561538a7e87270a9c53e4391854e29ea1c7c2a714f10e360058a7087130c1450d4385860a28621c1c305142d0e061828a1486df04244fc42e385c627a21b5c2e313cd0b9617289da86170b944ec42ad93960c2c15689bc86cf0c2c4dc41d39152074a1b2c76312ca1d9a1abc867082e16a21a8c2bd01b10d3e37d878d0ec10d2e2b1892d0ac10d2623488970be50d1e26284c711910d16115840f0de2100a06ec0dd11610d0e5c4800117150c262e385c90b96173411286dd0dc22322012c8b101b2009406f42f384561bbc38388b905c301cc03742c593e227cc15ac41911690a9e53a823d14ed0a6e549850515290a5654188f915090a165508257154502ce22e80b3116d03265308a5f11ea28d2061ca490186292a005c00b14b62924525811700160adc1828a5b0192282c50d8a2d00160c140848a5b019229745208a43146a28a450c83431411045e50f88f3144103265258a491402239c501400b868a03241828a1d056e283c17989ff05c627bc08b829505360a9c15a82850016350c6a0897e8017002c4c64285850a266a15ac2c513490a9e15a89b285370a9c4e14295852a274a08bc2e113c1032618282b702120b8c1728a311466287c5108a1b141628345008a0313f627a44ed80c9055a0a6c4dd89bd136e26ac08b89a88193272c4e289c701920c221a2c305056e04245228a47146a0d045168a1b141a0d0e4fc89f111c627ca1a0ca35143e23bc510430b8616269c11389a886170a6c4d54309894622c2182ca1104a2284a15bc10905e627f2084c30506120adc156829b139a273c4e389bb137a26dc4d5810913510c2617289dc860b0b8c4f542f385e60b9417089de85e70b8c4f642e593aa000c4eb42e393c608ac4f242e1852a0adc4e84295854e0a544e042a7856a0a9c4d842b5858a0ad44d142c5858a0b846a08d3f12f90b86005898a858b0a144cc42b7852a0ab44df4295854e0a544d742a7856a0a9c4d042b5856a0adc69f8d3d12f50ade0058988856b0a144cb42ad852a0a6c4d64295854e0a544cf42a7854e0ab469e8d3b12f10ab60058986854f0a144ca429b852a267414d82a71a7234dc4ba42a78016260a14dc28513210a5614a829b1a7634e44bb429b8016261214ac993050b22b44c7400b91522602004c0091242002a13ec009123e002a13cc009123a002a12ec0091236002a12cc009122e002a003c009120a002a002c00511b2001a12bc00511ae001a128c00511aa001a001c00511a6001a000c00111a2000a11ec001119e000a115c001119a000a113c0011196000a112c8af11562312111c8ad1152230a10fc8ab115e230210ec8a9115a22fa10dc89d0015085644c800a841b222c005420b9112002a0f9c82b001507be3d0800a83db1e7400541e98cf2001a0f3c677000d079633a800683c719cc00341e18cde001a0ecc66d000d072e3358006839319a400341c78cce001a0e2c519000d070e28a80068383144c00341bf8a22001a0dec50f000d06ee28680068373142c003419d8a12001a0c9c507000d0606222800682fb110c00341778882001a0bac43f000d055621e8006829710ec00341458872001a09fc437000d04ee21a8006824f10cc003412587fe000a091c3fd000504861fc8006823f0fdc003411d87e6001a08dc3ed000d04661f48006822f0ee40014109876e000a080c007076a001207fc0070766001207ec0070762001207dc007075e001207cc007075a0012072c0070756001206ac00307520002069c003074e0002067c003074a0002066c00307460002065c0030742000205dc003073e000205cc009073a002a052c0090726002a050c0090722002a048c009071e002a047c009071a002a046c389001102061a3800880f30d14004407583d20012038c1e7000901b60f2800480d7078c002406983c20012033c1c9000101960e3800080c70714000405f8386000202ec1bd0011016e0dd800880b3049400240578246001202ac1210009014608e8004808b046c00240438202000201ec0ff000100ce07d8000806301b4000402f80d20002016c05f000900a602e8004804f0164002402580ae0012011c027000100860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x22d42d389310b49052e0a588b08127094404942e785ce22f22d1c5a3116916862d088b484ab095445c4637800218da12ec25d10611a563e388ba8cf7001433d438784fa0e1a2f7c5ef116d111e1288446839b00040e643fb80060fea33cc23d02050b1e12c82c684b7096c45c451b84ae146a333c22b00dd00ae113802a83d700140f542e985d222f2178c2f111790bbe17788bc85db0bb445e4135826a22ca030c00300c104de09b88b2827304e445944dd847a13722f8c7cb117514be29788b28bd71f3445d459f8b3e22d2259c7c31175036e06d88b08317062c45b4189831222da257c4af116112c61158402895b12cc45844a9895222c21e9c4b111610e4e2f888b6871712b445842fb8bd622da004c00907150bd617a82fb118d0e0e2e4843485cb22ec40685b30ad5010602083d3116502761c9809d14d2032452f8a6114d612fc4588a4b149e28e41728a1f0166288208bca1f08da288204ec6670706292c524811707062924333809d05ca28ec51183810c2e0b141b5830b0c9a0d9c4da88db136d045e51a8a39022e0b9204eca1f013a288233bc1a9031d17b645b85ed129e17ba099c133116519d63ba845b06c919ce0fd81ff043919c645e837d117a045415340ab815e02ac10e41b58ec2258c3b340d9916206d402680d88cdf2b842b48ae287ef0fdc45d466d8f2619fc35f466b80120e2a06fc0df11610efe113868107c20efa326c64d13910e0e1c18a528c5718ac68546698c563422333c38314a90b1616289f48c2f185c5024665916a105419dc8b50b96168a195c33b0656231a331cb310b9e2cca330c8b50b9213ac2d3465d98921cc462546598ef214c43b18685043d195e1e886ac8ca71a2c0fe87628c5f15cc0af82250c470014111460f96de06cc5b645b5967e2cc44818b32893f2fe43668bfa86670ccc45e447383ba0bc21f4c2cd06620e121c6c3b70c1e08921c2c31512160c321b7c42f07d106ce31188b7036618bc4584341916e06542814187916e06540c3830582de05b410e42eb885e12a215bc2eb11790a9e19f85b48537089c1df4295916a169c4a285a2850b22d4432810989d2167a021c04300ce087206ec6f10dda087a061c8b101ba239407140c184e609bc463400b852a194c142829b05c62a44153838506de002c08482b7060a29c452f8a73143e0d040608a2114c211cc4f940c193f228340618a21143e298452f8a011406030424f88b08187286c5048a19145e29040618a5686df0dbc514838d019228f21c2c38d01920e145208a59001629ca329caaf15710a565668acb0ca62aec14a8abc8ca70b8c546839d074a0e565578ab685c70e54329838314b20b8c1c28a428ca729bc1c18a531492292c5368a6111ee297a1c1c2e3147e28f41a082e5855a2892171c2ad06de28aa156c3830ca6195c17182e50c9a0ab232bc2c513ed194e30b8a068c9b27141f289c6800f2dec0038b7c8c732ed40028bb68c6b2f0c3458bc48c6718cc4588c7f058231f2319cc7d0f3631fa316c8bb19be203c66e462b9176341c2d98d048c4b349413e8d26871334b40048d2e870b0dbc51783890c2e0adc505436f870a1894162836e8c4b185c5044621975222f40ef8ba68c3b22d443284f10b3d185e500808b1405134e52f8a6109a61334112461597e6301c6048bf917f62fb44878be48c271a143bc83c50d4d18463bc83cf0d061a9a307c6430d5d18262e585c9076d178e36785e28bf722d427888b510ca18242d245f5882216a22f3c5a51169179627885a48bc71b4c11245e188960f0c1df45db916216b4224c4490896087a2ecc8b510ce16822eaccc305f233122aec55d033a048411244ab916205140be84aa8ba717442e984008b3b1c3c45c45598b3a22d20cec559033a15722e8c5d50bb20eda2e2c62709fa1562034c26100d2099a2dac1dd05cd06f6459831d0269064e0c981bd0ab516ce43788b48b5b22c4256813b0b5712e4112459b813e028c10e459985ae0b5410e458d86320c6c4634577917219243b986ef10c615d209dc8b1095a04ec25445758e2222e22b5c7c51175158639b873b0449157e3b4893f0ed5155618a890d061d152e45b81ad031114e617888fb05d514d63c487911191135e26a84d711910fb638283ec8a671a0c10f45318e061a0c3b1452588aa1c143b14523876e089431c86ac8a332b9c57e45178f261db228ac4230b7d038607088b08a270b24288c32f0619143e38c88b88a1b0b24285c3310619142622a87050ed1110643a84408a0f10141f944cb8ef2132a281c187116d052e093814b095d1406678825d19e5133e3bc84ce89ff24040c344fb8cfe1da227ccc4904ee312a270c6270c560372218c87510f61002045c08b086222c226fcc1d1861136e64482591915132668884c889b3192445d44cf889e19fc3b4843392da10ca265c45b112e19fc3b2427984f2346a264c2791a31131e2578929096105c60b888b50b92170a262c64d117512963cd83e30885128e224840283a722ec32681d2893b116c44b87668903209c186446b8d8224b435f445f8d4e258435242799a2a09e468b445d8d061c0c31c86368887110c45844458ef210ca21bc701086d110e25489390955083621a85b9041a110643d88c8887f164c2c8821e887b1154249443b8cfe0fba21cc8b702ce061221bc6ff043d)) (q (ReplayFast.packedGroup 6 0x10e240bc3b7044a195436048158c8a1aaa409c4e9043d20463a58c9d0fee32a43fcccbb19951fde3ae861704f21b941ca84c90749152e2a588b68a5f13c4297454b832a152a0b8c1670fba24dc0b847f58b9608923f9c51d0a42087a3f8cb1116491fbe35489550d551fb6198830c8fd7172c2df47e9882a1c6a3f3c5cb084e16fa3f2c8b10f2e22c421783e309511f8e1e586a90fa6047c49784988fc3102c25847df8ad607042f543c187820a6a3eec4f70b9217020ddc1c5037617022d2c8b309d617242d247db8c920476353811d0d5d1f661e584b909311f5e45c864910da15d2215c42b09611f563c083cf082e1814249433986720c320b8c4f702e117fe2ff851e87ab22e420a83d48fa7047c08e849482ab167c0aa85e68fa305ac0b487708f9b17042df84f708460eda392c1df0e4a09823e5c5f70a3f147c2f947c986660cbc35b47c7884612dc25a47c5878a0a6a3e1c5290a4e087a3dac08b011212a23d9c63b0c9e18da04dc2b301360a3a2aec6b70d7607242ae47b1878e0a6a3d5c1110cf11ea645c840f10da0f523d3c13f02ee12ba3d2c8bb10da192434a43d5917219241ea47a3917617ac2f8864509de08920f1c5f103c615aa3d0c609076e1e7e27785a08f3b18fc31b479b859e0b2445d81cf90ca213a0e6c1cf03991e660ed81cc8f2b05ac0b4821c829f053c0a883e68f170b4c168821c8f07053c0a882228efb02c4159828e8a7314e445e45b38b6622ea01bc03700551dde23084b08ee30804101821c8e131eb43d7821e8e0315fc45a46e38f5a1b8632d86368c0f315c62c84f9187a307c61443d591721dcc2ba42fb916e14a423882fa84fb1ddc13e860707a91b7e6518cb48753326463a83a88dbb313c63046db984a30fa369cc2518711b465ff8c14800f001c5f446cf97aa2fa2310cbd517dd0e9e1d386208d732cdc5a646b5966e2d4a358cb0d164119365868b26873f0e7c57e438f871e2b6231ccac115b118d61c78ad28c5f2b04569462d8c1e1b8c631460f87321b84628439986d61b7c61d436b86d61b74613436b86d61b6c60b436b86d618e4600436b800e18d45f540078c1e0dac1cc8007173d183e3078bd686d718b41b586d316c918b631686d1169d18b631586cf167118ae31286b91645189631286b5161d18961cf86b115fd0e7e170864d15d10b861c7839f15a908e6115801304720b821c7c397071e2b0a283c56d02ae18ba251c701081608ac2c5842b09450b0e115841f0a0d075616181d4855b0ab4384430b855a293c185862d14cd0e5e15683970c4a2942280c5010c5518ce319862a8ddb1404376475d8c661bb23abccc119a11d5665f8cd08ea73304667474b997e333a3a4cc9f195d1d0e64f8cac8e8331b41d6473f988e317239ecc4518b91cc66238c5a8e57311462d4729983a30ca390cbf518151c7e5fb8c0a8e3b2fdc606471987462f821a1cb5906851c5e5ad83428e2b2cbc5a14713965a2d0a388cb2f16891c3e5828b188017002c57a470b80162bca384ca4f072d0ab638482ad144d1c265118a3a8713347c1c443a59a3a0e221cecd1f1a450e5668e8d22813b027456e4367813a2b6a005c09d00162b7a171c367158902763848395074a0e7404e82e3151d1c261b38ac88e0f0d9c56343899a420e2213ccd1304f118ae681862a8ddb3404315466999fe19a2372ccfd0cd1140666d85008c673364280461799ae185a2f0ccd50bc10eb663d83ac875731e41d544db98ee136c3198c8289b7136c64746e3989a1b8661b86df98461b7660986db97fa18e65f386358c1e2f4a1d1cba507450e865d183a087372e841cd4621973a0e62307c0070c1e18d45cd8621175518d631c8bb88c1f18d45e3434396d60d0a1c8cb6907210e065b38380874f2d8c1b540078da60e9c0038b610c1e2dc2003c00716fd1b4e5a586d1966a1b3e58f86b996161ad657d86b195ca1936568839f871e2afa1cbca6506150e3e316864d073e0e5c5438a63071d19365578ab08c5b2934312ca23146d0b164db82c4875f26d41624389875e0e243128d2a87130e2469943af875e18b43128d288c5b0e2469845018a0233bc3168ce48a03140467c46178c2e33b43168ce28c2f140467b45e18bc233ac3168ce08bc3140467a43ad875a18cc64343ad89b6324a1d5c3ab0c6632121d5c4db19210ea61d4863319010ea626d8c8c87470e8c1d4862117650ea631c8bc0874718d45e743a187420e8c3108bb0874718e45df43a18c6a2f321cdc39b074218845d743a18c722ef21cdc63517950e661cc839b0c422eb21cdc63917750e6631a8bc886870d0c1cc860f16f10e660038b8687230eb41c8860f16ed0e460038b8487030eac1c0860f16e90e060038b8286d70ea41b5860f16e50dae0038b8086cf0d9c1d1809d15160e6a1b3caaf15690c2e18583a107320e44544430b955e2aca162c3810c2e0b141b5830b06ce1932279c4f311690b3e16788bc88e7339c1998ce888131ebc274858909b90b063cd82c11161100e11584090805089e45e837108e5021e11385e080df08ac043806e820708f4088810288bb000422e46a58456128a252c4a511610fce11583f282e3059c0b846a190ca1eb4427469f94c212fc52f469984ce242413440e388de16141a24027916200a401380e28d2f09ac47282648b4f1d8c49e876a8b4b) (q (ReplayFast.packedGroup 6 0xbba330c8b50c0a1982276c8bb09da15aa37cc6f90dfa087a17ac6fd085a12c2075c0eb01da0bd412245b5968216d458e8b2482371aa40f0811b0449269e0c588ed0309269637d878f0369131e26388b0934702b401542d985b20b6c13049058dde24123ccc2cb0f31268610e859b00550a6e1f0852107860a6a4cfc2c10f2600924cec2ff118d0efe29083be93371dd43b140878a42021a4ccc0a9132d05764598195026905660ac815d118d265e0428666932b025404b821c93270de4654499183ba1a5a4c7c089120d263645e833105cd262e45e833105dd262618088bc88e311c4237821e930f220442c498583be1a5a32fc6870c6e196c32f8696920f099c48382649307022413349818bf2105c249497d91660c744be497f9006000c11142fb85f622da4bec03f026525ee433859e856f20144644055917a042c33c8055056d1e763d6879c92f3116c3bc87628f3b1a0c3ce48dd9176087c38488dc8ef71dec3b982548c9f06cc2e042fb8c320bea22ec64f08b9041e45a81070b3e219445d413789e604da2fec5f70bfa04d24bbc10b0cf113ce27988ba92eb127c60149738d5e04744b7c1e5044910ae231842a92d322dc05388a892cb08b405382b111bd258e5708ae302ae057c1114961857a257e04482608b5712dc2d5495d8266014409a493391620e2c49983d292b719fc3bc876492b30f8c1c5495581d603b446341cd845e076c0e6494f8c3e1f2a172c8bb0c7e0b924a6c79308d21d824a5c257044923e6384879c8c9722e4433864a8fef22dc22d88970bd911ce2398cbd0eae249c3fb4787889a0e4a39fc4730f0e23e46048c1b18061cfa4a4c4730fed18ce23986328e831e1c3a043a991f21e1c1d445e188e6178226dc78709b51c1e1d78706874f20b41d3439b905a0e6a1d0c82d07411c66416871886cf0ebc1b342e3875e0b8a1c7c2c5075e0e3a04ec3af01390dae162882d075e0dac61c4007858a0ebc41680068c570ebc162862a87330b1441683af073118d616283af0c690e7e1d782c5073d0b861d782c505c10e5e1d782c5072d03261d782c5019118961d782c50c4a2c9a387c00b0e1d1d76239875c8a0311cc28046ed88e61bb230bc4730c2d1d2647c87488e8723e43a143ab8f0e0eaa1d6c78718de0eb2229c8f919350de647c8c9c8573114c22b821e836f0de419682b9036e00224a2c1130cf1250e23187050ec124d60ed82608c7b22e410f89350c7a15d24a0c8b50af224fe2e58294927b22cc0ca813283bf077c45e49358dea1bdc10f49318b1e220442644bf94c212fc52f488b9172308427c888a8f9f1c2410f86410f9d24a645b81a7834e062a493cccd196632da490ccc31006331248fc2c5075e0b843378518923b0c7448dc30f12320c4248bc8b7032a0632489c78d0ed924163b987628b7716ec4a885b891ef19f4340821e8b03160445a4303860622f2385c2b1045a0982005c3af0e16241456788fb11ee002a482c367001523ee0a98aba91f332541678c96875f2a0c45d84f315090b1616283d1075d1e1e639878718e123de171809c9063118c21484b08f6322dc04c81ad10610c5e197831688cf119c1ee87b091eb19bc55e48f3917a0774411c32f05cd066e0cd88230b3d0a9e15388bc9007200c4008224824f22d42e5830b024e16fa477c29f054a231a475c77b052e169a2a5c8b70132152a473c6bd033a0eda471c08b085e0992470c1d704e21a5a46fc297051d237631f856a91b70774158826a91b3118c233821e91af013c46ac0350055046625781190951234e45d82250f4619140f386ae91a322041bf826a8fb312e41e587d9092b24bc24a47eb88461faa25dc4bb097a2322467c8b1096e108c256464b9172192c20b8574919b2304497879e8b5b22c411283d90b59232e45884b7084612ba462c8bb116a03e407e84ef0f4607142f348c38d5a1abc1e8880f02651a9621486a48f3f22d42e4879e918322d42e484ef0bcd203e40788ba917f22cc40684f107fd22be301860b0801078635481e10d4d22b61e8802a915718341fa41bf8b3e06fc2d14039807200aa261c8b1085e110a0dcc1b90ab5130626184c1119122a645b819507e9229e0d688b0902b0edc40a8224914b159427b834a8e7f30646178c410e7d228e1db82250c8a1aba415c82b0d5d228619986ba913f0dcc1ae489d916e069c0c2489b8aca089244cc23d043d224e45a85cb082a0c2a445cc290a2b30f4629430b916a16844a085a2855b0edc304851481930ab4064830a9047065441188b491132f645f648878852087a1abc60506ad221666188031989054e570815315c5220e624827f189521fe6528cb690fb0e541d2487995c215cc571487796122c42438c1dd06e209aa12ec25d119115866248561189505d628781750ae921be0ed82e6870713dc1c1486b82c6059410e4869834a0fd2430c6bb12b61af242ec3d90d7520c645b819507e9208645a85c9104120be570856d15c520b65cb84c51731175e59885d716652046440842f06de06e42df473f8e7e181c3a08c690e860eac40845638b8e158a40ec81d117920ae49386ac90530f8c458482389e222ca410c8b5033606542f384eb1165207e26e821e903b076c29c41c18382179a19ec33d0011158e2e688c88243310462b411b8242046c2b14819916e06b40c244398352) (ReplayFast.packedGroup 6 0x25c44ff42bb91621e4c4ac400985760022085c6490a1d041608581050cf1279637789e4921f243c5f24a4f917a34341bf8d0e949b2cac2da4a478822106620c849689371f0c30f85f2892f125c492849a838307140e044198b3e10642d146439172190c2ce4a4595ee160457c4a43863a0c3a35cc37b00111a264c98cba8d0f1a1c344821e874f1ae41d34a41916e06a44df81848d0b11643bc86850ec90a6e22c8689053528fe36986dc91d309a4474826a947b02cc33788b312c603bc1cf4a21916e06a40588184943f06a40ca8099031d282640783108df3087c37c8636872f02cc4588a49097e0b8208bc3970167287c5108117016622c24a5cb13164a2822361c7930d851e2e2298bf08b3b22e43c084170b391d6e2c18585043d0e5e1cb80c9097e292a287c8b90ee6143a233c68508cd1d363a6875b0951177618e8310845318342ee88f082071e2c08140f181e208a41634737916600d4099427b84f61cdc4a54a3b808200fc35643f381160fca012c8b1035200924afc37d12bd25860ee837d12c128e613a807f0d3117b645b85f90bd928de45b85870bd928ce044826294630e0459d8b50945f08bc10e4a2d846228a2488c9bb1949098e130891104c528ae44589ba94530f9c470826700fe088a513c775144d27ce19d89f2944f105c38d43ab8e920eac1d7882d058a183c63343818e920e021d1c74907450e9e3a483a687231d241c847178e921c5a1a1c7490685001e3a48006804b22c4159822d01121a6401283e6944b07742354a239172219c2ba485b90b612ea4d9c44f1365074645c822307ce074412d4a1d889e1de43b6494b9296088a450c32f1141286e13382650582077c36049d3916a105c4e940af815e013401547e5816211443f24a198076057c0ae438786c20e1a50bc4fd0811285634a81e3038a08924c3c6fb130d284e1b8837f10a928464b68768899f1e4c2674235845a08d41b24a0f916600fc49e4a0d889a282e2fc85f290ef2cfc2da866310ed193e1fa84ff0c9d26261db838d079a1fba181c9890606088a1eec3dd08ad24a618e830e91db22dc49488ed1139175e2eb88b494132cf458386b0940f3284652497f860625fa3f2c7e50c4e22c22afc7730cfe157a502c78f11b2087c342876894071dcc2c4494f912e161c4a7497f931225fa178c04505e1280604c88b09047208c45e49fb8196033c28e84e709fa27ea2dec08b0b79263645e8115131916263c684fa8acb16242c5821e8a3713ac2e485650a3527fe4f8884c89a313441e584908e932d7c3068b5c813b1d2404e88ff15ad027604e8aee91ff2b8457188ff159d1bce6088c0f046a1bcc45c49fd916a21942cf445788ae1f124fdc709103d27e622a834493ef186431389f7116d01d6217811880e301d4038825a8473265411c469591761a544ab85f088cb1184232821e93ef02c445849f591620acc01249d3916a219c302858913a5054e55e863911662bac5768153159e18ba4cdc8b7014e065427fc8b709fe0fd206ec0dd133510e621c88b693e706fc112465d98a6315432e8c350da527c611a86ef1171240e16582cd0169130e458879709851c56377871491e322dc28188f103151c5643187a08e231c543888b3116662ca44818b1c93df22ec432856a93db1dcc377876c90af22d443281548f43213c4a988568e8722c45248117019116962d288b4875b1e8445a4379875a0de21cdc3ad0e850e061c0839a86cf0d9c5774749813a2bc21bcc3790e9127ae1bc8caa8c5b0eac6278c6687470ea441682c5075e18b21d0c3a1105a0e8c5f144db87422f7a229c3a117b90eae26d8452816f31ac1d540b5816a02da228c0b308a222c2236c0b308da22c2306c60d11691f3e43187ce939f1dc44e748f981a623e20b8c58102e1037e15882c1057a037c45849d98f0227624d5c23f1355269e2c386a092ef04144bb4787916e187c3c344678a42119a46bc09711ad233646688b4915717e445547258bf218341fa46ff86fe1c92371c6ff0dc51bf62c2840f0eed00de0fc80368473003411c41cd83ea0b2c0e6408787ba021a215c6fd08551e76381879c877f0f1c1df499d998633142ea899c8f57269c45b4241859a1eaa037c165016a090403746398e0e18e206fc775089e1d9a03ec8b100fa037a4f4c01f00320f9a4f3c6410e35036e45880e111e2036a4f2c86710a5278e440885293c30b2c166821c93bf161c42749dd8f8617ca4edc1910b19276620b89d493af0f2c35649d58c9221b438d49d389ca167a2ffc6190b1e17fa4e8c2c91179273e34587730ed1273616588bc939722d420b86050c39272663483aa938f18642ae49c58366061205bc0b70439270e0d98184938315fc4c34951916a25442cf49bf815202b410e47418e821d0a1cfc2e1073e14640a98ace937b314c4ddc45318ca136a3fec7fd1989248e3b986529137125c49184988acf159c44d40ef94c2297c07784bf1161249e4938616921f2fe44878bfa8dbb1b741d445338d0a14ca4dcc793136f0f8c35d49b591621e4c25449b38f261dd43b649b18b7e251c2de49af8afa10b43f049ad916206a406f42f588aa102c2be82f492a325442ac49ab846222e437986749353210c42485a692132c743318b2516750bb645e833105da24244c5493b8f2622c21a7c34f12760fba035c2e700d6)))) (q (q (ReplayFast.packedGroup 6 0x140c45887090c1a15fc142821f0c821b8431b8a230e3622f40ef823104ee0dc434b4395872a0e9256dc1370b3d2b6646685ac8fef22dc2c385f90fed0e4e45b85790c320e4a56ac4ef0776179a569c5c3126e1f72568c90912912b360648a4b0f0f17e43c34acb819218ba3cccbf10ccf301c52b40838106199a36fcca7196e333430b8501072a1b7c1d241a7834e22da36dcc430db61e62564c5791419130e45883e30c4e130a563cca7196e333430b850104f20e2436fc73b0bc2332465086de958b2f44310447184620304133446f88de11c43e18a1695731b3c4dd86d10ba1038604280e0950b310c62b49fb88e22ae23ebc1df0a71056e570815b15c51886310849f1505132666384c88f8b11bc55c4717950a2b822b6ccc312fe33122accae10ada2b8a081c5591161004e0b68013020508e600980150471033e05d80ce88971a0422587c481ab03542c889fa87431c5c1d0434386860e8238cc7170e310e761a1871884f309e41ce439584f20e52394c7d70e512b0e3eb8c2e94af1f5c616436786ce295a04ec09d14ad0e465ab8390935f2bb44d74a1b86fe22f24f6c67f13d904e618581389257241c50d46e9925622e20bac17511711b8637486e0887311b421c4a1f82ce287a4c6c98d1179286650c88b287bb14a41ee44d9863a203c26c845e929f11a44a74ac1859e0c5247cc0cd11f128f62058a3c8ba7174c45c42298b0208a21f8c3f1117925de16689768ba3174444540dd81ba251255fc13b076d2ae63b989128f33315c62987988213042445a4ab7968e252255ac6190af217ca559c45508b2087a558c3b313b12abe28c864c955b21b45134aab916e06a40b38184954f2a9c45b46e58c2e17843724aa99326329465d8cb71996331c30b84c8954f059c51045158a2a02da0a9c153135d29666028a58954b22d427784b3038a1682551c66316752a8616f8cc2953f292c06447438e86045c3d88a3490fb332c6528617196e1404663827910f91296334826b094a099254ec3b71371245615980d104c11bf634b826b11c60b0422146698ba624544ec40f394c203cc52f44c98a02178413c8669073a13241c440dd89e617c2067c0cf01b903de21486fc81eb297c07a80f69537193c30685a289a31fd42688562953322dc3d5818901460c1254bca35157a22cc4588a49097e02ca543c9eb19750eae0c8818e800b28d455e8a870a3200141d5493387b224ca54ac743022e152c51a4a93916e166c1a0497592ea2962548c8b7014e0d02547cbed150527b63c988d913d92a3611680c10d312a2e11680c104d507660f381d8894b022c252430396aa0e4213fccc30606331213dc27f04f524d61b8821d047624d2544caeb135d2a1e51a8abd11661464059882f09a52a162838ae29507300c52c441f807e0572201c41f08050e0659d8380932f18bc28c40dd88aa03722bec57d0689070e3c081c287032fb45a8838117b102ae0558996950314645894a7f8a321ac22acc4230ab121f643e85e10e7719a4264427b8e7609ea53ecc3d14f7300c52c8c289257218c4954a798bf228da53bcae115c6258c128856c94ab30d4594887716aa0e442298b2516761c7c5f88b51180e0e043eb8bd90e522fb439f494996a20e023fcc51916262c9207bc0f7118d036604480d88f330e6c05b874b13261fe44a441c3876e070a379c3cb0d5105d6324886302e919766618a551989090e12187988ba330ac61e865d0de6314a01bc04d012e00da09cc5a30b42183409c43bb8ba20eea53ac6cf0da129ce2bd857d043d29c659885cf1665016e0c2805b0a0529be0d480b1030929b627e84dc94d722dc058881894d313c44a845eb917621b432385eb144d10e622d844f087222c2352cacf0d49299e3c9876894cb15fc45a4a4f916a105c142410990da0422465c77509251a9631a86a48dc3190437045d3882e174a2f5c1e90bd51b9628086690dc91a9628c88f5016516b646585ac881b1034352492b8c9215d23f7c60d031507660ec8a4e8adb15b42b982248ab303fc07e85ab095a24ac46541c38fde0f2c1c641b990ce22d20c9c1930ab2070c0dc48c98c16180c4644a6387be24ca522ca45116d068645b81910342062a52ec0070da104e6279813894b711641e28492949f1af449586c0948b06440d1818a8f8b0f7c3e24a3d8afa1a92503c56d026921a645b819103460fd2416c6e70f1a1da23a4c8b7032221a2162c6dd058a1bce27c8c1e8dcb09e4264887c8c1f1b942644473889e0ebe3c787688757291451e439f949e27ac503847281672914059839e87531bcc52280b307550e8e37980b3148a0e8a162c6f3016629143a483a9105a0b141d7860f18c11cfe3798a4f0e7d247e52280b3123d252652789488da31bcc36847298de61ca226fc6f309bd0e3e059838e86d71bcc0598a450e920daa003c0b3148a001a315c0b3148a18aa1ccc6f3148a02cc3a483988c6b02cc31a42e181660b82064c0b30191146652285188c4b291405986248e1f2914387400b948a002c5828b1a84f3293c13c44c9949e132252cc6f31831295e5228b02935f291458047d78de6306a2e9c7810fad0ae615c89ae8777174c1dd84008feb17243fa45ef88a202c42f74a55860609444014a538a0a23ca4c6c37d1319294627489ee8d6b1ac435a838093bf21944ef49ff90a6) (q (ReplayFast.packedGroup 6 0x19fc4dc89b30d8a1b2c304888d13e61f34301843087ab1ce443d88ae878322ec2e988b4868b20a44da42df81321b8207bc0f7112e19d216ec5d3045a19a416f82dd0d2e129207bc0f711690bee38487a081ef03dc45d419d810a1a6207bc5b50b1e18640ce80f7112e269c23785f90be503de2c7852905f622c407b87c3112e1a8217dc22d0b1e0acc3b988970e2a269c384846f081e0d144ea808b049f09dc34c419d8b6a1924433832f0c320ccc17d819d10ce17a429487a10f521c220cec50f112e19fc3d483d50e2a269c384846f07c20f040ce824f08f50bee2c788970f520bec38a462983ee24a217dc2fb0e110e2621185c284f309e41c44613805622ea1d9c8970765157e100855e872722dc2fc845b072517ae56688b68bbf032452585d98eea288a2dac02b117515f6458861f0cfe22c4234879313720f8c55f457b8d160c3a2afc8b7060a2a4228bc21f09d2179a26ec4290951135e097894481eb03d45304493837e0e9222bc3e108ad11ee47c87c311cd11063f383a487cb15fc3c0891d061e203c35781c30d8e1b243048665028a1ce43058603115e110431485be815708040558770805700ac19888bc876711a428b424b89e6158c2f3419398a602da0c0c5d1016d00ae01588bc81c7136c5f8402b8056064c3b9833311662464197867f116a21b407181810766161c2e983e5052e08fc159809b13061f44125889e87cb22c4234861f13720f8c3c9876d0d8a1b2c09d855d112a223c11285df15a90ece4598773032600ac33f818101c622d42af82c10f2622c41d98231130609dc4ec43b38ba622d20c0c8b7032a287c27f899b0dc1038e19788b3032600ac0c083330f1a19fc3248773116a21b41d980e30749060645b819509fe266c2368a0281c719fc32488970dc61f143e189fb0b2a1ebc27a84dc805722f445a802b0af21864436877306660cbc33f847b0666192445a886d005618642bc832f07ca0dc40c0823f0cfe124c4ec870d04ee1e7c4c280e3116a15e443685f90cc9038e1d686bd07b6038c11244938ba622d223dc8b108d20f8c3c989b90276271c3b683b70bbe23020cfc19f070d0f9633f87730f1a11ec0b8c4f70b922b4a015c181116a064c45988bd116e2a440b7816d0ee225a40d980a710da1924199832f02e208fc1b88243030e00d401583e509260acc46f85d2892722c43c983fd03be12920c0c8bd0302225c33a4181865e19fc45a81930ee60ccc4598181060e135c2bd88b3116e065433f88b510da1dcc32488f1013205bc0b688a9076206cc0b88231092515ee45886270b4e26e43c986090ed211b41a0858110761f3226bc5d31169124e1b885811166065445a886d0c9219a420b869703b60c1439b84f30b422544304848d0d5905c633f87730f1a05c423dc3a507671cbc3f443a5876e205c1ed88608303060448c830e830322cc45a831d12320602114c7c3103d079649b85c283271dcc0c9845b116a26041e585f9082e21b4114857913e622f4071c9d90e5a07940e585d3046e17e4334845b06660cbc1b8867f08d624ac3a8808b156a038c47c87c2849f072c1124229832619fc44b89788437298426b8a5e83db203c18e8612832722cc0f6867f117a22d420b89d910da22dc3b98333065e086c1008203050e0a3418283a50a06061430681b314b6124c24b83cb02fa064c45a85d3046e105c33489d910da22dc2bd89510d3213a41b8898511f22b7210dc32f123222d42e98237082e27643b9864906662474187880f09b2184c08e86af03ca086c45a841710da11ec2bf89f28437086c45a85d3046e105c33489d910da22dc304857b06e21df4159898504ce093c045835d0afa160447c88130b41086e458879307c61f240ef821b116a21b41d9865b0aca2a9210dc3710c4e12920f6ccd30ee617643458a23116222f4486849f17ca2af4171809d00162b3c56b8a35022e18bc4d78b170e222d2445987730d162c1c5888b2b0b6a0c0c1a18721116a19a4624841713b2174c4368c5f116e192419981ed0ee61a2c45a84170cd2174c43688b703f207d418288f10c1a296c1d285890ec6124c1e586a304620dc44c288f90aca210c2f5841883db2f442298bf1180e1ca40f688b50cd2105c4ec85d314ce08a41188371130a23e20f6c5890ec61da461a821b058207b43c9823106e21cac51c869914961a5c47089630112001416f8b1d1212330c65986630d6225241d38bd90c421b3c56186d11882174462b89bb139227ac1bc8cbb0ea61b7c36e857f111a0dac3cf8a6114be134c0be84d50e6a0adc4b945d991661764459891d1179176645a85d9123222f20c9c8b113720f8c0c983b695bb0fcc10f457b916a105c436822907660bd410f857b0f3d260e1ba8982845322d4436872f0f1a196c36083b7075a13bc11489508dc311b43704a67882e21b43b9864908b2115410f84e90af604242d0847b0c121ab22ecc8bd03030c3c40789d90ee6192433f84d9023a060420b886d105a0ecc23d84ef12a1060653383710ba608c432487730cfe184c20b866913b221b44c288f90aca2a944b98181028a17644fc881294cf22c4511c44f14cd24ee23689bf0dc324ec3b4463797da0e9c5ed418f860a06540c740e18c9a2a8a04ac8b1012a0382271c5790fea16a226ec4e309b90e963ba841710da11b4227845908aa) (ReplayFast.packedGroup 6 0x32c50248138b2620c23fec7790fb118963128948860322e43b988bb10c62034085817506011fee160878d04cd1fa662a89ba8fcb25ec45a47d19162265410e804d01851f3627889ee8ceb1bbc33a43c78ce60f1a3e2c8650e12216211cc085047108a62c3821f0e1213a411446d782aa070411245e98cfe2622184c5e90dae0c223d0c8b70b361e823d4cb11165621da3d0c8b7032a06223ccc01f003201fc1f382668ea322d43028a68845f08bc0ed8696812709d403f80e701251cfe1f189b48c4b045c3838ad715122c4c3128aa311691cde45e81db05962632397c80f07ed14de1e7880d0a6d16162c284b08e5b0cc4164831486530ca4188c31906211c3628588bc8de30b2c28546e18d96275a057c21d0ee202ba36ecbd103d5108621084b08db722e437887a88db3295c39886da8da3258c33788b28d8f16042c383408d7b22d443285a08d4722dc0d4886b030919a6364881b0d7918a6508895a8bd3158c36c830889231e041e7849080b3218c02c45df8a66287202cc709109d011602c8045029916d63fd84ba8b3b137c39544ed8f0605321e3c8d704390c063248863060225cc1e3870909d9163e40684f107ed00261bd800888bf1e041e7845e85f7218c17d44e79176203427387af07ed15ee2c789e285ff0bfc17c88c68abf14cc4b940ed81da0b1a287ccd30c2d141e3fe8cc289c722f41b888f286db0db400444d18c7219bc54444ab986a174430389bb016e2aa2070cb071622038445a407d9162039c03e44a58b9617d2249c4530f3111ee07c84ef09c5110621785be800f001c19888bc886313cc49e441f92ce1672207c3b1061d0f96101855e87c3301c39443c183be1ada081c45102050e7e1d3866311690b161b582c486ff107c45943018c921a9a16eca9f0c5d093e3068195082e296a104c0991151001e3778006840f22dc0b780a9030907ae5f2849f14e906e62cc855482bf0d040b6816f01ed055e0d989f7030903de1d88928818f2c444844007917a209c0ab80070b6a0cbc07b8881116e1e343f28a65037219fc45a80c703660fd430684170676124a0abc8bd000e055c2da80f682af001c413832f0f1a22043ba867f105a11b453281b9116a105c06389471536172c2e483a481ef225c2c788810372214a063c1710881026e22c8708805315d438d822d049d001e45e8cd3116603dc5a4832f17ca24642da8c35157a0b8c5678ad7163a0274005849f078213e404d831d0c5224742bd8c5f0bbe1dcc31789af162e2ca4388887706060e8439080070412081c459831d116e065450782df02ba25741a088a900660ec41198073005e02fc267802911620f9c0634007899e292c00288b5160e252c358866312920e9c26d8bdb17e22fb430a8a830e522b0c3958c4118ae27241bc88bb093e2a0c45988b5082e15fc3318867160e292c51a8b4919f630d45678b1d157a1e7c659839f137617443688ca10e7e330c66288010602134c53b800681370f0427c832f093e334c45980f716922f942da8c35157a0b8c5678ad7163a02740058bd10136317c3b9867f0bbe18bc4d78b1716521c4443b839d06061c842298bf1180e1ca4395815f101e136445d8ca10e82055c33f87730c92047435786c510c6299445a8417091a27ca0abc4cf149600144a5894917b22fb45418ac31882315c4e4815682bf0f04197849f17ca03dc5a48bd1157a0b8c04e800b159e2b5c04d867f0bbe18bc4d78b170e220e743908b1d165221dc181845317e2301c3948c5f19a6057c45d85b501ee22dc197867f09f22f945a48abd05c62b3c56b85df0c5e26bc62f8cfb196630d424f8bd1157a0b8c04e800b162e1c441ce8721163a2ca443b830308a62fc460387290e5622d45838663162224244a48bd917da2a0c5618c4118ae27241bc839f1376174436886cf074e1ac428c8ae310f2286432e8ca114a9057e2678a4b000a252c4a48bd917da13e461a832f093e301c5418ac31882315c39589c906f22f4407b8b4917ca16d40ab40c7818e1a620abccfb163a22d458386630d620e9c55c839e8137026c45a88b311760c1c48c89d90afe192443188cd0cfe0f9204dc3c10136334c48c830f116a22ec48c857b159e2af451a81170c5e08b427c857f02ae16d42bf866913b2105c331864910c630d4197849f17ca03dc5a48bd1157a0b8c04e800b159e2b5c51a81170c5e26bc58b8711073a1c8458e8b2910ee0c0c2298bf1180e1ca4395878119f62c1c4668b11121225245ec8bed15062b0c6208c570d620e9c36786d10ba202dc1bc839f0c5a0a1c34c808b13f2057c306866512a20a5452d8a4f12e61eec10f8809100a1e843d9889109a1057e1468b070cd215fc331864910c61e045e8832f093e22cc07b8b4917ca0ccc61a8acf163a2af41fa8503036600bc16e83e10ee222c45258033018a230c52f86c50d9a0dac53b81d703d5055e11688b30a32001454b8ae115c6292c1598a3902ae057c283862714520dfc3f5409b917622cc1e0822d01ee19fc3b988b7014e29944b481b3052e218c324840f101e0c1c35788df01360b0445a88b107c6192420b871b09560eb2207c8b301ee22dc532864910c60f0411689190cfe1dcc4b481b3152206541878287116a233420b89d90cd21a64045802f0ee200cc46186c50d9618241db89f307aa16fa1f0c8b5082e))) (q (ReplayFast.packedGroup 6 0x28d408b815301c20d6434581f90f290c4e189831d0cfe1e523ebc8b70d6a26fc0a980c9022e1d0c5258a35159e189c46a8ad70d162a24571882f10f2152407b88bb0fc2113c3bc87930f8e228a3cac77908b628d408b8abd116a155c2fc85190c5e2b3c2a6889715691db646086f28aaf22d42fc882f10f21f843b688ba8a73003c0068672815f091407581d70a7100d62ab868b006a1864008800f001a16042268037015e1e4c3bc87690f8e1f8441b88bb119a1bce1db86e18de6228a32bc7d70cad1b2e37086cb07961f5a37ec54d0a7a2b3c57184dc8d6b22dc5a4884f1291147e1828ab70f2a031a26ecad715111196458846509ba087a070c8b5160e03844a486b502ce2d1a216c08b085210b445882bd04c5131e064844f149512ae30c851e86a7286c4f8835313fd069e0b381a682ef1a5c37e88b0816f30d46108c29188621841cd888b016e264c3a984aa827f04fc0bb84c68df30324328c4cf14950ece33f83b28c77194431d86f8905b1dd4416489d8c4e10bc2dd486f96522cfa28dc4f70a351d6e5f2849f151d0bae458862705d5167e05d88b50bf21d6c20584ef0b3d217e167830e8b0b27c411889fe84c3240c250415188160982025c04b02a205320f3c1e70961132e3bc858889430cbc0fe830c885717e433b441b8f1a132a096cabb025a2af20dac5f9112e1c142058585094206d218bc40b08550bf633f841a85ef0b2418b40eb81d60bdc17e895490bb22c430f846906891e0e10f88f7077905761118783007605723ebc9570d511afe35f87d6823f04ec1c5811f04491d5e3ab8ac690b721bc45e48558fe629b2248c68b03ee2532099c8b314761abc4078132807307e401c436d8faa181420b893909210ce645983cf117d0cae3398338814b19cc18640a1814a0284195836c909f059c063c8b5160e031a413c8b510ce105c2d1427183ae09c413248258f2619fc50e4813836618641fa47e1901e0ccc18a47cd8e12277a18bc31d062d17c6407855488f317c44ab87bb08f2167a18bc1f1062d1ed606a821e8d6b2c7433186b48f4f0dc411888e08f0f08c4427428b8e122194145476d8cee228a061c04701851cb6345850c8be322d4258863f0c8a087c11284e9079624644a8406b901e1cb2033c80d0be1013645e833100d622c445e833100ce08743e8804d01ce13b239fc2bf0cd51b6635486a592ae1ab223cc47708f21ab233bc8b508222502334c6ef00b11896365885c8c37077c512461583fa144a2f8c7cd117509b60ee82bd04d9175e28281150b71165619882c9062913d6166830c89632434357441d880e107425844d782d205ac33944d1822e1a92059c91f016622ca23dc60d0bf2140a1b3c36715c202741718abd157623f45714321901e0c8222bc82b11851086080847a87fb2a9445d43dd8be222ea1dec52908ad0a963c388b6833f0a940cf42df814e0b7a1a5c61b1591042e08588b8851721544b5884e812701dc04942618e0a204a0f2c1e50b81093e0ff88d68027003c00941eb89a2054a00ec01d00321b42010c021003e1b42092c7050fc1019e031806705cd036606c88b081571e9c0a586bc80df1a2c037889701561e4c30f81230b2a149c50688b48247225c1ee885e8157048c14688b112a6080c100886b0cee183414381a9084201bc145868b032a22d42c387790156116c3bc88b50c1a225c11e81250a520fb43b6878d117a22ec1be82cd020a28a42e9412588b6225c55a40ab8ee202ac11582b514b6049414288ba824b116c44b877907da087c3b6878d024a077c3ce88ba824b257c45e412380de22cc44b845b0bfd01be101820112a60a344bc88bd19660a34101820112a621ac44e8acf169207dc0fe849f17a22f9434583e30f26113c037844f0f260f8c45e837d040608044a9886b050e0a2c146812303be196c13089c50f69048e3ce88ba80df01bc22788bd06fa0a34101820112a60a1c14581df0f260f8c4358909030a06cc42d873e80df19a41fe87c90cda334c41286c50d9624240c284ff149206cc30680c90e7e0aec09d8707044a156404e8ad70bae002c5448b170e220e74390806f0c1a08ac09181250ee20b344a284f3077901be037879307c6119c3f9821f09ea0d2a037c8b3157a0d0451a8a97116a2c1c07088bb19421de425f86250c561ea41c888271242136c5ec83a70c2a18840f587291856259c1278a5b0db20ad467d806f05921dc426b831492f324244584967916a22ec277856512c71c240e08694869706cc0d4813b0695254e3fb88b48943128424b485f87da287242dc7b50e4e0982210c8b1011227d2202c40508411ae635c80c08db322e461086d88a23213c45e82cf0a21209e42f885a8d4b1a94413434b8ace0d2a36cc4f90db1252e3458858928f24bc35e49378d960fea498c8b10b56089421283d2925722d443288cc86770cec45a491988f21aa2486c9250d550cee208833a921306a4435818486ff22cc18e837e8af7225c37d857b12e224c21f4c3e90596087247cc86510a119d644b86748be313c443285f091cf254c2d885e691bf0c7448d489f8d16288a430c4f918ad2166407830e90630b0415987648c7b22d445c88670faa105c4e9845908aa18f2414c67f15390b5e16a82d706b22a4a413cacf11662aec3378996903f19cc28942f185e20b9a066c0cd0176) (q (ReplayFast.packedGroup 6 0x2fa255c8970bee15e422d84aa89a3002c58b8710898f2c5c5948876896b002c38884a9960e2c52253cb1d00161c4c388866316122c5224cc08b1361125645a84170fc90e7e315839e890b03bc079862309a511be1db86a50de504ce415813288cb1aac35484c50ef5110620085350d8110ce33f83a4885f2b84571801d0ae6197220eca1b06e2214220dc46d08b60612206c21f09ca21521aec2c906b90eae5418a59121e1b3a1c9c1670fee22d21c5c52714190dbe31384fd06dd0e1e458846308520d12175c8b10f1e0baa1a9c593081901ee03d8264864f1e4c27d431f813a0d9c1718707159e1d0c55d43138d221a6c35d43118a0a27442714307917a278447942f7892a1262152c8bb09d21e9214fc1f712390a56407831d117622cc302852e8137115404d4281916a15fc473885084f722d430285e4810721ac0414269864e0c4211dc8b90476184a121c881088108ee262857483cb0b3c38641618c4e05820e3c7050b2e1ddc253876682d710cc511416984d21a5c0458a1b0b7105861f187930f8d056e567866f09b904e63d4830282572c1c3d44129834a0eaa08dc325065a231a080c1f7113d03de3c9894281c31de429240978e0a1072036c4d10d61017e1a982628073294445d4035832e0c7c1c340158e3a1c7c4878bf0801f0dc4516400592b222c2000c8b500022924064815301c222c435a861f152e003c1ac8abd116600e4567862f0a322b8c417844d00da025c00a8527006a001429385291162187c02f816f103e22f202fc101076e119433e89b6800b1ad441788b10c3e2b8c226806d00be04e445d8555101e16042f680970bf2223c44a8779000a1d342148532800b2b842ac81290256078432284570912001200ac0970d6a22c4226861f02b61ad42c088b1054a05bc2268ae3012e187c036800f085203dc3c9838b090e0584345811b0aae00520b0c61f090215742e288f682b7040425441398afa1ad2080c793116103de40f88bc812f0f8c458406d916216042e588cf084614ec2a082a502ce170a01cc001149203240a9835900720cc445e40658ef2116c44b85310a4a277202fc11b02d100e635a88bb070a19fc2fc85810cee017c01c4001800222f200bc1170c5d00561f186270f8e1572000c001116900462178797096900161848294800300040648a4b0f26131c0088359157a0b8c459862707c61f1c00a86b5152a2b3c56b8a890ab2005c00080c91496189c263879307c61f1c00a86b5157a0b8c4598a95159e2b5c544855900220d6400240638bf2105c4368420802b00040648a4b098e00441ac8abd05c622cc00a8065063a05a42ca8063023501962fc80c91496189c263879307c61f1c2c0867f0ef201942c085130aaa135c40780f711750196414805f1175018e56784dc80bf219446040178cfe0f8c08086c510521b0c2aa81c7101e12c200ac6270f260f8c3e3882f0ab2001433f8829002a156441783e30cfe0edc11886c30caa079200ac5551172203c0e1400585ee05a434589b903921ada000c01106b22af4459815301c21ad40078097159e18bc28c882f10f222d4000800d000a1a2c29c8771002a08c40f281391175005633a88b8800b17e4417885902d222ec33f87790cee1bca000c1530a3e00040fd85128003054c28f80150d6a038455e8097159e18bc28c88b5002e292c00288b315c22b8c0b0815b001e00441ac806d0d16046c3b8806500c6017c3bc823b02ce00041968307000e22e40cf841b02d508ee3fb88b480db22ec43c882f0042007409c83710476090c0ed869707ce01b445c8a7710da09ec32141e5804200743d3837107ce29dc51486970d8a0b0430d416b86e2030434b4169863a0c3a09cc67f0bf21e3433b8816802f054c35a80e1157a025c567862f0a32004409c80170a2504e63c983e308d2186441787c71051046e0fa81f90a3d005e0fd81ff0a3d003e00780170a3d025e1ac850b06b2054c19880970d1604e40fc8315101e046c45d41398d16054c1ac8331012e147c0fa87790001046e3bc86b50c32160445a85f90cee03de37987dd10662302000c51f00021ad430c8581062a203c45d88b50bf219dc06b829508161e0c27e84e90b8220cc2f340d78b92182437040af856a04e204bc1530d6a0d642858331116a05a40b585810d160ec42fc88bb0cee00e443288cc80730edc3bc8315101e1aa445d83cb1145008e22d85ec80230d6455e82e3116616040088023116e1ad40b6816702de054c37e88b50192045c3a18a4b146a2b3c3138099032a2b5c0c48a8901ae0344571882f126a150c2a4842f03ca172c08b8a350192292c19984c70f2612d4242848701ee0c343f0868b0235008e00880230072080400088bb116a186455e85810df2225c237815301c200d4505404d917201dc140829f04b500e655e82e30b020c1428f88b502a61bf42f5402386660d64186401186660d640088023061900d62a6853d159e2b8c4cb40118022003c0068359157a0b8c45987d706261864007800d06b22af417188b30b02025c46a868b007222cc1ac80350a9a0ccc45a800d001e00441b8839302fe1654026873f0fa20c6c08680ae80732b3c56b892d00721dc422d8779116a17e42ab8a8901c2146431780c914961e4c51187e10f8e20dc3b688ba862728d408b815301c20ccc1ac88b30626) (ReplayFast.packedGroup 6 0xea2355c74113921a7e3a586890c9a332c1ca83a98c2e183a1ccc39918aa0ea2316cc530c591a6e4f587528d2f27ac65e469193261d4a340cc4318b119f6620873c8cef310462c431386261c4a005c00b0e2519ae18987108c9b33ec3ae461f99f61bb2307ccfb0c1d11e6460833b08f117862f088ba82bb05744594335865a1932004c335001114de3028536824b115409245258a4a22e2048ca6f116d020e30f8082801b02a4006408f8122023a28fc51f116102ce17980b2812f162c04b42f3822e0bca1c7c38f151118ee3ef88d28c4b013417f45f397a218ea1f4c625102d00de198803707d20e122a7c7790de50dee0688a4a85bb0b7453f401187b212e400842298bf2116c1bd88bd0b0e22ec44b879b0e0a1c0c3e180c70452153c2f945738cfe1de43b28573133e0f9a1bdc8bd06620e141bd4667901e0c5232ac5870b8b17e4032444d91721bbc2e9437b917622f443285870cfe1de41988315101e10ac2e240eb81d61f4219bc33706f5011e023844c8c9b0ddc3354351810a0d42032c61900c9130640785e8868f141c28c83470981124e5e88be5093e124a2f4c7730bd1190e2e785e68c772f643ad419f8636067a31cc86511b9181e61a860707223102276cc350e7a1cac62084f9183e0a4a1c8c36709da0e42082c2d3020917de5f280e30bed18d64f887868c5f102c46e462b97b62fb44ba4623845a0acc51445fd911624422fbc49f0ccd17d637789230a21142e28589ba8bdb22e461084f9147d052e0a585a08983330c662850712421ffc26045eb84620f9c48343898b960e220a6c3310299179640785948bc3200c3d145d18d2a078c36b44af898212ba2e2c8cd0de5170e3738ab08b832abc254446995ae11a22dcc7bf0f8212c22cfc7e1102d165e3fa85f50449164e54183908b07116c44b855c85272f6414943b395022aba149c353076505f60be897283ef07dc149877c8a6f13c429b457d8762290a2bac73b19a617822b9c7fb12b5149e33e85268abb1bec05e45598dea218c4f344d1959e107c31a84d08a3f107c5678a49146a12fc31a851e8aaf039c58487a8885710ac45a454d889e269205ec779017915263f7833a8a7727ac65d87568a7308cc517452f85fa29fc077871686f70dec0f545278c7e1b8a292c7810dd1147e4588a490d3e134228cccc30ffe3312285cc350ba10e2e1f084ed0715056e08b815b157913ee0ee837d057a28ca20fcacf083d0ece33383b309db243c5f644e58c1a17dc28144e38366187c0c244db86ea08fc13344738ef211ca268ca8111ea0bca263c4f1117512d62938a16895b1dc428640c3916203a40614117822e2a244d788ff002d12ae45b80b1035a0612254c8b50cc628c2253c5fd15b512461d386d114fd11a654488fb019101461bf805112f90ce6302833888c70b043c6800e86a3014c1a844618c921dcc35744338f1a10ca229c8b5082e21b43a8444d866213b2064c0c9151226bc47f8aca883f135c56b89af02b62af456543bd877a22e2206c2f3150219bc55e43bd8c9221b420f85d280fb1c3c03e40b7816e22e206bc5cb01ad0e3e26b838e8767302452b439198122b0a1c5cc090e510d9e6038ac286a7136c5f9401588a600521a5cb3d12910d261b38b1486870d9c58b400b86ce002a04ec09d16290c7e04e8b168627027400540b38166193217ec0b30d610bce0598b12822f045c31c42a1822e1c1a064c0c90c7105a64748168853318ec10f40838b060e2a006c00d010506d6539840c814311840da408f811e028205ac0b5127505862278160841307f44b240d381a6167a04bc463012d069e0d388b683d706c439f406780ce22ea0e8c209116d071e37b835282a706cc04580d1095900d61508034818f1a041de40bd8cfe244a013c7f7004e292406480bd11621c1c04e84a7160e2c5407383a106060e445a480c7129e054a03ec71100f902f60138a49019222c405e83e30f26071c01388b1017a1e4c1f180a3013e07441898333117a27841c241c7838e253c44b846910ba22cc04581eb063a225c19988bd11be07e40fa8491062a278443582f283d70c4c17e829f11790746053846d0cfe0b7c4b682fc817b009c52480c9116202f40f8891d117902f6459894f0179071e05e81bd832a13fa05ecb490e0e027455d81eb09a22c5c1a18303160e1ea2013c027117602f40de81c7013206b43d883f50c1a0ce20e3c15b017a0c7c5a4809905c62aec0ca84b509fe0d0c18184a901cd06f618f8b4909a22c5c1a18303160e1ea205ec4ab004d01f609c8342804f2af4171809d004e2d2405e807d004e054c0d488b312d21be205ec4a706860c0c0738b07162901f60138b49157a0b8c04e84d1162e0d0c1818b070f51009e55e82e3013a01f401380bd0192071c52540bd82a6134458b834306062c1c3d4407d957a0b8c04e8b1d094e01f40a984c70742031c1c8407d8cfe225c064834b1496149c3c98122804f071c271867f08b622cc013890509c9009e4598195063a00fc4ae81bd035202640448027011222e415181a901321de411a883100fa26b405e81d0838f187c2c385f9089a071c04c829903ee0eca0e3c065112e0d243bc86830f86102c0e343b385660a3c3bc89f10765139614f88bc89c7225c5a444d781921c1a1a5c0c90696292a073cb1d0cc621ba03bc0e700ee))))) (q (q (q (ReplayFast.packedGroup 6 0x1e0420b80df11761bbc37489d5046222f413b88708143298452f80ef099a1c5a004c8bb098222e426488b50fee0ce4050843906ca002426788b083731de404b84b70a660bdc27486930d1e27ba004c375046206a44c78aab11e202b4054800904de09cc4ed81b886cb1de437d86530a2622f2050c43901421de437d8364814308c405088b112c222f2050c5870bf21de429880a10935132645d867f117a22d426084d9062222e411884c9116e0ce4432857f065e0b241b881dd0cce0c54495831b06321394228844f0836016c45881b101822642272c57f0ef21d943b187e30582210442488d304c6172c2de44d990ca1bec17a89c101761c22264c4c1116a17e42bc80650d16144c45e44c587961f8c3e986a48983185445e4339867222ca21ec40b08790f461e882f6895f13e454244ad8fc2228a21fc8b90dde14921d1cc29187a1a040c983790da618b41d1438f916212fc5248a3516220e3c28f44058cfe0a3442c854e808f10fc21b840480330064023410d97b618ac0864491855e11c21ecc44f0ab90d461a883a6820706cc08142ab87b224da147c2ab051d0e662f985fd196d0dae1cc836b183e13e4316435181e60bf20cccc3d03310a4645881ad01520d42065c09d0cd502ee06580bb08b21962147c291051d0dbe2c8836e88cb28d42324407959e28d44598abd002e0d9a1d1c3a30a750436086840686cf29fc47a836688cb22c452484bf00d90936126861288bf06c419a4425856600a2203cc350c0e19f435543e991620894498842508a2270c22143dd8f020f2c36584d90d16246a1e6cca50d2e0cf43268395124e183a1cfc0f3073d0ed62db83b881370d9404d871487531924406845e86cf28d41b38a7e82471e4c33f812283ef08b40fb437f92ae115a1b3c82f05fa14bc07f84d2869b163408d8314868b0584525433d8eaa32ca191c29b0f690c8648d831915190c2e45e8cb3133a1a7a17fc4d305f90be625b849685e3058441442ef8ef208d611a857282b70a840ad42d5984222e435882d485db0a6c0da42df8e061a8216ac5f709be0132169c34901cd0b4665b8279199a0ea2163c65101910afe3288aca809b30d427c804c854f194426b42198f2e0fa2075c0e301d508465f28bd10f1617cc0a041d58c1e0e520d3c60d0bcd05065ec84ed0c0e1aaa026c72b043100de61e8a8503260e6c34f401380260b2445e40138cfe08a402688b3116e06540d3857f0026219c3778141006e22f42ca850d101e0f9445d86490ee604744d485a70c7620ec21185cb1361050645b8141116505263c9844f15b105060a4837f0f5605041c2414b84220b1a038c6270689004e45e80130d161432009c229009a22cc45b854b117222f40ea8331033e15fc1b88231006e004c11488b7117a05b401b816f095a133a009c7ab15220d04522835d036606bc051809f08da0bbc45d85b30f26179416a8013117a0dc40a3885a8027087400984f313de1a540a5807083ab0d6416982d11525068e3c9844f0b59066e3aa86de83331a2466586170e6226f43a08ca50d3632dc26440758f1e01d2061c407061502060598a30809b013443386ef05da22f411488b706620b241c285950fda203c345857f0ee60b7c1a084e50b4a224c2f4404d917a0b2445d88bd009a0cfc040868b0619020602686710afe22f41b882a70a0a0cfc1138229116e219445c823105da00dc1ae8209101a1eac1b081b3035e068c1c480810f260b52040c4f10ad60f74038c4c503a9013645e8229116e219445c823105da0dc401b879306620d742ca83850a1a1eac1b0868b036606bc0d1857f009a08a4061857f116e0bb43d581a3035e06cc45e850d0d16165440788b904620dc41ae8361006e1e4c43284f1108620ec0f1806707ba1fac0dd84c503aa0afa026c04d109220fc16a88eb014e080454885030bf6066c30482b505e2020403880c10642096c0cc832285e322f44c586bf0bae0f7c2148708809b08a42bf88b705da1eac0d181af117a14343458595101e22e4118837106ba0d7c1b080370f26219427881e300ce0f74262833d05f20bfc06088ef009a096c4bf82b505e10cf611488b70f5606cc06188bd06620dc401b82bf05de208428142f18b961af2177c8bd103a0bbc088859a85db08a445b88bd02de05b425684cf006d0b5642488430f5e1eb446c8760857f262c2828389076e08941ec86be8447108c257414b8b96052a0eac62512fd074e2b189b0833307540e94149916e05bc0b6857d0762177401f82d5134205243d040c3916e059c4764037845222dc4588099035a030c2a588b3117a219c40c81890afe05bc3068665104200dc2608594821b127c1b340eb893e0f82061c229116222dc0d68099076a20640b78359065622ec45e8331045222dc458809910320d641aa835b035a05bc2c0818903320ed445c854b116617ec2e7833d11c2030c15f809304460bc408681db01d60bb219ec229116e22c40d68099031218342a588b31032160430e82b50bf61724278885710ca0cc41a6835906b605bc3c68595006e0c34407868b0c1211941e683eb125a18344108155102d0afe15f833c8507308445c89bd0fd2312462588830da60a0c24886dc84331d0435742138432084c076438f819223ec1c746af82421aba358cbe5093e1c82357c74b1392193434482791996) (ReplayFast.packedGroup 6 0x178434a880f10122034402813709760f42088c18503a602a4056830713c2044419541d3899e22c20e2c44f114e106a05ec5270df602f422c84550aca0a2a0cec779082202dc52d856482a7199c45141398466067208eca4503ba22dc25082b103fa0b3c481832912360ee40c2831b143606bc545411b845a236c0fe827304de163448d40fd917a077419f82e881f715fc20884b70846172c3f5844704ee2342077c8b10712154c46740b98ef20f2c07784c480d70f14354400980d6225c00440b781ca03fc523406b801222d40358843108e20d445d84ef0d2a07140e0892f0b4101ae45a806b067222ea035c0b70012211403580fd00d622d445d80b70012210c41a8a211162128c05c88bd059203ec47b894b09d200e40f1868f0d1a16ac3af82f681fb1de421c85888173185445e406b916a22ec1b280b7116e0684118806b0ef210e4267867f0c5222c41608aab0352081c4788983015a065c13782730b3222f419a834c80d722ec07e88bd016e002451088b107c622d41b28847106a0b240358451080a08c41ba835d06c2070c1648a21116222dc0d080e501fe104425b84190c1a062c0d981ab02a604ec1a682c104de136a035c23106ea0d741b081c30592288445883e3116e06840c281ab00d60d3405c82a90cfe2a2c3c983c081fb185445e40b7916a126c05b40ef887a14ca069c779079e148c17640b78cfe03bc45d80d30012211c41a88f10c1a0cec08d8009106a034c42388f10c1a0cec07788b51176210c3bc82f5111a224405b83cb098a116407e85f1059222f205bc0b70be20b2445e411b917a153c16487e1086503f635486a7061218fc28b40ef8cfe002406988b511761de44218847106a1b2c07788b30c0a019c27886450b2d03be45b8779108e20d4478860d032e064419d8365046220ec42386f3042a201445e82c90386199c19683250236030412c82af0d32224404581d281a722d40048845116228f441d8843108e20d406980ef11761de422785330fb213a411281e3117a0b244a540ef9162133c3bc88b5116203bc22787d881df22d40048835108e20ec45880d31086211445d80ef078a11ba077c225147a02dc0778615117903be45d87b3043e13a434a81d9117a0b243f040d38fd606cc2a440c788220be205bc8bb0f46089432281e6810f047431d408181de22da015c5670a6d00462e0866f14e22af40404009916a004433f80090bf2161c0324009917a22d40698011001219fc3bc83ef06e22d2445b84cf149622c462f88b5146a0a844788b070c1a065c0c8809d010e08c40e1835d117632842d9849b018e2b3c0ad8139186a13e424f8be516922f4451a82a1160e032c1ce87210f160f84395867f0ef21b2c2d9823105920dc4331857f0676153c490880d0cce334c55e802b064a0cb408d8c2101ea0304157849301661e644c18a310e2e2c742f98cb314ba02da069c3391175031e33f85e50afe0cec2a7408786ca22ea008c011010e22cc22d85fe810f22d400880871176031c2c385f910ca13bc0694087810e160c00840d381a6258a07cc527018e12d421b82b90f05021e45e88bb116a00441b889ab06ca161c30c842b06ba0d842fc8087056617bc22d8a370252117c1064087896a048c4584011917a22d400883391175004611f8011154e22c404380fd01f20dcc45a82c906ba16cc45d84ef104a01bc4248859142a212c45d89470ba1040e51a8c291856308436e83a9074e2af417e408780222a9c45883d90cfe08fc0048011154e22c41f18373116e22d4164835d0342021c0e183610206104425b821908a2125c306818b036606ac0a9813b0582136c137834c8433004455388b5116212dc208847b0872125a07dc8b107c61e5c12988bb0a4e08641f580fb079612e4155853d0a8e150c20485da84a7039407f83e882070b2455388b1076e01ac3c989b6810f0d9445d406b80de1202008c0111179016e21385cb1361004645a857f117624ac45a88bb116e0ce4432857f04a622d445d8157001200446598cd3116a22ec1b2823706720b240048be516922f4451a82a100d6056c18f80e706061e2c61a837106ba2c1c1af836116222b445ec85f30c0e021c45b80b10566061402d80d10362099c137834c810f19fc25f88b5010e002424f8be516922f4458e8a35054222d43318313073a1c84035815b063e039c181878b07c222ec1b284f90e5632841cd8b0716222b445ec85f307222194567857f1492119408183a70dba06043448755185630f424f8bd1146a2af40158c210da60e8c316842f10f9094e45880b111e2061423d805b032e06c419d83b7041a19fc432857f0aba261c17a845908f1083633f80b106ca08dc164837105660d741af834d017209bc1478471130a1de43ce808b010a11bc0928771078a22620e1c35f06c60d72008c3e30afe220425187970a4e1f9c1b788f7089200441f540879176219427880d5101a1d44043862e80571bbc12981c30056199a035c8b5117a22ec4328a6b093622c4313857f0e5a01ac08183b70de612c43c289250efe191431f88150b560aac2b7853f0a8a15c42258a17110e08320ccc4af139230d427c8198893715fc49588ba82070cec306847b0206062a1b2c8b9082e10fa077c9bf035a061206fcc3509f21452004c8b5001222ec26c86151179002645a80090dde)) (q (ReplayFast.packedGroup 6 0x1c60048581116a21943bc82f511020ee402d82cf0f5e1eb43848ab30a6601c20bbc4fb117903760ee832f057a1de418689e1009e268c456867f01b905a635582930199055e45e81dd057a098c0178143065e1de427a830d059627844df804f134619fc31486b302ad050e0ff814282af22b432b414780a6077419782bd0ef213d4504830d0de2088433f89e1137e1b3445686a88287050c3394141818a133c45840cd986a13e40904091889e22ec3bc88b50012160437d80cd062e1c2404840c5818a22ea08dc1b3034a03040b440c5818a22e404088bc818b002445a8581112e0b7c2fc845b10ca07f428887050f862ad2040c8b7116a21940fe80090b020cbc0a0826106720c3416783b91436020445b832f0e9207ac08d4081818a02040c884fe818b22d4458844f0189050e01e830682830cbc45a886503fa00242c0830d059e22041dc402b89e218143f98155005504de088832281bb08843668656819f033c06e412f946a22c452484bf05f9047661a85ec81fb03f4426408393920de4650811c8013002445d406d912e020a004c06d001222d42fc85870cfe019205cc8650b0e225c3bc86fb01761f3424e88530e460492004c12f00da116c0048897116a17e42c38865089a0b7c2bd84b5156a22f405c85290f860acc11683ed024a0b0c20589df10a6022c2d784210dfe1a642d48225076e09dc3de87b90cf5020e0418122825f01b44588897116a020c09140378e5600da08ecca50d2e0cf43268cb305a101b603688b48223203431f861081fb25c44294047808e087a06ec6ef01760bea069c6dd074502b652588b1003a0e7a008ca35002102863bc88b90c9618f40034011802202842e040918df61de445d88650ffa128c2a68473019a2234448868b0d0606e4299856509d20ee434a8873117a0cbc504803903c61a3c11285b505ed01b6004806d11761de443282f50afe22041dc87af0a66130c07d88f080e30f142bf85f10fc60784495822480df0bcc568404d986a13e4610849f16922f443318a3505422c74189839d17ca1c8426f872b0e82045c18f80e70606124c09089c90d120cf4026864d1986331444283951002134c30782f30c2e2b441cc8ccc80db22ec19c844d0ef219fc03681a100e2024445e837d059e19fc267879307c608b4037885f061a0c6c18c832d0f9203040ef817704d60a242714091916203ec478407180da22ec069867f089a1de403888b1144218a416087910f12024445e8805101222dc0d48185015a02a4478860d011221941be89e104c6076c52089450afe092a048c071116222dc45d806d0352061405680a901a619fc3bc8a210c520b04478860d0112113443288bd06fa278413181df03b61e74520819d01ba153c2bf81c080e3002445d886501a601b426780910afe0ed4038406d917601b433f877901fa03ec0c588f1036622c43d782cf0ef219fc365879302c204442bf83830fba10a441c883d0bbd0446256882881fb01b424f8be516922f4458e8a350542198c189839d0e42002445d8cb30afe1de433f86cb10ca32841dc887510f603f400488bb10ca15fc1dc887b10ea01b424f8be516922f4458e8a350542198c189839d0e4232cc3bc867f0d96113427c8c351942044445d81570012113411688650afe0ee443d8875143622f4069867f0ef21e4c08e880f1012201448d84bb051a0bdc15d81850d3a186c48a411d82c222ec2bf867f10ca23342a741119162292c25588f102b6183418f833b160e24ac07389211622234c1818cd315a22024402878b17b217cc10d83e10c0e040c395839b01be1a7a07ecc5f099e22c452588f10c1a0cec583892b124202744698cd301ce2024406880506062af410d878b05fa02cc1f0834b042103ee2bf86cb10ca183419d892b08de228c1e287bb0e12102c4fe40d38ef219fc365886508a2116422a847b0e1215fc19d892b044a11bc22e8477050a087a036c8bd01a622ec036844d09f6133c45840d391760ce403688b70342113445e808183fa09a411682b103ba0df4197891b11d2046c18d81ab0d7101b645d88bd065e15fc432806d059e12842f8830d0d1603ec478860d12560cec2a7406d801222ec45e88b700da0cbc6698b4917a22c7451a82a10cc60c4c1ce808102b60c7c0738303002a2b3c0ee8cb30afe0ce4226877910ca32841dc8a1b018a0af447881eb04c618340c8808b00fe046c583892b067604942b6871718be2c445688bd906a60e2c0a08ac5074e29fc15f867f0d96034c55e40fb899e22c2077c8bb0f5e331449087b90f6e0b0c0f688dc818b22ec432857f0772286c45e88b10ffa133c4588627065e077445d844d0ef2219415881fd045a1c2c07d8a0907c6022c22183830e9e234a036c0091176116422a870919a630d422684f916922f4458e8a350542198c189839d0102056c18f80e7060600542278a4b067211440c288b1057a22f40ee88650afe0ee450d8263018a297c2688ad117b20d4c1c5872b00fe22dc0d881a51966328423d8b07067601b42b683a70c42181c08d8c5f0d55020600488bb117a15fc19c844d10ca22dc08e80ef059e07942aa81fb010206b426788b08103062c09782410102074a077c0091176219422688bd0afe22dc19c81c5023a0ee450d887510f6044445d8779036606b40a1814701de22c407e87fd1006) (q (ReplayFast.packedGroup 6 0x22d43318a3505422c74189839d0e422c1c04e80e706061e2c1f088bd19a630d40088867082e1e0400485810c920ea41ee879f157a158408b872b16222b445ec85f30c0e01bc5a48011117a013c6598bd1007a2f9445a8a3505422c1c04e80e706061e2c1d48abd022e2c445688bd90be60e4430383dd082e219c00485810f3e1584324849f0cc62c74189839d0e420f846698c350f021bbc5138425005e0fcc0358a4b006e192443386ef144e19fc20b879f0f02203c0f6846101ae1bcc02183d5104d00de48d820313c20c541988acf080e0e9c36e8c2b0302328461e872b073600dc1e6842f0cba03cc1b5406f98be133c377867f144e033c0298a4b112222344de8c3d0206298452f84d302fa07bc26a8735056d01ae3cf83e302c20eb411281cb0cd9013e01e849f17ca2d245e888b50cc628d41508b1d06260e743908b07013a039c181878b07c2334c61a80110f0222c41c7836d15a22af45ec85f309da04bc30383a70dba06041bc88bb11623284027405393920de4037402b8ef222d40048581079e181421e802a809b22cc30283cf0cfe1de4432880d09e209ec42b83f8808b114433f87790a4e219455984ff09d218344fe85e708ee0eec36c4011808a004437d84cb08b219fc3bc878d0a1222d40048581110222ec021c8650e120ee2008c8b909f230d401e8045099e292c62f8c211692127c5f288b500122f4451a82a100862c1c04e80cb073a1c8426f872b00a622cc55e81170f522c441818493019a27241bc8cd300d62b3c00b80110be628ac03740439966010c55e88bb19a63284026406f99420f32035ccd3116e058c48088b1066e1cdc650886b137e03641fa8869055e065c18540538ef222d40048581079e181421e802b1175013645c803d18422d2451a82a1022e0c7c2ab83030926033427c8c35093e2f945e88b1d116a198c189839d0e42137c395804518be27241bc84cf14960f3402686ab1456224444685190a0e17cc10d806e8087010c45d4045917a02cc45b8053016213fc004816302ca1dc448d88bb101e183402288b50b0201ac45a88650a4e00242c08411016e0a14559406b917621943bc867f017a0204448888d118a13bc0df87af0bce102c1dd806b11b902ce45d8009014a00f445a804500121604440805b10ca0242052c581125502461dc843301020b3c3f040818cfe153a038c8650ef219fc07d83b880a7130c022c8b9116e002402288b300e202c43a4805302c6059427f8771032e22f404482b3036e0c82029c8bb117201c43bc803d0cfe1b2c27c8c3518422d2451a8045157a045c150831f0aae0c0c2498121116a22cc669808115a217cc61480df194200f424f8be516922f4451a82a1022e0c7c335839d0e42137c39585570606124c090839b116a32cc3318b1d009e0f3434f8a4b0cba014c0798ad105c217cc6148c3d0c5a1b4c36e83a7160e0d9a040ca3500a501c645d8045157a22cc6698ca1117213e461a803d18422d2451a82a1022e0c7c45884bf14920e5c2068a4d0606124c090849f17ca2f44335839d0e42137c39588b507362c1c00885f31852037c3bc88b10cfe113c3c986cb00e21a7c659407191620f8c45a80090b02331428c8921082204ec09f80c70d7a18c445785b8809f19fc0b086cb1966013a015c8650055012e322804a805720341e787790cfe04440f0802a80a7045c5838b10809f248434f40459176010e45a8605079e1de421e8136807b22d401e8339117500f601e87f7116900f645a803d0086116c0048581117621b402288970be9010e02988b1001222dc021816502c6013c45e405380a6002445b804302ce22d445d8091077a020445e40538086014c45888b502ee113445d4053916a014c22688ba80a700f43c086ef089e0c9c00488b70086059c45d80811179010e45b8009008605bc0b6881f1179010e02180711175010e45e88b70012010c0b7816d103d010e0048581116a00f4029832f116e1bbc43384170f0222ec324844d13b209dc26788b1008610741678ac10f5a1ebc18685f103da2acc34584610fb61c24201879f12dd010e15e8139065e010c11784f5137e0372029c03d116a22ec37780810ba5012e31f802a807b00f43fb88b4807b00f4004816d02de19cc28988bc808b00240b6816f0ce6144c45e4043917a07740a1802f04c500f606288b5001222ec3fb8339028200f405c807102c6059402788bc807b050445c817702820af445a88bb0fee219445c80090b0222f40ee803d08a2116422a87090772286c131802f0286037201ec8b51176031445e832f0fee050443288b9001216040ab8a1b07720b3c186868b007a17145a4403d916a22ec19c80c50fee00242c08865117205040ab8a1b07720b3c2f88779117a0cbc186868b0fc60da41bb8bd1163a28d41508663062630846508c3509f2133c0528a4b116a22f40ee832f19662c7451a82a10cc60c4c66988650ef200242c08bd1045206b4029829116920e740a3868b03fe19cc021823d007a2c1c49585f1062a0fc40258823029a02740228a1b025a039c24283b905fa02cc18187ad06960e9c00a8bd905262b1426f8c2915661f8c32e8036814b056c18f85570e32292c6598cd318be0c0c00a84df0e562b0418d831901ea13440778ad102d1013e339832f123602944e689e1137e013c27f81311345) (ReplayFast.packedGroup 6 0x19a006c8b50fee0034000804f117207dc2fc85870089003645d804d157a22cc000831d10ca2d2402788b903ee22f40e6857f0cc6334c58388cd00da011c006801705821a145a4804d11662af46698b0710ca15fc466806d117a22e40278001039a0c740fb8663008e003400b82c110d606a42bf82df10ca19fc4ad80e108a22acc021818d09d216c40d3400d90d606a4044837d021e25dc0bc821d0a72173c02b80af0019005e45e88b90002013c0fb8663008e0df4044826303ae06a400b806b145227c405d4017917213e461a8c21146a0a8408b831f00fa01943d483030d62137c3958b1118be2f9402788bd003a005c08a8018802f2b3c00b85c10bee03340418a2b0c56133c0564047917213e461a8c21146a0a8408b831f00fa01943d483030d62137c3958b110cd6317c5f2804f19662c7456885f7019a020c515862b074e01bc00d801f04fe3284023406f946a121417e84cf149501b64598001117a07e448e406b86fa15fc432806b14521c242c285b7024901ae50986351451019645a88bd000207c419785dd067222ea026c8650afe181402684f10816049438285a90b5e03f2027c8bb1162133c45e8001053e0ce445a404d8afe0b7c191404787420b52012c7750dde026a008cbe501d50026000891d0eea0402000c0090b060002004c009004a0e4c45a8001004a002400888bb0b0218643ee8833119900460048001117a22d42fc8581008a00443fb40458cfe0192008c025001205b40b7867f0ee20042012c045000222d42fc80090b02011c45a80250fed011e45c841710ce06fa012c8bd008a095c00088b5001216040c1817f004a22d40368000804b22c43bc804706fa0094044845b112e08d2023c8b104ae17e430c87dd0706286c045867f00ca27d43114045916a1fdc45a80010bf200242c080450cfe0192022c67f0012011c01988bb000222d4004817b0bf216040158044808f22f40088771045622ec0048001116a160425a803d0f0501161db877906fe153a01ec89705bd004645a80010bf200242c0891b101e22ec01587790de500060048581000224ac45d40019176000401e800900220d6445b88b502ce1604023867f0089011e4328527110222dc20885cb00561f9c2d0860d036613a40c48451008e013405886fb099501364588797096e298a022c7790f1a153c365859e8057104449f4001916a00240008581009a22ea000c8bb116a00ac20b8045001222dc008816f02da013c4468891007a19fc3bc8cd3117a211441a883b06b20d5461a849f17ca2d245e88a3505422c1c065839d0e42059c04e80e706061e2c1f08663163a160421f86cb0752276427c8abd000209dc035872b00de2f642f9822f1496317c30380b513920de403881ad0bca22ac06b882680e32b3c20383a70dba142c6508cb3186a22d400488b70022059c3318b1d160e2d2401e849f17ca2f4451a86890eaa066c6528cb7199a1b9466385190a0e10bc10d82c4805722ec45c803d169222d400488b70022059c51a82a1160e027407383031842124c0668c35093e2f945e880cb073a1c843c583e109f21cac2c0816f02da0d541ac8045107622f4027806f18be27241bc84cf149619fc3bc8cd3196620d44218663163a24ac365802b157a00042f98a2b150e066c08e86dd074e101c17e85e514c2297c26688d280df22dc33f87790ee202c4159830f061a216445d874900f20c6c19680d7093211c2027c8b70022011441d800906b200f445a816702da05bc2c088b1099e1dc4186849b0666189c3f58828808b00f40048011008a22c433f804f0ef201bc377876b0f2202ec070835906b60d5445a85810dde105c33f88bb0c9210fc4ec87090f8a09dc105865f130a087c1528a4f007207cc301860b0fc21102037c8b9007a2d2445a8009116e00440b38a3505422c1c04e80e70606308424980cd093e2f945e880cb073a1c843c583e109f21cc40278c5f13920de402288b10cfe1de45258cd3196630d43318b1d1176328401586cb0d122af400085f3145630a40cd8199023a19741a886dc809f002445b801102de05b402288b106b61dc43be804f00221bbc00488b702de05b43b8835902ce22d418688bb01420ea4126404f801200441ac88b7117a05bc0b687710fda011445882b3149632cc1ad83551172308427c88e10f321b445e8803d17ca2d2445a8009116e00440b38a3505422c1c04e80e706061e2c0ad86b517b217cc1c8849f01960e7439083e109da2b3c0b7816d0ee2334c1ac8c350cc62c7442c88bb093600ac0408abd080e03fc1d384d301a50116004801106b200f445b88b502ce05b40b78581099e1dc4313882502c221043ee8481105100de3bc843a8023004445a83391175004645e88b70012013c0b28163002200dc37588b50f0216043c6806f139e1dc421d8891111a011445d406f9176219c20b864907ba246c2e1880f07f9013e01e88b5001200dc008886711761604440805b014a024201bc037116a0ce445d4037917622f445b8009006e05940b18901116a00442c0804f0c920df443384170f0222dc377867f089a289c13b822f016a1c9427f85a30b6201c2027c8bd0c9222d443384170012160445884cf07c61dc448d880f07fa22c432488670f021bbc33f844f144e1e4c040817d028a0f4a01bc8bb007a127c5f28b4917a2)))) (q (q (ReplayFast.packedGroup 6 0x21944b481b31942029c1a081950e020cc4659896d111a22443af8745008222c400688810086204416787eb02a50106066839b008e203c50488050cce2b04143820313c20ee420e802f10ea1a64034804b04ea053c0ae813504ae01041db8656808f1d143af8891111a22ec43288b1015613cc277808710721ef41568046810f22ec277849f11621e4c4328ca1077221d405988bb198a141c3e0804b010d02ce03780df14f6308423087db071a1b2402540ab8e8a1d7c446849f11621e4c65088bb015602cc53d8c210c921f6c1fb838d096620e40dd40ad812222ec43284f1015902ce458879311221d7c3a280ab016622c40218811114502ce06f806f068e24cc49040b1916622ec04884f110ca02b2057c091099e22c2056c8b10c4e0e1c056409d81aa0272056c8bb101a035423388dc80131bec004406b986a1674149806a815310d450d8a52814b127c6108a7d05050036440800c814321943a8840b0645027633f80f708ce087a04dcc5f17ca2f4424f82c70f161fc41c0807a812308a43d883391175020e0c98082811f22d4432857f04f5020e1cd806f8d121a44037407b89f230d42c980cd13920de453d808280d71d043a580cd00d6272403d8394810730f44de807c80df01b403781d480fb2a1c3aa806b072a183c0388ca110fd01ee307868900d9001e61e8067137a0e5443f800680f301e41a1404d876612a2003ccc70ae9000e24f804e800322ec00188b1000222f400388b50afe189c164886500f60f8c3c9804d0d16242c18a87c90392228203dc8b1116a0544432857f0c4e0004026892911660354191829b07da1a1c3d687b280f3107c26b846880eb33342804071999a143a037cccb0c3d01b6665850e80d7334c326406799a618ca032c3e10cf9015e1f0872a80ab0f843984053875630aa027ca83185501360a488b08097088c458404782660002022c1a3116100ae01588b4808701d445840358b160492001c001000e000c45e832f03e20b2418640178362023a001c8bb116a000c17a878d11021bec01a829b098e18142bf886501aa1f143848323094a1a1c44688910532196c235801190ca15fc495827b044a178c36a8562800722ec45e80070022000445a87f7006a0a6c26386050afe0b2443280d5125600ac4fe827b07da0ad420585cd0b8e1a1c38482ed0f66159c112800307b60f2414a801702de05b42074017917a08c41b882c913320e1418783330762005c4bb805507fe077c40588070a6a1f2201ac8bb000222cc00388b50fee22f4164892903f207d4182829f0cfe00d41a7889711e20c7418a88350afe183419d892b0f1a0ccc1d24035917a001c1648011000222d43fb88b3063a0c541968325125207e40fa8305006a08c40e18043117a000445a88b30afe0a7c2fc8044808723c40c880c1118e0abc14e813901e208744bb800e803f006c03f856c803b0ad4330401b86e21754248899c802f0dc4231800f07ce0af44c286b6802322ec45c88b5082e22f400382c90002114c43683850eea1bbc11d4007916a005c459800711760a6c00840179176001c45e8001053e1bec008845909950046440857f05ea010a006c57f11f10026440857f01f9001e45d800d000e1bbc2e988b4800f001c45b889708b629e445a4007917622d4006841710c6012c000801b03ee003400e8675169215fc5f288bd0012292c3318cd3082e218c3ba86ef18be07346598a3505420c7448e867f160e114c495809d157a045c3d48b1100fa0c0c3588017163a2b4407180111942007c16088e50ed2142422c8709083a001c00688630002006c0fb86ef117a15fc3ba801d0cfe198c0048a4b063a247433a8b0708a624ac0e68417002e328400f82c10a121da422c8709083a2d2451a82a1013a2af408b87a9060601f43588b1115a200445f280e3163a07e46698c5f19660b344f08539008e2acc08484e908ea168453085cb05fa0e9c0868cc30ada0b6c4f4807a800f0c541988007080e091c12483a704ca2a84086404b8ea222ca023c6ef0c82156413b865e802f24740fc81a9002e21ac0c580a9137e18344f08113020e19e200fca3505420274006867516922af408b807d0f520c0c3588b11000207e45f28b1d15a2004400f800d0cea2d2451a82a1013a045c3d4830301c6006c66986ef18be32cc45e82cd13c214e4042813905b209dc6618aad021a191c17f83a6803f0c541028006803b0034000841710c622f400c8751116500660f8891c8013006400488b2803722f400088b5116200343778775089e040448e87d511650066278857f06ae172406a8605038e105c3ba844f1196226c1e184bd0b5619a438481b5111a22442ac856303d2201c3e740098dde0022006c8b5001a22ea00bc91d03f21a8a006c865001a25b400b88b30c0a13c414d80190ea20a0420587088033005c55d86630afe2c1c4958018802f15fc432800d1172013c00088bd039a225c45b891d03f2005c1be808903521a8c43580a9137e062c4f08113128a18340bc84f30c85005e583857f1256198c00c8abd0afe219414d875108161c2400b4019917213e461a8c21146a0a8404e80e701960004027800d112e2d2418183a100ca1ac426f872b163a334c45b81f718be2f94659811716222b442fb80cd00a628ac31583a700de006c00f827f19421aaa00bc8650096) (q (ReplayFast.packedGroup 6 0x6a404c89170b020b7c044837d1966317c0b9809301422af415f8025160e0134010871705de11fc0154025911201ec0128c20807319fc0038444806b0ce445d401f802a007c50f867f000e1114458401f867222ea00bc015117a001c27d88b10cfe111200ac67f0caa005c00388bb002a127c5f28bd100122b3c3318b1d0016006c07387190e4232cc27c8c3518be2d24181878b00ae0094610807b111228c400f8b490cc62f4400a8be5093e005c65984f9186a00245678b1d0016006c07387190e420c0c3c58057000e22ec0128c210afe0b7c04e8abd160e026a00fca4b083e2c1c3f8401b8ca201e200ac0150cfe195200ac01b057a00e412788bd03ba005c659857f00122b3c3318b1d001613e40038bd118be2d241ce801f1496107c03c85570606005445d8ca1008600d4610804900d628c458387f080930af404c88bd0afe09fc2b680e90092172c270809501b6278404580a9136100d62bf86ef13ca02ec50d8059085a00d2021c07f00be28e200fc67f000e111200dc4cf1161005e33f8655001200e42bf88bd00a6005c24f8bd1159e198c58e800b160e0d24073871917ca1c8404c819f196613e461a800718be010c0e887490f1606c402b88bb194221943a0805d149601a44448593019a2724344875500ce30f44de887f00e201d413c8575198e1464283801b003e267404585cb04b226c443d88c90055019e33f849f14f630843b98905125611f423f866508dd017633f8444802f0264164819f04620c4412782bd03ba144c00b855503f60c6408d818e80a7001c458867f0889010e0048acf010d00e619c88ba800f023c4598007112e06f404c84cf1161001e45d80070899004e45c877302ea192443680970f5e00e2003c8bb000e225c4b688650afe004c021888100b6003402e8433059e1f8404040439176002404780070026225c55e8acf057e2d2416383430aae0c0c24f8bd10cc62c74005839d17ca1c8461a878b09f2015c6598c5f160e1fc451888890b2603344e4837900fa26f461e804f0dba0e9c53f842f1942012a009c007112e22ec45e857f10ca2244446896d011e22cc0ca832f00262204006805d059e1eb43d78ac10be20c3418c831b0d16010c04c88f10e9207440d88053000e25b400988bb001a1ebc0374053917a03040298143046600bc136405381820af412f836912aa23bc463814b01b5010e2bf888100b622c403086270f1e227412188d907ae15442a085050b8e17341848769044a0fc43b7880104b9004e45d88bd03ba15fc432896d011e22cc00982cf059a0b2c20e8043057a0f1c04282628087133c45840138026023c45988bd065e0c342aa831b0632225c0ca809911e21d240e882bd0362030409c814306d223bc10988c68027133c4584007811e22cc0ca88bb112e25b4446889110ca15fc41d82d7008619fc45e805d000e016c3c683b7086611ac199881b0025001e04788b3033e225c45d883b0086065445e8cb3093e2f945e88b4900122b3c55e82c70686155c181878b0cc62c7458387f1146222242c980cd00160e7439084f9186a015c62f89c906f20afc2bf8ca10d121d5404180990e9207443d388130362019c12885cb0da216fc53f808b074e006c36e806d00a6001a033cbd117ca2af41638b070fe228c44448c350cfe22cc0cf8c5f076e007c0368067072a15d4663887f014a1dcc324846114761ab4407893d09e6123424a4083899e22c2030c8b105d60dbc46c401383be0dc439382e7136214142b185bb0ede004c409405d89ee1f7404186271401010e04788b3112e0b5c41d88430afe22ec43281950be2017402d88bd0a260cbc0ff81fb060a2a640c388f1036611b402185e1044d017604788b3112e0b5c41d819f032a08c418888bd0a2607741b881ff03f60c1454c8a9311e2070c0d98105116216ec04588e304c617ac137808d042e083c01d815900c201741a64069883e2d240344091844a1fd4061408f812222ec2e4808e80831b6c0204091812222ec27888650afe02ae30284a4812f22e436d810b0ee619242af409191762034040406994621ad41a08068810f2d241818b0705a501961a2841e809730d42c98065009627240668677183e29f2041c5c91042193a037c473094614ca034c41f159e22cc55d866f15961fe202ac2e309ba2c1c3f8404b8e8201ba023c6770105002645d80090899010645c86ef09ce14cc1804013813211b41d788b0801302bc1048be5117a02c414f8bd104522d240488a4909ae02b455e80c9063e266c2ab83030f16198c58e8313073a127c39088b10f2613e44b481af0366328445d80a710d2004c380833119662c1c3f88a311112164c02a804100120b7c066839b008e0b3c3d781e5062a27b446c828706360c646108a8d14f6022c06f89b5023201bc1ef8921012e1c22023c8bd015e02c414f8209093e2f945e882291692024452484d7015a2af4064831f1336155c181878b0cc62c74189839d0e4213e458387f1146222242c980551942004c45d8041001203341cd88b10f2625a40d987011966073c38a8759184229ec06f806f1986331444288010b59010645e80af01620a7c104849f17ca2f441148b490122292426b80ad157a032418f899b0aae0c0c3c58663163a0c4c1ce872109f22c1c3f88a311112164c02a867f11621e4c11680131176) (ReplayFast.packedGroup 5 0x30843778649082a19943b9871b084a1ccc39c814501a216fc5258a1b10f62b2c47086d114fe0e9c36e8003187a011c28388c88037127c53d8c3502420e6c61e80df008e01f4217862d0da6058400d86dc80330edc38b856d00aa28c44448593008e30f453d804f18421b7437786490ee60e9c3568a7f09122b2c1bd8424802f22f400488b107c6001c053800d053e19fc3c988bb002e00641db88a117a22f945a481bd159e292403c80e706061e2c24f8663163a002c1ce872109f230d402b841f10ca0d046598195102600741018287160e1fc451888890b26007c610864908c21dcc37786670d5a2784244802f0051007e6508c35117629ec61e8047198633144008044803b001c4588793117a003414f867f117600641db83e3114228240404019800e003405381bd11620f8c45d83410b020654409813b071213f43ac88d90ebe1a8200bc8b107c6001c053800d037a149c03040118022001c00688bd053e005a008c007014e00341a08581037a22f4004819510260a5c116801904ae146c27588a5037605c41c185210a3a14ac50d808b04e200444588623048a00ec00e80be8033001c053800d0cfe06f41a08581032a204c45e829f1176203404088bb10ca035440684f104fa039407f812702aa024443d88750a5a180446e84010d521d1c1df4011885218e445d400d867222ea003c0070cfe1952003c007067222ea003c007063a00fc0ca8009001a026404f846d014622c41f18793117a19fc4f08385066622843e481c91162189c08f84f70826281c2ad400d91762194003831d007e19fc00c8007117619fc3638341004a219418e803f032a2334006803312fa04f42788569014218143a880ab0e061eb416f87b30b2e120c244888d11220f6c00883fa801b00ac00688bb000e0d0445e891d11620a8c01f8195076201cc01880bf01d2001c151820504b6095400f84f101421eb4172401f80a20f9a00cc16b091e122c4a88751086100360038019000e007c00686ef0d16176200fc91d11790036003802b054600fc0ca88b10132105c0128009159e292c03c841f00ee2f9445d8867063a2d240138c5f037a1b1c0958b1d0606198c3588cb3160e1fc451880e31942272c55e893d001a2b2c24f84f30b42172c38b856d14fe18dc0254019803222f2006c6ef001a1ebc3d6867f003d00ae22688ba804b0b5c0af402182de08e200fcab31059001e003844d1175006e16e83a6802f010445d40158b0e116c3e54007800e00dc45d867f0caa13e461a8017093e2f945e88015117a0a9c0048acf003619ac5a4839d0e4200e4525841f11622c1c3d483030f16015c00f8007006a))) (q (ReplayFast.packedGroup 4 0xa7c053819510260014007800b1175003e3d382b30efa2194010820104061dc4182818f112e04140e18129036200540078245069a00ec13780bf0856020407682b5101e00b4253400b81f2000a002c8bd059222c41f18793000a04ec33f80170fc2002a008c011000615e449588ba8023004445e8009117500460068007032a22f414f8003052e19fc1168579117612d4008877d007a006400188bb0af200f425a82c30f0500661db85f901021de43c1840b12ae115c11581070ee1005e45883e30f262afc4db40119176000c45884b50245002e24386f28007001c00680a70682160445d800310ca2332001c003117a002c00488ba8017003400383e5052e08dc16484810efa0bc445840038006113445d4009800e003414f88b90c9219fc2bb8773082a0edc24486ac8007001c053800d0682160400188bb10ca2332001c007014e003445e829f0cfe08b427c8011157a127c5f28b4917a200245678663037a2c74005839d0e420d042c088a91966065445d8ca110ca005c1598b070692039c181878b000622ec432867f11021e3402d83b9074a0b3c3f08080800730d451c8057003222f414f8bd117ca2b3c583834901ce0c0c3c5849f0cc62c74005839d0e4213e461a8057045a0acc51c88651966204c2e580650fe228c444485930036) (q (ReplayFast.packedGroup 2 0x22ec00284ef059e1cbc48d40098006001c10488b903fa1bbc45e832f117600141678a09001222cc14f8012801322ec00180070412163c45c4005800612840034003800a22e400188bb00c622f400280091175001645d8005000615e443288cc800b22ec008800d033e000c22d8007046e0a5c45e82c90af2) (ReplayFast.packedGroup 1 0x8b50002000c45b8587000622dc44b8023116d000e0018007041222e400481fd117a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804400800a000008080002000000004000810008000000010040000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804400800a000008080002000000004000810008000000010040000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804400800a000008080002000000004000810008000000010040000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [42, 52, 87, 100, 107, 122, 157, 175, 183, 205, 207, 219, 230, 234, 243] 0x804400800a000008080002000000004000810008000000010040000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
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
    exact (j13.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j14.mp hpred)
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
