import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1b21842c857) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x2022043f861) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1d61bc3686b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x11f80e)) (leaf 0x1d62ec5588b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ee35c4b857)) (.fork (leaf 0xe61ac31823) (leaf 0x114621440))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee35c5b897)) (leaf 0x1be2844f81f))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe2dbe37a)) (leaf 0x1ea2d459835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xc217c2b81f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xe21bc3382f) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd4da2246)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1ce1bc34867) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xb4d62234)) (leaf 0x1111a5))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0xfe1dc33837) (leaf 0x149862))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x12b8a6)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 79 [80, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 14 4 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 10 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 1 3 (by decide))⟩,(bitC h 17 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b232462889)) (.fork (leaf 0x1b61ec2d853) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x7a0d40e815)) (.fork (leaf 0x1922a444809) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1d239c728a9)) (.fork (leaf 0xe21b43584d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x121892)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1be3746d85b)) (.fork (leaf 0x1ca1d436865) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ba36c6a8d3)) (leaf 0x1822844f891))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0xfa1d432855) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x129822)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xe619c32863) (leaf 0x134838))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xde19c27847)) (.fork (leaf 0x16e27c4b817) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1de3ac738af)) (.fork (leaf 0xf61d439853) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xdc5b1360)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1d6394718a3)) (.fork (leaf 0xe21a433865) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xbdd742e6)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x20238460881)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xf7de825a)) (leaf 0x1822f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(prev h 12 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 3 7 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 20 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ca354628c3)) (.fork (leaf 0xf21642a819) (leaf 0x1308b0))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x15222414809)) (.fork (leaf 0x14624c41803) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1d61bc3582b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x120810)) (leaf 0x1da2f45688d)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1c23646a899)) (.fork (leaf 0xea1b434865) (leaf 0x11762726c))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1da3ac568ab)) (leaf 0x3785f0a013e2584701e))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23d4798b5)) (.fork (leaf 0xfa1d439865) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xe5dc4250)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1be17c2b84f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xf61cc1d833)) (.fork (leaf 0x16e2644b893) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1da3ac728ad)) (.fork (leaf 0xde19c2782f) (leaf 0x1428d4))) (.fork (.fork (leaf 0xde14427847) (leaf 0xd8daa248)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023846f8dd)) (.fork (leaf 0x1ce1bc33827) (leaf 0x126645274))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xb8d6a236)) (leaf 0x1ce2dc578a7))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x2023f4768dd)) (.fork (leaf 0x1021e43a839) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xf3de0258)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 15 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 11 5 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 2 4 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 19 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ae35469893)) (.fork (leaf 0xc21742681d) (leaf 0x106e06262))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x7a0d416825)) (.fork (leaf 0x15e27c4888f) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1de3ac7186b)) (.fork (leaf 0xfa1b43284d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xda1742684b) (leaf 0xd0d9a244)) (leaf 0x1de2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b632c4d85b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xb0d5a2b2)) (leaf 0x1ca2a4528a3))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0xf21dc33837) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x12a8a4)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1be3646b857)) (.fork (leaf 0xe619431823) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xda1ac32863)) (.fork (leaf 0x1b627c4d893) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1e61ec39863) (leaf 0x145e84286))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xdfdb824c)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e63ac718c3)) (.fork (leaf 0xf21a433829) (leaf 0x13d84a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x11e80c)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x5b036)) (.fork (leaf 0xf61ac2d83b) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xfb5ef3dc)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(inc h 9 3 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 0 2 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 13 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 21 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2023045e8a1)) (.fork (leaf 0x1b21e42c857) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x14620c11803)) (.fork (leaf 0x2022043c861) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1d239c718a7)) (.fork (leaf 0x1d61b43584b) (leaf 0x133e604be))) (.fork (.fork (leaf 0xd212422809) (leaf 0xc758723e)) (leaf 0x1da2c45688d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ca1d432863) (leaf 0x115623444))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1de39c578a7)) (leaf 0x1be2fc4f897))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xe214426849) (leaf 0xe45c124e)) (leaf 0x17a2d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ba35469855)) (.fork (leaf 0xfe17c2d84f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1622bc1882f)) (.fork (leaf 0x1aa25449815) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xfe1bc3584f) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x124818)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ce1dc33863) (leaf 0x124e42274))) (.fork (.fork (leaf 0x10210418821) (leaf 0xb6d66234)) (leaf 0x1ce2bc548a7))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x112a23)) (.fork (leaf 0x1ee1dc33837) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf1ddc256)) (leaf 0x17e2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 6 5 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 79 [75, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 14 7 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 1 7 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 18 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1d636c6584b)) (.fork (leaf 0xba16c2a81d) (leaf 0x105603262))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xbe15c0f817)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1da3ac718cb)) (.fork (leaf 0xfa1b43584d) (leaf 0x140850))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xced96242)) (leaf 0x1622bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1be36c6585b)) (.fork (leaf 0x1ca1d432825) (leaf 0x138840))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1da3ac728e3)) (leaf 0x1c629c51883))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ea1d432835) (leaf 0x14785e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xea5cd252)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xe61ac32863) (leaf 0x110619430))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xea1cc2a853)) (.fork (leaf 0x1b22644a889) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x2023c4778b1)) (.fork (leaf 0x1e61d439853) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x12689c)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d639c718c3)) (.fork (leaf 0x1d21a433865) (leaf 0x12c651278))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xbfd782ee)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x87)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x12e82c)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 8 6 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 16 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 4 4 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xda1341680d)) (.fork (leaf 0x15224444809) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1de39c63867)) (.fork (leaf 0x1d61ec3584b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xcad8e240)) (leaf 0x3b05e0b015a2904602c)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f23646a899)) (.fork (leaf 0x1ca1d434865) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ea3cc5a8b3)) (leaf 0x3785f0a013e2684b08e))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ea1d439865) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xae15429813) (leaf 0xe6dc638a)) (leaf 0x16e29c4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ea3746a855)) (.fork (leaf 0x1021842e851) (leaf 0x10de14266))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xba15426845)) (.fork (leaf 0x16e27c4b893) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1121ed)) (.fork (leaf 0x1021c437831) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xdb5af24a)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1e639c728e3)) (.fork (leaf 0x398370680ce18823026) (leaf 0x128649276))) (.fork (.fork (leaf 0xca12422843) (leaf 0xbbd702de)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0xfa1ec3985b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xf5de4258)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 7 5 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 15 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 12 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 3 3 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 19 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b635469853)) (.fork (leaf 0xfa1742a81d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x7e0dc17827)) (.fork (leaf 0x14224447889) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d638c5586b)) (.fork (leaf 0x1da1b42682d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xd2d9e33a)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1398c2))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xb2d5e2ba)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ee3cc738d7)) (.fork (leaf 0xee1cc33857) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xee5d5254)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ee3646b857)) (.fork (leaf 0xe619c31843) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x2023e440879)) (leaf 0x1b62ec4d893))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1e61cc31853) (leaf 0x144858))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12781e)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1da39471865)) (.fork (leaf 0xf21a432849) (leaf 0x13065927a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xc357f2fc)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x2102202402803004)) (.fork (leaf 0x1021fc3d83f) (leaf 0x14d86a))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xfcdf225c)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 9 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 0 6 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 17 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 5 4 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 21 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1b21642b849) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x720d412815) (leaf 0x11620c05803)) (.fork (leaf 0x2022043e879) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1da39462865)) (.fork (leaf 0x1d61b435863) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xa212422809) (leaf 0xc658523e)) (leaf 0x1da2c4568a5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c23646b8d5)) (.fork (leaf 0xda19431825) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x17a2d4568a5)) (leaf 0x1be27c4b88f))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xe35bf37c)) (leaf 0x1ea2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1e636c698c3)) (.fork (leaf 0xbe16c2b84f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1aa2644a893) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xde1ac3384f) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd5da4246)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xee1bc33863) (leaf 0x13a844))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xb5d64234)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0xee19c2b837) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf0dda256)) (leaf 0x17a2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 6 3 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 14 5 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 10 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(inc h 1 5 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 18 4 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1d636c658c3)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x131832))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xea1541a815)) (.fork (leaf 0x13623445883) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1de3b4758e3)) (.fork (leaf 0xda1ac3284d) (leaf 0x13866927e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xcdd94242)) (leaf 0x1622bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1ca1b432825) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1be36c6b8d3)) (leaf 0x1822844f821))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0xea1942a835) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe615429813) (leaf 0xe95cb252)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xce19431823) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xa213c2684b)) (.fork (leaf 0x1b22644b889) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1de3ac5786f)) (.fork (leaf 0x1e61d439863) (leaf 0x1438d6))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xdcdb2362)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e6394718a3)) (.fork (leaf 0xd219c32849) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xca15424845) (leaf 0x11d88a)) (leaf 0x1d62bc568ab))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x85)) (.fork (leaf 0xfe1ec3983b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xf8dea25a)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 8 4 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 16 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 12 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 20 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ce324638c3)) (.fork (leaf 0x1b61742d853) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x7a0b40e80d)) (.fork (leaf 0x18628c41803) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ce38c53867)) (.fork (leaf 0x1d61ec35863) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xc9d8c240)) (leaf 0x1da2f45682d)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1ca1b434865) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1722dc5a8b3)) (leaf 0x3785f0a013e2684b01e))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3d4798b5)) (.fork (leaf 0xea1cc32855) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xae15429843) (leaf 0xe65c5388)) (leaf 0x17e2dc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ba35462855)) (.fork (leaf 0x1be17c2781f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1da3ac5686d)) (.fork (leaf 0xfe1bc2782f) (leaf 0x14167b284))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xd9dac248)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x2023846e8a1)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13b846))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb9d6c236)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1021e42c839) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0xf4de2258)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 7 3 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 15 4 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 11 7 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 2 6 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(inc h 19 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xba1542681d) (leaf 0x10760740c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x15a29416825)) (.fork (leaf 0x15e27c4780f) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1d638c658ab)) (.fork (leaf 0x1da1b43284d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xba14426845) (leaf 0xd1d9c244)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xb1d5c2b6)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0xfe1dc39867) (leaf 0x148860))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xed5d3254)) (leaf 0x1822e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b235c63857)) (.fork (leaf 0xd619c31843) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xee1cc33863)) (leaf 0x1b627c4d88b))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1e61ec39853) (leaf 0x146685286))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe05b9370)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e63ac71863)) (.fork (leaf 0xe21a432829) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xc2d7e23c)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x6a054)) (.fork (leaf 0x1021fc3d86f) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xfbdf03de)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 9 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 0 4 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 17 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 13 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 5 3 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 21 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xc21642a819) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x12222408809)) (.fork (leaf 0x14622c41803) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xd214424809) (leaf 0xc7d8830e)) (leaf 0x17a2b45282d)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ca19431845) (leaf 0x1368bc))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1622bc568ab)) (leaf 0x1be2fc4f81f))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1f23d4798e5)) (.fork (leaf 0xf21d439865) (leaf 0x14585a))) (.fork (.fork (leaf 0xc214426811) (leaf 0x128820)) (leaf 0x17a2d44a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xfe17c2b84f) (leaf 0x1338b6))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e23b4758ad)) (.fork (leaf 0xde1ac2782f) (leaf 0x13f677282))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xd7da8248)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xee1bc33847) (leaf 0x125643484))) (.fork (.fork (leaf 0x9611421803) (leaf 0xb7d68236)) (leaf 0x1ce2bc538a3))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1021e43a869) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12c828)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 6 6 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 11 3 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 2 2 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ae354698c3)) (.fork (leaf 0xfa1742d81d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xee15c1b817)) (.fork (leaf 0x13e2444788b) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1da3ac6586b)) (.fork (leaf 0xe21b43284d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xba13425845) (leaf 0x122814)) (leaf 0x15e29c4782f)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b634c6585b)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11de34270))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1de3ac738e3)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1f23dc798b7)) (.fork (leaf 0xf21dc39837) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xeb5cf252)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xd619431823) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x20238440861)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1e61ec3b873) (leaf 0x145683286))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xdf5b724c)) (leaf 0x1762d459833)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e639c718c3)) (.fork (leaf 0xe21a433829) (leaf 0x12d653278))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xc0d7a2f2)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x4f01e)) (.fork (leaf 0xf61cc3583b) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xfadee25c)) (leaf 0x1822fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 16 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 13 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 4 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 21 3 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d232463889)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15226444809) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ee39c53867)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13766727e))) (.fork (.fork (leaf 0xd613425843) (leaf 0xcbd9031e)) (leaf 0x3b05e0b015a2a84602c)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1b23544c859)) (.fork (leaf 0x1ca1a432845) (leaf 0x1378be))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ee3cc5b8b3)) (leaf 0x1c22844f899))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea3cc6a875)) (.fork (leaf 0xf21d432855) (leaf 0x14685c))) (.fork (.fork (leaf 0xb615429843) (leaf 0xe75c738c)) (leaf 0x3d85f0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x10e615266))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xea1942a845)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e23bc758af)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x14267d284))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xdbdb035e)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1e63ac728e3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12964b276))) (.fork (.fork (leaf 0xca13422843) (leaf 0xbcd722e2)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x2023fc60881)) (.fork (leaf 0xfa1ec3583b) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x12d8aa)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 7 7 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 15 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(prev h 12 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 3 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e635469893)) (.fork (leaf 0x1ba1742681d) (leaf 0x10960b414))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xee19c1b827)) (.fork (leaf 0x1a626c49883) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xe21bc3584f) (leaf 0x13be704de))) (.fork (.fork (leaf 0xda17426845) (leaf 0x123896)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xee1bc34867) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x11a804)) (leaf 0x1ca2b452825))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0xee1cc2b837) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xeedd63aa)) (leaf 0x1822e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1be35c4b857)) (.fork (leaf 0x1c61cc33863) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023fc4087f)) (leaf 0x14227c4b88f))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1e61cc29833) (leaf 0x148689288))) (.fork (.fork (leaf 0xe214427849) (leaf 0xe25bd24e)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ca38c62865)) (.fork (leaf 0x1d21a432849) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xc4581300)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x2402803004003004)) (.fork (leaf 0x2022043f87d) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x12f82e)) (leaf 0x1fe2fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 46 [38, 14, 110] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 17 7 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 14 3 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 5 6 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xf21642b849) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x2022043f841) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ea3b472865)) (.fork (leaf 0xda1ac3182b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x11f88e)) (leaf 0x17a2c4568a5)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xea1b432863) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1be36c4f89b)) (leaf 0x17e27c4d897))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe214427811) (leaf 0xe35bf24e)) (leaf 0x17a2e45a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1b635c69893)) (.fork (leaf 0xc217c2781f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x7e0ec1782b)) (.fork (leaf 0x16a2644a893) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xe21bc2782f) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd55a3246)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1ce1a433827) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xb5563234)) (leaf 0x15e2a4538a3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fe3dc738b7)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf05d9256)) (leaf 0x1f22e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 79 [77, 75, 95] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 14 5 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 10 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 1 4 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 18 3 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b234464889)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xba1540e815)) (.fork (leaf 0x11e23445883) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1f23a472869)) (.fork (leaf 0xfa1b435865) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xcd593242)) (leaf 0x2f0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ba36c6585b)) (.fork (leaf 0xda19422825) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ea3cc6a8d3)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1fa3d4728d5)) (.fork (leaf 0xfa1d432835) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1298a2)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xce19431843) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xee19c2b847)) (.fork (leaf 0x13225c4a889) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1e61ec3a873) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xdcdb224a)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e6394718c3)) (.fork (leaf 0xf21a433865) (leaf 0x13c848))) (.fork (.fork (leaf 0xca13424845) (leaf 0x11d80a)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x5)) (.fork (leaf 0xfe1ec3985b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xf85e925a)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 8 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 12 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 20 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ca354648c5)) (.fork (leaf 0x1b617c2e85b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x19222424809)) (.fork (leaf 0x18624c41803) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ee39c71867)) (.fork (leaf 0xf61ac3184b) (leaf 0x13f84e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x120890)) (leaf 0x17a2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c23646a859)) (.fork (leaf 0xda1a432825) (leaf 0x11762744c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1de3ac578ab)) (leaf 0x3785f0a013e2684701e))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fa3d4798d5)) (.fork (leaf 0xfa1d439855) (leaf 0x14c691520))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xe65c5250)) (leaf 0x1ee2fc5b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xfe17c2781f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1722dc1c837)) (.fork (leaf 0x16e27c4c897) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1de1bc3384f) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xd95ab248)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x2023846e8d9)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x126e46274))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xb956b236)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1021e434839) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xf45e1258)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 15 4 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 11 6 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 2 5 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 19 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b6354698c3)) (.fork (leaf 0xfa1742a84d) (leaf 0x107607262))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xda19416825)) (.fork (leaf 0x15e27c4788b) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1de3ac6586b)) (.fork (leaf 0xda1942682d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xda1342580d) (leaf 0xd159b244)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x390360680ca18822024) (leaf 0x11f637270))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xb155b2b4)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0xf21dc2b837) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xecdd2254)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xe61ac33863) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xea1cc32863)) (leaf 0x17627c4d88b))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ee3d479873)) (.fork (leaf 0xf61cc29833) (leaf 0x145e84506))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe05b924c)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e63ac718a3)) (.fork (leaf 0xe21a432849) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x11e88c)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x6704e)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xfbdf025c)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(inc h 9 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 0 3 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 17 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 13 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 21 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1b21642b819) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x18620c21803)) (.fork (leaf 0x12622c41803) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1d239c71867)) (.fork (leaf 0x1d61b43582b) (leaf 0x13466127c))) (.fork (.fork (leaf 0xb214424809) (leaf 0xc758730c)) (leaf 0x1da2c45682d)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1b235c6a899)) (.fork (leaf 0xca18c22825) (leaf 0x13683c))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ee39c5b8a7)) (leaf 0x1be27c4781f))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe45c1380)) (leaf 0x1ea2f45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xbe16c2781f) (leaf 0x133836))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x720dc1a833)) (.fork (leaf 0x1aa2d44c895) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e23b4758e5)) (.fork (leaf 0xfe1bc3582f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x124898)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ce19c31827) (leaf 0x125643274))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x11b806)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf25dd256)) (leaf 0x1762cc5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 6 5 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 79 [71, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 14 7 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 18 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xba16c2681d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x13e25c0f817)) (.fork (leaf 0x15a2444688b) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1da3ac7186b)) (.fork (leaf 0xda1ac2682d) (leaf 0x1408d0))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xcf597242)) (leaf 0x1de2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b634c6589b)) (.fork (leaf 0x1ca19422825) (leaf 0x1388c0))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ea3cc728e3)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1f23dc798d7)) (.fork (leaf 0xf21dc39867) (leaf 0x1478de))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xeadce252)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1be3646b8c7)) (.fork (leaf 0xd619431843) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xee1cc2b853)) (.fork (leaf 0x1b22844c889) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x2023c4768b1)) (.fork (leaf 0x1e61d439833) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xdedb624c)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1d639c718a3)) (.fork (leaf 0xe21a433849) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xc05792f0)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x4e01c)) (.fork (leaf 0xf61cc3585b) (leaf 0x14c868))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x12e8ac)) (leaf 0x1822fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 8 7 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 16 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 13 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 4 5 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ae31c61847)) (.fork (leaf 0x1b617c2d84b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x19224444809) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1d61ec3582b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xb613425843) (leaf 0xcb58f240)) (leaf 0x3b05e0ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1f23646a859)) (.fork (leaf 0xd219422825) (leaf 0x13783e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x17e2ec5b8b3)) (leaf 0x1822844f899))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xea1cc2a835) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xe75c7250)) (leaf 0x1ee2dc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ea3544a855)) (.fork (leaf 0x1021842c851) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xda19426845)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1021c428831) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xdbdb024a)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1ce394718a3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xbc5712e0)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x2023fc70881)) (.fork (leaf 0xfa1ec3983b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x12d82a)) (leaf 0x17a2ec5a83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 7 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 15 6 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 12 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 3 4 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1742681d) (leaf 0x10960b264))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xde19c17827)) (.fork (leaf 0x16625449883) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1d632c5586b)) (.fork (leaf 0xe21bc35867) (leaf 0x13be70280))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x123816)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xde1a433863) (leaf 0x12163b272))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xb355f2bc)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0xee1cc33837) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xee5d53a8)) (leaf 0x1f22e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ee37c6b857)) (.fork (leaf 0xe619c31823) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023f44087d)) (leaf 0x1b62ec4d88b))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1e61cc31833) (leaf 0x1448d8))) (.fork (.fork (leaf 0xc214427849) (leaf 0x12789e)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ea39471865)) (.fork (leaf 0x1d21e434865) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xc3d802fe)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x610a212422843084)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xfcdf23e2)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 0 7 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 17 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 5 5 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 21 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2023045e8b1)) (.fork (leaf 0xf21642b819) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x12620c09803)) (.fork (leaf 0x2022043c871) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1d61ec3686b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xb212422809) (leaf 0xc6d8623e)) (leaf 0x1da2f4588ad)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xea19431845) (leaf 0x11562326a))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x17e2dc578a7)) (leaf 0x13e25c4781f))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x14968b514))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe3dc037e)) (leaf 0x1ea2e45a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e636c69893)) (.fork (leaf 0xbe16c2b81f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1622b41882d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xde1ac3382f) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xd65a5348)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1c237c6d89f)) (.fork (leaf 0xde19c31827) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xb6565234)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ee1dc33857) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf15db256)) (leaf 0x17e2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 6 4 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 79 [75, 71, 15] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 14 6 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 10 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 1 6 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 18 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d636c6588b)) (.fork (leaf 0xba16c2a84d) (leaf 0x1318b2))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x7e0dc0f817)) (.fork (leaf 0x19626c45883) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1de3b47586b)) (.fork (leaf 0xda1ac3282d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xce595242)) (leaf 0x17e2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1be36c6985b)) (.fork (leaf 0x1ca1d432845) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ee3cc6b8d3)) (leaf 0x1c22844f821))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ea1d432855) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xe9dcc252)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1c619c32863) (leaf 0x110619268))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0xb215c2a853)) (.fork (leaf 0x1422644a889) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fe3bc738af)) (.fork (leaf 0xea1cc29833) (leaf 0x144681286))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xdd5b324a)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e63ac738e3)) (.fork (leaf 0xd219c32829) (leaf 0x12be50278))) (.fork (.fork (leaf 0xca15426845) (leaf 0xbf57723a)) (leaf 0x15e2b45582b))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x7)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xf95eb25a)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 8 5 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 16 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 12 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 4 3 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 20 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1b61742d84b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xba1340e80d)) (.fork (leaf 0x13224444809) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1d61ac3182b) (leaf 0x13666527e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xca58d240)) (leaf 0x1da2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1b235464859)) (.fork (leaf 0xea1a432845) (leaf 0x11862926c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x17a2ec5a8b3)) (leaf 0x2f85009f1342584701e))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0xea1cc32835) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xe6dc6250)) (leaf 0x1ee2fc5b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ea3746a895)) (.fork (leaf 0x1021842e859) (leaf 0x10d613424))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x20230440841)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1021c437869) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x12581a)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1d639c728e3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xba56d236)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xf55e3258)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 7 4 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 15 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 2 7 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 19 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b635469893)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xea1941a825)) (.fork (leaf 0x12223c46889) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1d638c6586b)) (.fork (leaf 0xfa1b42682d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xd259d338)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x139842))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xb255d2b8)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0xfe1dc39857) (leaf 0x1488e0))) (.fork (.fork (leaf 0xea15429815) (leaf 0xeddd4254)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ee3646b897)) (.fork (leaf 0xd619c31823) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x2023c440871)) (leaf 0x1b62ec4f89b))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1e61ec39833) (leaf 0x146685508))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xe0dba24c)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1d2394718c5)) (.fork (leaf 0x1d21c434865) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xc357f23c)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x79072)) (.fork (leaf 0x1021fc3d85f) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xfc5f13e0)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 9 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 0 5 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 17 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 13 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 5 4 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 21 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1aa324628c3)) (.fork (leaf 0x1b21642a849) (leaf 0x130830))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1322240c809)) (.fork (leaf 0x18622c41803) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1d61bc3584b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xd216424809) (leaf 0xc8589310)) (leaf 0x1da2b45282d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1ca19431825) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x17a2ec568ab)) (leaf 0x3785f09f1342584701e))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1f23d4798d5)) (.fork (leaf 0xf21d439835) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1288a0)) (leaf 0x1ea2d44a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ba3646a895)) (.fork (leaf 0xbe15c2781f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x7e0ec1b833)) (.fork (leaf 0x13e2644b893) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xfe1bc3384f) (leaf 0x142854))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xd85a9248)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ce1dc37867) (leaf 0x125e44274))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xb8569236)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1021e43a859) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12c8a8)) (leaf 0x1762ac4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 6 7 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 11 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 2 3 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ba1742d81d) (leaf 0x106605262))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x14227c1081f)) (.fork (leaf 0x15e2444788b) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1de3ac718cb)) (.fork (leaf 0xe21b43282d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x122894)) (leaf 0x1de2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b634c4d85b)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11e635270))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee3cc738e3)) (leaf 0x16a2a4528a3))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1f23dc738b7)) (.fork (leaf 0xf21dc33857) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x12a824)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1be3646b897)) (.fork (leaf 0xe619431843) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xd219c32863)) (.fork (leaf 0x17627c4d893) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ee3d4798e3)) (.fork (leaf 0xf61cc31853) (leaf 0x145683504))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xdf5b736c)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e639c718a3)) (.fork (leaf 0xf21a433849) (leaf 0x12de54278))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xc157b2f4)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x5602c)) (.fork (leaf 0xf61cc2d83b) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xfb5ef25c)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 13 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 4 7 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 21 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a232462889)) (.fork (leaf 0x1b616c2984b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xde13c1780f)) (.fork (leaf 0x19226444809) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1d239c728c9)) (.fork (leaf 0xe21b435865) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x121812)) (leaf 0x3b0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1ca1a432825) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ea3946a8c5)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0xf21d432835) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xe7dc838e)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xd619c32863) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xbe15c27847)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1e61dc3a873) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xdc5b124a)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1d6394718c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xca15422843) (leaf 0xbd5732e4)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2023c470881)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xf75e725a)) (leaf 0x17a2ec5683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 15 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 12 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 3 6 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 20 3 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1b635c698c3)) (.fork (leaf 0xc217c2b84f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x620bc1682b)) (.fork (leaf 0x1a62cc49883) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xe21bc3384f) (leaf 0x141852))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xd45a1246)) (leaf 0x3b85f0b015e2a85308e)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1c23746d8d5)) (.fork (leaf 0xde1a433827) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xb4561234)) (leaf 0x3483905a0ac15029442024))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee3cc6b877)) (.fork (leaf 0xfe1dc33857) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x12b826)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ee35c63857)) (.fork (leaf 0xe61ac31843) (leaf 0x11462126a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x17e2bc4f88f)) (leaf 0x14227c4781f))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1e638c59873)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x148689510))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe2dbe24e)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ca38c52865)) (.fork (leaf 0x1d21a432829) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xa212423809) (leaf 0xc4d82302)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x640a813024043084)) (.fork (leaf 0x2022043f879) (leaf 0x168eca592))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xfe5f525e)) (leaf 0x17e2dc5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 10 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 1 2 (by decide))⟩,(low h 82 [84, 86, 90, 66, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 79 [80, 71, 15] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 14 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 5 7 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 22 3 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29fc39c430391d623a40c0430186ce27ca17fcc151855039e07389ec817b02f405f821485fb219c4fa42af93e21fec32c877b055d0bae70c81a31c350b666bc83fb1af5072e3fd87ff03c1028605081cb13d90b5e6a68d6085a736d40cf8db685a338ec16840e393da0ad407141a7834e3912168c1a71c850b1e16389f4859f11444f942cd8dbe1b34132427f84fe293413d42c98dde2512157c2af13e10b1e1e48a5d07950b163a1873a85871d0c3a38a02857f068c15f42c19bd613a46f642bf8a3e138429d855c857b38bc2d38e30834f38fc0d38e4085671dfc3be8180856309244c042af93761b443ce42ad8ef61de40c042ab8dca2522154c733151a1cd2152c9ef0e362a3438c42a38966297425a429b89b2298c26d4299908a060214ac9f3052229841b3429186d627ca145c77713ed0a260d385d6850f0ad4141426f86320c4c0bf408d811a19344fa426d895e12dc05a84e503050906190824084cf27c44de879c84cb062c3b786b30d55096e4fb876f04ab266c4c1425393d60a3c03e80ca84a3062c35986eb0d55093e1fc83f5030509364c389f6849727ac044828f0195092647688ef0301091e46288c91405090e4438242848b230445f8a028487222c0c24241863a05fa11fc64d13d6033c11ec0ed01de060a11dc9eb086a01fc063423986e20ddc0c142379cc239c20efc1df198508d60ef8cc08467077c65f423183be32f20d6c1ad17b108be0d68bd6845b06b45ea422b835a2f4a114c1ad17a107060e08bca844f07045e4422583822f1a111c1c1178908860e08bc2839307245d6421183922eaa105c1c91751081e0e48ba6840b07245d2418d831a2d4a101c18d16a108060c68b4e83fb06345a6414982922cd20e6c1cd164907ee0e68b2283b3076458b41bb83b22c520dacb07036a06ec57c41f9836a2bd20fbc44f01c107d633b87d083e727ac01f80c683e30eac0bf41ef93e615140f6c2f906c507ae3a086b90e410296052817e83cf062432388370c81078607189ec83bf32dc0008cb883bb27b44f9804906d6018c07141db91e223cc0c0405f8682017c1a441cb8cc227c20e4cba103162e8a0e0cbbf178206e636989f083632ebc51a8bb082d72f6c5ee816b0dce27ba0d6cbcd031e2f3a005cb57001607140c68b89035a2d145a98b6300162e2c5b48b72835b2dec5bc8b3b14562cf2005c1dd03be06345aa81c5168e076c59c81cd1656072c0d881b9038207240d6800b1cde39b455d400b80162b220d6c1ad15ad07260e48ae08383070457741b983722bfa0d8c1b1161d072e0e58b1c83bf2d5c5b341dd96d22dda0dac1b515c6061c57241b5836a2b9a0c6cb49031a2d2a0e2c14903b62cda0a4c1dd03be07140dd81b516122c2c5818af715f22bcc573814915c9077e0ec8b1883bb073459341db83b607640e58b1a83b7073459441d99622000c58941cd963e062459041cb8362071458641b1837206c457e41b9838206e457641c18392070456f41c98392072c7368e6b1571072e0058ac6839306b456a41c5836206ec57d41b1837206c457541b9838206e456e41c1838207147358e69156d07160058ac4838306b456941bb836206d457441b1837206c456d41b9837206ec7348e67156906ee0058ac2837306b456841b583622b640da81b91cca398c55841b980162afa0dac1ad159906c60d881b51cce399455941b580162b020d8cacf035b279c565400b93c62af2004c00914fa002a0d4c00914f6002a0d3c00914f2002a0d1c00914ee002a0cfc00914da002a003c00914ae002a002c0051426001a0c7c0051422001a0c6c005141e001a001c005141a001a000c0011416000a0c5c0011412000a0c4c001140e000a0c3c001140a000a0c2c9e913ca27fa0c1c9e713c627f20c0c9e513d227ea0bfc9e313ce27e20bec00b13c200220bbc00b13be00220b8c00b13b600220b6c9d7001505964e7800a82af234400541558db6001a0a9c6d7000d054636a8006829f19a4003414d8c7a000a0a5c637000d05263118002828f000c30a8000828b000c30980008287000c30880008283000c3078000827f000c30680008277000c3058000827317dc00441358b9e0022098c5cd001104be2ab80088233116c0044115861e0012089c30d000904461858004821f0c24002410d860e0012085c3050009042617e800481ef0b4c00040df85a20002069c2cf00010316166800081870b2400440c1858e002205fc2c1001102f615f80088177055c00240b982aa001205bc153000902d60a880048167053c00240b1829a0012057c14b000902b60a480048157051c00240a9828a0012053c1150001029608980008147043c000409f821a000204ec1090001026605b8004812f02d4002409381660012047c0b1000901ee057800480e702b4002407181560012037c0a9000901b6053800480d70294002406980e20002033c06f00010196035800480c701a4002406180ce001202fc06500090176031800480b70184002405980be0012029c05d000900ae02d8004805300ac000402780520002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x7e20b5c3b102d608a41108bb3172208120b5c16b17bd0ec65be823796b22daa0ddcaf30375080e57881ba838b08dc0e282031cad07160e28e5e846f08dc1d882031ca90ec60e28e5c85d70bac70b83b31c190bae1758e20875f0ebc70a83b31c150ebe1758e1e87470e8c70983b31c110e8e1758e1c846b08d41da8db2846b0b4c6df423384660ed46d8423385a636f2118c23104660ebc6704233877633ba118c3b919f908b61168231075e337a118c3bb19d908b61dc8cfa845708ac11683af19b908b61dd8cea84570ee467c4225844a08ac1d78cda84570eec6744225877233da0efc1df044a11546534225877e32d2111c235044611546524223877e32ca103c233040e11546514207877e32c20fec23103fa115465041fd877e32ba0fdc1fb045a07645db822483f705ac5f141f983f208ac1118207176907e60b58be0837707f41d183b103f606ec0fc83d28a1b00fc4f5450391ca1adc3b782ca89f7367c6ce84fb1b3a10dc6cf44fb918627d21a7c89b069d0fc62d485a507e1114e6bc8d7b071e114a27bc1890c8a190227ac1890c92190203ac18900fa01d221cc999133e266c21c84b6873b00041ce411783161194090811688672664219430d92c2259418684dc8663139c19842d580020b7423182d489e3062c0b7813d022d002600489d883d707ac4f744ef8e9e073c5c78b8d0d3e115c07e89ea8103062404d839903ca02020f3c6790ed2079a276c06d012e0fa2275c3ef14520fa226fc8b5150622ea26cc27d14860a02166c8ef059913463d289f0899f1e844f844cd8f4627c21e2c3c513e9132e000880c835306a42f944c9819627aa262c86513e9130e43089f4897f000416a44bd90c627d222ec18b022d0f0e1e189f4878f0f1c4fa43c9879227d21e6c3cd13e9067e0cf845c87970f2c4fa44b9831e1b72255c18900e9033e06789ea818f031c4f540c9819227aa066c0cd13d512a60c3802c862300141884159831e05620cdc19b13dd06560ca89ee832306444f74197832e27ba0ccc19913dd0b2e0c586aa800f001c165436586ca27ca253c71f13dd129638d89ee894306a44ea436d86da27ca1b1c36313e512764c389f6893700244ec4499930227da24bc98913ed12564c289f68923260c4fb40e181c227b2247c1890c81123634b89ec89131a3c4f6420b8d2227b2100c0090bf507661058201172e2e645c78b8d16d227ac07a8b7916fe2db45ab81d8840308045b48b6d16ae07620c9c19313dd0c96192832b02fd121e4fb89bb0eee0e32240cc0f0e92304223fc24f079d11f6236817e88f700242f385fa81cb03944f6447980c6060a1e9c3d316090af615e8e3488e70af4719420184022e121d8c3b116610e8e1d18b3e807700ec032834288e30c544f9446f9c1e154c7084469843628dc10f43398a9e14fc5004335867208e419a8129095a02ec10e43799a520de4695446798c21ecc63144619af222346bd445b98c21ed463144598682042c1a144578eae075c0c280050305115664e82bb1935114e4498a0288a31e744f8444993ee24c44c14443818e27aa220c2f909b910f61a48a17068910e617389f48867266c4cf89f505ce12ba217c9f3062a112c1c3441d848a22e2208c2e70b4a12ba207c889110a280a206c2e309ca12ca1fdc9eb019e285c06543f1930a20bc4fa43ed93e2197c13343df8dd61bc40c042bb857627c440189ec87bb197c34743db8da21cca1c2c63506d30da44f943838aa20e0a0e4c1870c51070637d86f5030106c641b8833030103a64f681e1145203a20d6c3f707e628020c6cd29070a34aa0a4c8b7154222ca005c1b107b606b40e081cd177a07240058b5702922d7c5b48b7080172da40c68b73170e002c5cf43db82d62f9a0d8cbfb17f20f6c5f481b117d50f6e0e68bb9044e08bc108c16b17c9073610883db04022e1c0e6818d16e90f6e5ce820117062de45bd8b9b171e28bc5c64201839a2da45b841d9836a2d6a0e6c1b502922d820dac20107b60f740e681d907a606d21eec3b116650f6e1d18b4087a70f4c4f68b030c6a2c021e9cb0100ae2c0a1dfcca9000e32aa1ddcce3000a33921dcccf1105233ca1dacda9059e36aa1d9ce050a6a381a15ec2bd13ed080e72881a91ca5071672c80091cb506360a48b65031a0e8c0e28b448293080c1d983b102910ece1d18b4287632cb44f5808b165d0ebe66b82fb19a90ea64fb82ad074b0a644c043a39676028459e4081810201d21d0c9f7130e262442282ac873f27dc4cc8765130d0e76179832505a90e46000831b05ba0b520a8c73302a21cda1c5c3910716060a1cbc7fb0d961cca1c7cd791af60b6444d89f4871b27dc4c08aa3130d07c61d381f0843302640478218871324fc5498946870f27cc11c818300920a521c1c2f909a50e0638e89ee86fb27cc227837b809e0d8a02fc34900be12dc2578113016a060a1b5c52708d612ba1b3c4e509ce060a1b0c9f3059e0db21afc23906850d7642f89f486b71f7c4f5843506af0224063435584860f9c1a9c897113a06121a8c46712790d3e44b8893113a06143a88a02867b0864510821c8663049c151432d89ce049c259430f89ce049c25a430d85f227ca185c2f109ca0c2626e8a3b09ad015e02b89f2860f02ac0c14299908e0a62017c02f13d50af67178e31057a26744fa43058e76)) (q (ReplayFast.packedGroup 6 0x76632581d882d71924325816a839b192c0e642378c96192411b43b18c9619241d846ad8c92192c1dd46ab8c92192c1d98c7a8c9b192c32482288443192c3248220840b192c3248204836b192c32481b48a43002c290451b8016146a2b2c46f0ac90bae23782ea875f11bc1d743b588de0ed22aec64d0ab9156e326855a846713ec119423589f6366c11a46a98c9a371a34ec64d1b911a6e4f580ef006e033a34cc671108e22ca34bc17f03e20bdc1f2405d832601740cc469582de05cc0bf469393d610ac2f7469183060d9c17184b08d1f05e40bd817e8d1b0b3c46589f305f20f92345c655033e2802344c9ef052605a40c946878fea1be43e84683819a28542644681907620f40c0467f93de00f414e85828cfb27ac215866d8066031a335c033068519a6630826318c5101e1ff840714010d1e1bb8039068d199e18d831f02fd19964fa80890b4a0f0a331c9f70eee26f424c466193e226ec36884d08cb71fd439e46578c92192c110848105fd19561b983751401194e11c82ef06d918b64f580c914420332315c62d0c560722321c12b0c850d5e4f5803d086a0d5a2e8c5a50ba1190e01e85330339144e16783628017192c289865317fa193c321800a8ca707ec005464f838e2fa2326cdc10b2e370a325cbaf025a2ec2237c46f13e519260dd89ea8c8b393c0e2464383b20732320c6710cb2123a31fc6e513dd18f6036806b099118ee0b3860e8c7327dc4dd88e7049918de0b486298a8a1472018c9eb052600c4063462789022faa312c2f90c471514269462182ce1822022c045005e12a230fc4370852137a246c9ed0ce21964246461d9376239c4c5461b8302070430cc6750c66072230bc2f107ea13aa07acb8f01ea2e3230ac4290849184e17c844507dd1846338867503010c0e0c083030d9e0942307c04f0c1118362ff89f28c1727dc42086068c1300c4254460793ee26f424a4605937a171c1f74043805e010c25446038a8e1472300c5330a6a27bc1ef89408bff0bd425f45fd86ce0a6a03bc09100ed0dfe1bf81828bf71d040c245d1811217422fccddf1bdd17de09b84e70535080e63087b718c506d65b481b48377080c01f81ba8beb34cc2f9cd071a3913b6607875b1821016e26480c709da016c0c145ef8992016c06345ed93ea02141fc82c6838f303c0e38c108bd735e42058d7a8bcb27bc0c1857f006e066a2f1c4d714c2136a2f0cdd11bbd176e04183668bb3020c12c846887030e0425345d7981e1d5c60845d58b8e12522e9cc37187d05564f886c709a2055439d45d18256085a2e7cc610f72318a1a9cd7906a635ea228c92509210bf609584b482a713340a98450829f0bf40a7835c8b9b0a9c15c85b489c716bc27184d68b970ca4191817e8b93078c0f2817e8b8b33141748cc68b6b138c2da408d811a031a081cb8f171a03f408181828b870b2c0c045c19ae2361203bc077095504be0978a008b7b25344a98a028b770f7c49f4381950a0e022dccdd51bc637c22dbc963093516d62708a008b671b7c37181808b6330fc62a427b84f6290414045ad8cb6123a2d5c5c70931169e3eb85a18dc21f420cdc9ef032a28cc0cd459d93ea0b941fa83cc820f05e40bd81f0820b041c0828a008b371bb437481808b331194231817e8b2f23d44fb43438686296c1a345958fae1bbc3e845938b4e12522c8c9990921163e2d3849088fb11ac23e435793d60a741ab458d825614cc173841114de12b22c5c2db097d162617b84be8b0f27ac14e807d018d161616f84be8b0727bc299812b0b03064451f81928aff06fc0e181828afb02241e2457b85ce14cc1a0457993ee265c46e84908aef238c47281808aeb209c4594437918610dc4fa457393d6033c51180c88ae30214264456f9aaa35ba2b6cd551ad115ae6978d448ad3340c68c42259a06347a0fec1fd0449159e6338c7a8a1f319c6404237846e314222bcc3b18a10f4e61d8c56845308a4615416b82d6301a1dfcbef180d0eee0b58c0087732fbc60043b387620efc63443b1846e0eec6294237846e0ee461e423784520ecc6164229844208a460b422182d60884601416b840a05ac5f8402d801e00340c3804f04de00b20fcc74f039e115a0dac1b516fe07e41d88b94840b06d4102823717010af61e982bc85d70bac287456587a6143a2b1cde71bed15866f48df48abf379c6fa455d9b96376a2adcdcb1bb115666cc82348aaf35d46c545499aee36222a1cd751b1115066a68d628a7b349469d453b9a4e34f229cc2311a1d077e64381de8a6f32240ef452f98ba31ca294cc5f18e914866198c468a3730d4624400b8016308a289c00b184106d628981b516b9144e5ac8b6e838b39240e2422f9c8e0712113ce491c9908467238e4c839b073460541fb839a3022005c1cd001630320ecc1fb17e507362898211045e089c0ec81cd1775144e0fd8bf68a2307ec5fa41c59c9607120d3ce3d034d0af671682bc8a1f38ac15e44739c5211ca22ace2708e50bae70182ea87a7380417543af9bfe0eba1dacdfd075d0e8e6fd83a2846b369c11a42339b4a08ca169cda305a60ed46d742d385a636ea118ccd3046108b6668822c8457333c1154225999608920efcc9903bd088e64b8222840f325410341fd992207f21dfcc4f077730e41dccc290767304c114cbff044305ac5f642059726) (ReplayFast.packedGroup 6 0x171410341fd8b8a07f2111c5c5044514de2e2853683bf17140ef4817937a1d9424c48159532125a409c9f50306093c17083ca902305fc090880e845308a40c1480f8b320d9c151480d8df21fd439b480b886a27d223ec47d0a4a1472404c9eb006e15ca403c39b107227d22dcc5c5188a14a462c81df0ba616e2038c3ef00e20f92401c5c70939109e2138393084909564fb883504a920064fb884109311a264f7803d0d111ade47086b68fff04a427384b48ff311846b245d398de1c5c23385d28fef27b402a80e8800717ac1a9800306cd1fce2d282168fdb16a44cc82168ebb10dc2158435116a20d44fa44c1981e1d74608437f898237720c6cd291a5606341bf47e98faa1f7450147438e861d1c1234185800a0612357c76b0d5d1f96398874e8fc3020c06847cb8c461514057c0af09b91d0605a84b687b718cc1ed46b58372188a253c741094d170e09f81430dbe1ad436585c28f5b209c3e54251837209423b8c9f306da28741b4476f8ede1dc40c044b98d721eb43a084b88fbf27cc2a8805506c51f6e4f5828f0fa727ac076874e8dff10ec37f461d8eca18723e5c6750f4114062a9850112891f1e4fb87a909311f162d4849c8f8727dc46e87a28b8b32341508c8a839b17140e687c1180907360e68c1c8f83303c6088a4917f91a8e6a08d3f073620e44fa45c38aee170a088c9f305da0fbc08882908d3f1a7c35181848f7f16a424e467393d60a3c360444393d610d401e84428cdf19bc33981808f7b27cc02a844b06c51eee4a38a9112791ed61c1855105f21ece53784d48f632fac1df89ef1832306c0e38bfd077112f64fa88c309791ebe0e087328f571cd431acd811b0611846b2856c80f7087403d80b70471015e31a805713d91ea61cd883513e91e9e147827c87b71fec1ed47a5843a289410f47a3906a1a723d0c841119622ca3cfcc6104be318a3cec9f5079628941e64711859e1c423cdc825104e0ab234ec9970ab916ee4a885ba8a5314a462c8c4a8abb27dc2488a9d092d156e09184f0846b08d42ae422b846a156a103c207045507ee0fd8c1c8b8b073460f455d8d3a1572169c69d1bad08c61698d7d1b2508b611685c5046234423ccc22d1a191aa61168d0a85a70b4c35442339b2e08ca3a8c2d913ea0d4c3aa875108a5154e2a989f285430a844f5479793ee07a43624795851e172414046018a4a18022bec9f50b4a15f2004c96300111b9e2d486e68c870a74321458b92c227cc17c855309a5161623182f70b090c0e0a3830282bf01340af431d863a11d42c545ad908616b21cec46b072a0b7c1ce439188c60e9c17b83908a97152c15b847a877f14441df45718ae227aa3c8c01f0032093a3c7c827104a06023c6c9b9092d14b6298852d14011e2e4cd84948f1326f424a447788ea11dc0bf47838ed612423c0c99713ed1dd66ca823284b727dc479825a8ee70144254476d93ee209c3b4c1db09311d9e4fb882f13361d9430346b78d6e0b2a3adc8e713ed12864d284a08c13112c2124303828604fc3b0830281cb27b40728a1b01cd13ee27d855a82bf057c30447578442193417f81c717f91d3e4f5808307f51cfe6c087358d52364416940e393da0154071473180e6024c10d45fb8e8a17ea397c7f10fa11cb63ba877303011cae010801f020627aa394c9ed089e015407344cf899a2a1c267472782c6059c0bf46838d0627aa080c961038224f207dc5b501f604041b347258222060a03dc21700f60872391c9f11896119c322cc5518d508164f58b69040916e629c8c830a7a088c16b822d0a86342c27d8d210ab634dc2af8d4b0aca35740d38d710c8a36141688d9508aa08cc1da869d0b711c8601580c8838700dc0e1819c8cbb076c41284ca80132014004426793e219743bd82668e3f20fc42181808e3b210c32e848e88b73184631845b0f76280a2ffc2db062617fa38dc17b001a0c84019870a8e3300cc1a0471798e2312c62a471193e60c5c0f7470f93e60da452f83008e1712a40bf47058406173c0c2470393de0a4c0ca428988120a220eac52506bd07460e881d514011c0604d84aa8dff10c4500403b88b200ec0c146f78d3a3752373c9970dcd1bce52c83c889b7151c26d46ed8cf619e40c043e987d6297c1f446eb93ea0f3451183c68dd30b940c146e793ea10d404483c88117022c4f546e3800610140c146dd807a064a1afc31706bd1b6e01c862c8db3048c10b410d821a044421e411f823e1b5e14e82168d7f10d435f42a5807e0a9236ac0390305001e07880068da7078403680e08d9319ec14c45ad8ce216b2362c9bb09311b0e4f680ed012a0392360c0c700e603220ebc393088a18520e7cc0f1822073c0eb81828d7f0b9c29283408d7b064c05881948167085c059821a8d7706e436884d68d6303c40798a0088bb04cc22e458b872a0bdc2c54115822a060a357c7f50b4d192e29284108c93024c03982148ab327bc0958413806a059c0c942b193ee26ec1584205836a081407a8b78878727d420983c288df27d404486650b4a104e53383c4877710dc1678413117508a60c781848377192c5fe89eb03762da41dd82ff0c4e08a215ec46f057913ee27d8558874711bc1d142d389f60b4a288c64b0a2107f62e281fc8457171411543b38c9619241d98c80845b171411645398b8a14e20fdc64b03f5))) (q (q (ReplayFast.packedGroup 6 0x150243cc0911abd20de0488d5c83f707ec43d41cd839a21ea111cc850445201660d88788c371e3c30d40cb8542032a3d1c8f713ed010602089f68d5f19dc35747638f4627da301c45f02c2149c3014761906e1d8a35bc7610d6d16de40285b68a0314d42804585872a161201ac16700691aae03e8216800b2e3c5c68005020507f635581fc89fb13f46f548fb8fde1d7c3e843b398d6143a103c3b3040d0ff617f83d2833f0ff40cf48f79326125a47ac8cb0c2222e20ccc809049d065e0cc8a15032d1ec63d8887890fb34d443e48ef8b2e1e0a090c9ef0526058c09048eb8cf21e3a442c6f9110904d609a8a0091d3015c0e448e584720d2a46dc1330bc5226e6b685f58bea226a27fc2f909fd1d5604c83e683a30bfc0e88c108ca32e3c5c6865102050d3e3aa834e916f12dc51984b0850b0ad4142488388ce31320e8cbeb03a227ba34fc07f0e010016002869e90c71c9c13e42d385a6378a2b5ccff13e634541bc856a8b73347446944ef910627b225dc447116d10266bc8d7b080310042048a00882702ac2f1440793de00f4431437f81fe03ea1a8c3290c750cb629a884283a30bfc3ab84ef181d064e4f78533082504be64182228187030c1bf839113de04ac14689eb007a10ac0c985870e4d030e4fb837f03a227bc2a989eb053a00f41a889ef13d600f414e89f710522094413843d068227cc159837306ee0dc421d854f0af212ec0958597032204bc19680c30e9e060a1a8c5b913da236c09581930dfa24f41a888f311e20cb4421840d0dda08f43ae840691b71be446f45b989be27cc21b834c897704ac4fb849109521a8c25d84ac8453102c114451b807a223a1bfc53313dd074e05584d683a327bc4f5803d051a31dc67f8beb03b227cc68a85510a9e0de45fe8c050a660d34215843b086210d46c68d4f1c4635945f581d9039a21ec28d89ef1bf227c4625869d1b9a0b0409588db09660644097832d06fe074c0e88c110b72238660c8878869b0d341a048df92822aa449e45898cce162246dc597097615742d484ac8d3b27dc46e869c91af025420583e691ab07e460847638c8e1d8a469cd3310f91c0e01e870291a3020c10a48c5880a2e3c5c68103112e19460c7869e869b0d3419f44f78ca213da45ec3b905fd0fa6037809907d11d8e3b1864083a335e46bd8881081210040e8431186e20c4245bc09b07c913f627e8dec91570bfc620486f85fe115a239cd791af617ac11443a390de27da168c3a308e60b42450cd091a3908a644e8228913f34cc44dc87d1ab121d64f982ed06e20a42382c851000a1c12391cc410e4515664f7828d0ab1104e20989ee8e47312c3918c5510e922666b6873e912b31fc10343ef85fe310462a411587de01c408a45db93ee1dbc12a44bf85e612fa27fc071047113f627e84ff0305101e31689eb006e176c341429f853e101a072c09501c918764cd861c805b00cc01648918dda22d22b5c5690ad5223e21583408f0727dc4cd8782911b2a1c39b47978f2e27c2445c98f092922263bc88878d960b2a442c7ef0fa1220e35880e890ff2ff443f45f59a2a27cc67f83790be91ade37a86cb0d6d21fe356887e910317ac0c184059af210146bd487f85fe189c3ab46e39af235ec2f586e306a52146630826318c51a8e09586a280831d944dd8494805f00bc020484b825a066222ac45505a11a8e2d48997095d16e635188510b711d5e4258b570ead06ee5ab884b0375195e4258b570cad15ae351856a87672d5c42583b28a831a8c2a042d78d460b5a0b5cb5702d508de5ab884b046d0ec65ab884b07611ab65ab86ac8d572d5c42586aa8c9b2d5c425864c84432d5c11041b596ae06d217fc84b05fd148642585208017212c0058c331891069e42881a685a32144168487d8d46352243dc84b186121e64258c2e81231a8c6a54079812201e425544a98b521242020c041095104c631987ae806b00d4016412f896604bc2578131096521ce2d48873078521de0c180050bf521d66368c3708ad1fb643987ec8dbb14d44a886dd13dd21ce4cb808913e921c64fb88350af1143e2878206824327bc01e812090df239c243486d8a6a24fa435c9f713321e0a434c09308d1219e532833e90cb0b3c46583e6824327bc09088638a66064a403c1230fe50f2e403883507951c963f8875f0b29113604b80630e490806226820090ab217442a40b7816e087a430c30d1281217e299833e90bb27dc41a878a90ab27dc41a84950b5204ac10b48519c6e171c71c451b909630c428d471798b61c5a427c1b90b8e24742f1426384c6097c0c1484b984a07a46134843896e28dc259483f80c2060a41ec08308d120ee37b8de28a1b14341a04719886a1c62419c4351065159e2b381fc83ab060c01c81d490730b9c1a4483380720d2a418c2e7095920864f58085086a1a0a38fc43510411a965c78b8d0d4e1a9450145b7919a16da265c1810e3e132a340c68113e908165ab8204905b06c426f482b8d52348217ec52705f9096611c82590ca9208e0458089098520864fa82e708dd207e171840d146e12da114c405112e08a240ec18305ca09b2404c9eb01de2022374c6e9049e060c1b38310871734a41c58d2a9037081c6358c7e902b0e540bf45c587ca299c1f343eb902a12621e6c24f0c2e0fac04a8182811f0f1404783cc840f) (ReplayFast.packedGroup 6 0x60c1b388b68b3727bc2cd84a4895727ac11e84ab0305261614e85d090ff16a4488419793de049c0df819681f703ec4c24757840a21fa32bc6570eae27ba4abc7ff14b6255a4bec77711091c8e2a985450f751af625e82e90681173e2e789f087e30fc44fb450d862e14320fdc1fb181e07340ec8beb17d2291c60843b18762081a2c4c1f10b1104fe09f86bc8c9b193439146f380221bca043c08713e9231646289f28e1f1c3c4f94903920627aa267c4cf13e10b5618982d4923b211c4be47b98f7224722e1c8450b8524b649687b08f1b1e344fb4831803a00640e7479d8046007c0e7443393ea0b841fa879c81ef16a44cd843313ea29bc41840d381a603dc26949b3807e031a4d8c2f109ad02963728940805303dc01480a480b30db402c8362935f237443545818b0227ba35ec2ad110d0dfe1bf89f48c6b1af44fb42338c6a08ca4d4c9f309fe0be41b649a78aa6251243fc87f12fd269611c89a285670acc4fb49a393e60a4450f836c86d7169416f836a916f0b9445b457d8ed6266424e43c593ea0b9c2be437f85b60f1207dc32713e503e607d837f01f20d9a4d0c125042920b616f84b0879320b44a04087810e0fe41e4499f92a200f44f7499d80fe1c024cac9f30aa201544b987de932319f40bf498d93ee21043c48aab0cc526264cb89669073149441c42d585ea0b524c3c59711ce02ba4c2c9f3088a07ba4c1c5a90939260647084810f6125fe5fe89ef17d2120445e40af815e134a4bec77b0c8109364fb8765137609324adc95b030525ee17c87ca92ef060c171826c92eb27ac01c80ef01911cd633481ce89b7060c1b384da8d3f360c39a42ff906a27d417282fe860f27b40bf804d01d1019603283068d07060c11c82ef0ee112ae042868281cf27b407680e682bf026c255408f82be1a7c0bf405f811e017a1b5c12b06d508760de821c92e729941b2482d955a24fa3b9c78f10591bce34a8772878f27d437983c689d730fc4f88c5b0ba50e561ca82f709d525b602b81ee92d70b9c1e74969888a0be40384723840a144460288e10e45259e4fb88350921143e4a8893e87630ec428740e593da03b40724197832e27ba4b2c07d0dad257e4f68b7b01ea1ab24a3c45f06ce0bf2488c9f7053212420e7c1cf090227ba362c9f70eee1b1235ec7770931066e0cd86bd107d0bfe3d483f50dd5081e1028511180a23841dc82ff0e4630dc1038c4a8e4b006400d801d085d07863cf800482130c5c08481e10b2e24820f0c9f70212078441a891083c327dc084854d13d6078408489470e4a27c20f0c9ed00aa0ad422788350f16171c49489ed0da60784077823d12b70d9c17784dc928f27ac4fb81090ed6217433b85c713da24a4185844f047a038a084c10913da01544a349578252139c2584947889e07ba434c9f7132e255a243c36710850426377845f021227c44fb88e7090d04264a3867713ee20d4084854d0bee0be44f887f10eee07d40ba89eb0542256c1b0852504721474041874f04ee21a24adc8b9029210dc29283490a3a24dc11c827709521f924a3c45f0a9a14944a346d782561b5a4acc08b0989255e2bb84908adb048c0bf44f98ad615b2279c4f309f21ac23a0c741095d2556094825f0429248e0de8922929f19dc39242b38566124231ec63d0e9e025c1f34323874e0c8a462c371129d15fe16b854284b335e44628d7a837b0dc41bb825882c305842bf81bc84b3097412c494f85da0db24a4c2ef0305042618b845f021124864fb876b04a924464fb876b13362482084c6ef02111ca64fb8997122104264fb89f1129204244738486821315344f6844f00aa042417c89eb0bee08f42fc80950e51252e09e81f0929327dc4f8894911ce121a4a4c9f713e21ddc3f889eb0a9a07d415087d702ea17dc52d82e30c5209dc3878183010621a43a7478993ee1ddc3c4494782ea17c428e430180960c023c5c9f70ed61e2a4a1c07d043d24ee05a82148bf3060c11c804b06dd09866ee82c10bf10976130825d0305136e09b84da819f020c067462b8c560602322cc3f0c8a2252496c3bf09022382085c129067a02ec25a41098212042c1b74929826e139c2f14927847a0fea20ec8c708391c3e02583770e1d248e094833c884b11142124921892a2abc248491f98d6088a48ec7b7030a098a2c4c58902fd246e2cb893c920f1aa448349178cbe13322f2c01b003200742f242379a6e02420fec1fd046e119c2b347038e0627ba48ac83513ed0c8e19184be90f7173c334887a8c1b18340bf45b993e634541bc85b8919323244e287fd0935244e4a389410df6076a488c5770ab907164f68b7903a1069e0d381c481cf025407348838cb21222287c50f1106081a487cd81046524363cc8d208e9b360c1194135816e064208cc119026908be35e818284230844117474b8e961d34501490b862a1822142c29302ba0a12484c1b50771241e69089059a6e20da481c03d0856031a082cb8f020a2e323d5c56f0f5524066b98d8483fb30dc62581fc91fb232c33b88b884b3096412b865491ef013c46ac239052921ee46a8c0e8f5f19c4308871b8d961eba32ec6310e6d170e0a081450cb9156e0a387790b85150623281e30ab514de008800f0e3508b629b822c83bf077c11645398a6e14e2113c1df0a71069e0d382268423069c10840918122)) (q (ReplayFast.packedGroup 6 0x3d40b54891840a14440e68c77044e224a3d8c23d01a11ace0ed86b283a30c6410287b1040a14440e6800b063222440068c7704c600d45fe89ed16f230144c08c450a5214e4275871713e230dc62081d10ebe19dc3eb888483a32fac1dc8b6903a11ec61138511039a002c0068529188a1ec4131878c9127312c4f8800b0a5e14a42338c371885224628881cd001600345f4892d188a14a429c871704c625fc6204117827a045a445c0390315091e5c786a71719091612282471175047e044811e910f02ec19e4883842a097c268487d93d600f44818581018d21ce49b8198845f27bc170852b045d129601f803d094921b64fb81db04a91fce04487f290d71ea44fb46b383021acc1c0456990fa34542b4460988561822405c83109821c121e2c9f5086a0f121bfc80b06fd12be16e84ae87db27c43fd86cb07d90f764f688cb07b921a60e682050a2119b64f58089086a0a3c3364867862e05d41dd4863807a08ea425c9f712422abc42e47a78be21e9a0ebc5f103ad20fe2a9805703d909b6173852508be1d0413682391065208647988f1126e2242132c6cb04c91ede3db89f0903335e44498d7a8fdb34544f983790a791f862f58405070d1f3e30c81db127e221c3c742b185320ac20f6c9f3088a07b23e6c1bd12851f26443818080eb172403a47c5937a245a3dfc9ad11151e5e47387968f2703b43f046198df6209c30c478d97fa1204375475989d604ba3abc28d10c50e964dd876511ce0c0c1d247538eae115a284c8290a6a14241c444cb9032132a0ddcb7b13da27ac07a81ba8a7714ec68a8d208e5f08141dc471f85d21312075c0ed012a03aa379c1cf17fa22f2375cc0511c119be4f6866f11060602367c465023916863f785a08af70c8438c44bf93e6008401184be88b3008c00e857a8317032422c818a8d9b10d42e8419b81921b040cd46818e6e1e4c39c445d862e1172314cc5918dd185e02c811489731b1c25c43dd93da1fec1ee457793e60a441b285530aed176e6078c110ea61d6450145d1932e21ca2d5c445118912fe22284be8b3b209c4884593918222fc1614581886a27d421b8835117112763bb849c8af7093c17083108aef20a418b88de8683267c29a83408a0b1e344fb434190ce0d02281c5970a0a21b226dc9f3047215441808652868314d44cf8340831b27cc68a818d0a790176095805c897f27cc18a89a48957171c3df440793de04ac20343c793ea093c1e3447992c224f2164c5bd12ba0b2222ec5250c51047608e845c88eb14d42928944883310d401e857a877714942a6851c873727d41c9859c872b030c26e41c9904e07221c0c5b3110d0dae4fa85a905ce0f0a198c419086e137a17fc71f13e90bf616e84be85bf27bc1468580859704f414d42978b921e9a142c1870b9109c63a2862f0e7102e605c883e84c700cc37942499a2a33fc41541c381160224340848e837f1ddc3974199904a209c2ed418b8d8211e41a14161852e06a20a6c9eb01da2082072c9ef0dca17ec1c040c5826e060a047c331116d01364f581bf08be151c2fb80c5009a180c41487cd011e039433b86790cf627b415a810f0b5604fe0ed89f681cb27d401080190cee27b407283bb0955023e0df80c513ea0e6c4fb814d0526117c2a385f70f9a04fc4fb86c9037e117c2e3830b009a03144fb8aa70526149c0b48161031627d433b89ed056a0a140f2808e82c3136c09581c2827f19dc33d89ed03b606643e282e70dd5043e22f85470bee043c4f640c5818a20d44fb40c5837e0134301852708be151c3e685f70cee19e433d89eb13da0ad414289f703b616ac4b3830b0d4615040f2823d018a0c1a087c30b09b608f4023c04701d101364f5867713da09c413481bf08be151c2fb813f009a06fc22f85270f9a0c2c2e3810e827f08f407480470fa6060a026c04d13d619dc4f689f704ee09c422f852713ea0cc40b086c90f52062c4ce813f09ca0b944214161837e117c0268527066209a433b89ed101219ec33c89f713e2076c4f589ed0c6a171c1858435095504fe4fa89ed047a0dac18340d38b8e164a026c9eb0cf619e44fb827704d21f34434857713ea1744026886a811f03b41fc8395060d01360a689f1037e1f343e7826904e209dc4fb86770cf6210442286c90f5227b42bb89eb133a013440187ed025a04fa026c18b13d627b42a38617011e062c02681b90a062612047c08f08ea0bdc1ca80af033101364f6854701a605fc183804d01da05820dfc1bf13ee1f343e486770cf219ec4f6824913d60a4c14282630f9a19e44fb867b049219dc4f681bf13d60a143e487cf0f2e27dc14c82cb137627c2165c49d0d9a0b2a131c79713e220d414c89bb0d9e27d44c184d102562024044821505fe098a165c2cb0f0a13420dfc5270f9a19e433d867704ee09c413487cf13d627dc12489ed11fe24544fa8809130a27d44fb829902d20b7c0df86cd05f90b7e12789f70532062c4f689f5073626744fb884b05fe1bac11e82de90d327dc41a886891ff0ac44f842df85be0c1a425c5a9049a27c217ec2cb04ca212a087c91513ee0e3424a85970b522aac351810f05f91f7e4f9844f05f21f7a2fec45f0bf9194e329818291f307a424c478d93721e3454c849891c70a3c2e482828c2b0e4c30a459b91fe238c47c859a873f27dc46e839e916f) (q (ReplayFast.packedGroup 6 0x1306120841881d303a44fb418589da13040c244bf859e11140a44427888a0c54213438f871e206425f457985261b7225fc74b0ea10c6e18d84be829b14cc0a6808e897f00f429982dd111d0bb617684be875b0eb42bc43038fe219ba074c9f10b060c0c2c189f1129e27b44f98055056a113c4f580e101360254381804706ce27b402a855104c611642cc80e88607239c18186c48597119416547038b0627cc4f8894f13d627d44cd82f90ed627b402a844f056a038404a804706ce259c42e859712e5068637c88fa82bb27ac4f7829302ba17943b5899b106a23bc4c585d5070614cc0d08702938321ac24849bf8b0a05fa4dcc3ad0ab9160e4f589ef052600f42c145b99a1216e21e6c393088e0f324d7c9f508520e4c2f688ec934b27ac01e842b024e062a181c8e7108e27c4181878f12c21eea3dbcc630f6e31824cfc02300420e2a4cec01900360e2a4c5c76b13d619dc4f9829305f215444cd88ef0baa17dc4ad803d0a261604360498999fe1b822bec9f7137615f20c2c185039d03a64f685f7047a03a24b9c5c70611144e4f982cf12e6144a4c0c6c1047125fe01e843505ce1064532885e920f18a444940e993da0ad407445698ad235623e8cc050fa1234e18a83770e311bce46986f28eb324a44ad46e19a0e1b821fec8ab07f91c3661f87588dc31b8438648d986f2241a2bec9f711b215f24b5c9f305f2113c4ca49438b4a25aa48bc5530a8a245a109c367042522465fe87150d5a224249dc835131524b61bc8904898b30dc3f3428985121312230c4611aca35b20cbc9ef0a4e065a490c5470bf90c964f985450649106e41482cf083622ca48bc6f91279105e4148437082e22d2481c357186e13aa36fcd070dbd0dee02b837a8fef27b415a87f6902b022c1fd42259a1208921ccc399102902ee05d893a8b2316444fb48ff8506291414048f986f227ca476c18304721c62434c2050f1a2faa38cc42b10d10c7e173831f0e3110460bf859902461042472c481121221ba38acbfd0e291c363868d151a3922f66a788591aa122ee131817e80bb27bc146805c84070dc410148b786e20b8c1a2489582f60112449c12f10550dbe024836e912322ac31383be910b0b3c22288ba90fb113c1c34805918a060a3e0c8c30856137a023c9ed01de011a109c45f1085081610288e1100a1f04397420f841e084c0634879861e25da434c039068520de2b381cf10dd1f9e1fe86c90f7d1f46470864f0369115e437864f08ad16ae4f983150b550dee02a8732864b0be422789f3064a0dec0bf47cf8e5e21ba0fbc05503ed1efe625886e8f330b8c18844b1896a296c258475998aa247a0dac1b511c220143e089088e2b071460288050f1a2fac4844713877e22ac2408bea844f1484113416b838a05aa386cd39106d1bce69c8878812334e4048453b8f3214ea370c7991a451aa6354853a8dbf1aa4691422398da088a364cc6d112907ee0fd8c428d6707ec622400b83f6002a0e6c1cd1885195e0e6800a87a7195c1e944578cae115a1dfc6571881081610283be8a23081428841b5836a0efa329c76f0d6509b618b826c820f17c40838424838704ec0e1464d8ca627ca1ddc31707750ec632683b08c131b843f387d50fa1099636f826483af0c9c0eb45d3906a1872236c7bf13ed05e618a8608823b11b40bc811c8b0f26244fb457d8afa27da1b5c99b06d50bf618982fc8b0310ac2c042638632098a29cc9af13ed056e47f89f6822f056c08b43eb87d627da017c32102f600ba27ac3ab0e01116617684588773165c47c435b93e60c540f6422f99fe0132113c529044d01863608061045e23921acc3590e15089e3ac81de83a3165c46e840c838b06d4288404d83a201340ec81cd038a27c402681d9039a002c1ad81d1044e27bc4a7804d03b207345bd81b5125a1c3429c85d318950d6e61b8c430a5214e42758205125907165bc81b5125a1c34622853909d61c5c4f88c3718822de40da89ed129e2da40e283b90cfe2ff21abc9f11896119c31442df81da021406842cd8fae1d7c2d082cd0d921ddc4dd86ed11da1262113c1d1051e013401e87ef13ee1d7c0ec81cd06ae1f4c10289f5125a2484438870d188a165c47888f30a721c5c3768533025631042d382df081a1bca101c2e30879074602681d9039a31dc113870d040a24b20ddc2f30a2501364f9804d03762fa45f581d113ed06ee63b822710d2224a026cbeb040a14440e6800b112206ec4fb889104062fa401e8beb13e604244fa835b009a25f44f841bb8f1a3114294853913e213ac38b8c3718821d7c5f587d7110a19dc0dd41d189ea07444f88587040a14422c3c78d038e161c4708b69116d13d64f884f503a2161c5bd871316f606d428881cd0ba6312a389c1b50a7214440e6870d8016311429445878eee0c5c41486ef062600f433b87f103ea1d7438a8587127e1724095826f0b2e13c227acbfd03f6002c62285290a7227c42758717186e31044a781ba840727cc44882050a2207345f4829317d61bbc4fb89f11896224c3bb85390ba6260445e87ef186e2da41ab8c43116e27d462c867703ea20d463787150e261c3410186690f3e1f3c02a82390cb213d414a82cf10f923fe47386c484071e7c10189ed16f200145b4816a8ba7311462c85d2917b1f5c3af888516d219dc45bc9ed16f6) (ReplayFast.packedGroup 6 0x13166b282d90b81071e26281c703e513064fb84c1093113de4fb88dd09311306555849485630ac44fb416b82d6315202fcddd0582157c02f44af93ee1d944cc86b7122112ae17c855109a9121e48f8c55187e043c448448385b22402181c30313d90616334818488f714cc40f446b88be192a1b4c7c513e10ca600c801b09b50bd64f982f506260da2028c9f30aa2014419481ec86e70dcc4f842138a4a084a1f6c68313e50e6e4f989ed00aa2654369894884431e6c3b641f3986e2fa41028c3f13de07cc110881b0cd230dc3f3881b030b173c0c2408793ea0e4c2d280870736060a179c2f30f79011602289be8693149418b82e306e20d221e4c73103050f0e2a987b30b150ebe26a8a6f09a506b612b81ac8707154c186837d0b310dee1418566846313e4118432388d60b7419143738ef20fb219fc2bb06f50cce0e083da85072ff4141432f882e0cfa184c1e50b92166425742f78b4a1632172c2d905ca27d2175cc370bd610141728836849b27bc299824c85cb1edc3cf86e2836306c427b42cb8f7e088a141c9ef17d212043e742618b723562126c1e303ca0e442ac817e841b23740ff405f9b9a0b0402f41ff92a21b944a241ab989631544f8881b10f61f9a09ec51110d104560d5818280ff27dc420881680c727dc4de882f0929010e4f889f700c6239c4f9804303fe25fc4fa406393e627c403f876705f215444fb876500860a4c10687b5026e095441a859711e223cc18580630ec21844436878f097e09340c387b5026e165c17c8309027a07c44698114849b137c0a48437007a144c02586c112b508364f8807f13ee1d942e3885c80ff27cc4fa897f008727dc17f899b00fe010c2cb824d13e107fe4cd8765137624ea03fc9f113ee01fc02185970eca095203fc07f13e106be172846e80ff010c2cb89f70eca27d4231846513e6065c45d82e7086a0e6403f83c30bda120c25587b5026e130440941a5811217ba021c04305fe27dc2e989f082e70ddc419404393ee010c4f982f90aa227c42fb876505fe266c41a82550baa096c47883830616018c3b086110f1e05240db851280ef2374287406393da08f43fb405f9ba237c413082eb075e0c840d340479bf211ea021c04713ee017c4f882ff106a239c3b2899b0baa0c2c46e81730085011e1c8828f0a82020c33e85c902fe07c403b40438722011c1478541035e0694147842b00721c64021806302fe01f406841a583060d9c2fb8957025204dc10681ff02b2069414141af8a820a3c215866700fa031c3498333065e121a0d5c2f10dd1017e4f789f300be27c44fb876504a9017e18a8445085627d40d582e70726075c0d789f1049a0b2c2d486f1104e017c1e441af85f215442fb85f909ca11620d5c9f5072617b2004c9b5001105ce4fb856111ce0bfc41a899b13e21d942ea8173035e1a540c481db13e625ac2a8838305f227b40d5851306e506be4fb88e7106a266c3b285d505ee06bc4f9896b0aa227b428987610a7105ce4fb88e7106a266c3b285d506161d9c0b9816f03e227cc18a892912d223b22b0c2ff13ee20d44cd855d13e114164fb884111ce14122abc6110f41155619081a68403155410040eb856a03aa2a3c65906390ade316874f0da9080615b82008a730dcc0ed41a38812068c22944cb899608121dacdf907690dce33a857486970dcc218834a8a5f1eb40ed45298c2218aa250c8c10fc61282291c78f0b7506be0d581af09a5017e4a8853500bd14866a7889e8a3f14cc43c44f18b2e198a21cc525087103864f6844f07c60382265c64f0dd5130601c8377067d127e475871d0f1d123e6b688f9113d043e0da864f021d11ee2b1847a84230c8410844559ba2115223dc32b1be208441da832084633604118445d8dee158222ac6f71bc910666b98d8687a735c42ab43bf9ae2361a1d6c6570a5d0e96290852e8703195c294400b801614a2195ce230ac90bae71182ea8643388c22a41579166055c45a431d8116123a183c4cb03010bb627384b10152178a165c3a513ed070e0a181c284d3050c0a3838084c7117c22e40f7933203da120c2ed13e507de195889483e705ac1e94197801a098a0b5c205077d057603b817e822f15443ac410f82d62382074c2d70a91011e074845f008d034e173857a808f034c4fa8047122a14e2069c0e901a6219c4f940d393e21d7c4f5804701d209a413b857d13ee151c2fb80d3021e27c4023827701d215f42a380d304d227ac43184c0821f27bc3eb80890a4a10d4173831d03e617bc2bd824f073205fc16381890b360952069c2cb093e13c204dc3ad13e9011e0748197022e05744f889f70ed60c1c33b86790cf6011c183867713d603a40ae819713ea026c4f94047808e211432940478a8e27ac4f682b5008e27d44f985f701d6034a04dc9ed056a011c2a3839d089e07dc07582410136043a069c81d01a6256a183c1170fae27dc3b585a113e1043e28f852313da151c2fe810f027a16bc3588306848316fc23d4197822e27dc16689f0822f05744fa80e902ea27bc4f581970526179412781170c06048412040eb889e0154075411781d205d44f5819702ba27d44f782930bca093c13b81170832090621a832104820e6403f82c682bb03a40ae810913e5057607489f70ed6212c4f983170fbe05744f6458396d2257a276cb690d59))))) (q (q (q (ReplayFast.packedGroup 6 0x72e4f7806113e627dc17f899b106a05cc30e89f082e70c5c37289ed089e117c17c89f10eca1754224862308821f2c0dc84e5067e0e1a054c3170a4a0b9c0b9853908be15144f885c70eca0e7c1e583670bfa0a8c22c80a90305053622188090782053207bc55d13e1018603f89f718ee08bc02189f306f2018417f883504b603dc4bf8d4f03960be468a853d06d227dc17f883504b60dac3c7876113e10dae17f84a100861b944f989f703960be441a825b11e218444cd814902ae23344f887650ec21fec23685d50ca60b0c31982510e6d0da65f583690f1e1d844f84369906a096c4788d1511ba373430888e719fe266c6b28d8d17fa137c0a481571182233409e86030e5e27c43b287610ff611b442e85d503b607042ed86330b7604bc415890505ae13ec04287750b820e3c128868085631dd4042426585f2113c2cd42518e7a08960dc83c2839727dc17f8835133615744f840f7906a33fc1bc8d651b1a2ff44f78be90902076437580f706f2072c47388dd1bba37341608d150a7a345416c8bfd17d207644f784810dd61acc67f8d651b1a1cbc2dd812f105608dc27d845d0eea131437985f313e2119c40d83ef1895072e41a899b0aba27c207bcd4f0396165c47388dd1bba373417c8d150a7a1cbc07b41cb906a266c2ae89f081ef0b045fe86b30902266c2dd812f1056241416b84fb08ba1dd42e089f10eca17540e540cd819a2094413876f1bba0b0417c845d1b9a26640ff859d100609441e140cd8dca1eec28789611b9a02166ee82c108b901864f989f700860c5c2928061106a096c43984df04061f0446088bf010a0a4c01e816903361b9407b8835133615744f8408590e620d426f88bf1182096c4f786e501ee20d44cd855d13e1018629289f313ea10d403089f505ce10d429289f313ee03341128937010a27c2112c04313e614944fa843505ce033418b89f713e20ac43b287fb08be0be404288f31262076c14c8699123a0b3c045896d06d60aa42ea86b480c327bc3448293007a05a4093806081ef23c4498861113e2052425f87650ff623344b6846d0b4102161328765086a244443f84af06d6021413640cd8a1a186203fc07f13ea018c4f8407f886a27dc42089f10eca181c2bd807f0b52165c1b489ed019a0a4c01e8533011e0322066c04313ee21044f887650c0e01fc1b489ed01ea2dec0318d510af637342338c4b0a0a0b044f983791bba31dc1178bfd13de2fa424081d90dd61acc1ab812f044a27dc2cb85a905ce10d4292843904da24ac15280f70e8213944f6812d047a0332112c461103614ec67f8d8d0dbe0fe41128b6903f90da64f887650a5e1fec2d6878706d10fe648283f8854b23c447989370aad03360428571019a0a84152419581021042030c195062e0184064414f85d2053a31bc04f0a6d18be4f78be911c9189e31388b4865f00f4299820305c60cba313c4370d820d7a2fdc7450cb90b1662583ee83971b946bc8d7b0972227444b830d0d7617ec18241a386ce1e640c140f18dca35e46bd84b9113a225c18686bb0bf60b1439c873b00ae1ff40e580f10345129e4f786b9094d0cfe19f89ec891f353c37085f31a9e123c1df45e58eea17041df85eb080a35b40e781fd0aa915a648485f887f3179444f84830ad1023e07780ed011d0f6e6b6883b0e7e017a158c9f10eca258447389bb07f20abc31c83eb05621e1442283db0f9105ae5bd871517fa257c0b5862707dd14e622f844f05f215143e585390b8913a64f889ed07ba0dcc30842718e8a09c4317888c8883151422044538a8a0be43b8433f81ce0cfc361400380061aec22942c58fd60b1225cc4e90972000a1bdc37b0aa9118638a8bfd13de2fa4240890907dd10664808461083115ee4fb88410af50fe64f887fb0cc10f2e21a89f7010a0fe41b583cb09290bae6a789f51a2a33fc2f9889f1ada243c175874c85631bd437d82b08bc3227c2f085668c57206c40585f883631cb40d88180801707ec005460389961aca2a1c5430d6517e61fe87bf0d9117864cf899d10a10cce4b083328b17359416c858b06f208da15ec5e10eea0b4c27d82bc89f3359439f869f05d70bac27c45cf8b8215a22c5cd130b9e33fc2f9421189f608422b4c4fb0eea1172080c8e7108a211c45681008aab08942b445498a921fe4048445d9076117419583d30aa908462e0855f0eea0cac41d83d304210ed60dc858a86eb27cc29f837506d90af66f78563076a0af22f2c2d90a910b462a885e4857b0b4415e81a68bdb0ff416541ab986e06ac0f945e58096144a251c4a313490f0e4b083c280f30eac0f2807889971444265813c8a871c540e287d0876b37cc1da43d39be20ed2168cdf905a10cae6fc832a857b37e415e409181220f4a16bc2d707a508de11b85428b9f02442a14549812215222ddc8ab0e2d0d264d989ea835716ec0d541c78b76071a0eac34903a9115e22b87528217042c4f54009919e0022250c953094116ee08787128b73258c46445af80921c8c1b245a185861cda2cdc8d7070d164634782628b1b0b3c14a406393ee266c3b2806289871af4261457d821e19122bdc9f7137a1d94260436f85f2235c11c836f0305043e087813c8aeb007c00d81371241159613b85268ac327dc46e88350b2114e604a895a88a70e3c22987eb0e75149e293845f0c6d) (ReplayFast.packedGroup 6 0x27d42148086839719b42f785c90fca060a08fc00303c6047a0aec5c902b906965bc89ed186e17e440d86ad03431edc0f0419d83c6201a0c2cc37123e0614165419b8b921aaa048cc37038a073438a84eb17fa27bc5f48481121217b2046c5f30de6024427d808d010906661d6838108ce30dc0e6408793ea06940434191810603b4264418b8ab627ba0b9c7ef02db209438d878e82631fec3d740b5816a221a080c0ad0bc503c64ad83670aa614040ff84b6819b26a426d82910aa6269c02b8707101902a65fe862e811b1dd4030c4c500c101fe2bf85ce80c33594247400380c2000c2f889f70086239c4f889bb02020faa003c2a7000d01ae09d813080c722841bc889e808701844fb842b05fe266c0218293007a02344f98315106a27c43b3876505f211142ea897f0a66130c0318061008627cc4fb842b05fe20d44f8869d007a234c4cd855d0b2e083c28f406388160f9c036806b01a1010e67f8061000627dc117804317fa2fa40ec89ef09021bac359835713e2119c625807f16f6118448f86a913da0bfc03189f30eca21742e3856111a6111417c83791aca17a42ef85f10942108441a82550c26096c2cb88f101e202a463b881b0dbe08dc68a85f30de61704066890f1ada227c6a783cd077a0bb203fc04313de0bfc03189f300c2000c4fb89f10eca21742e388d30be227dc3b286e5084220d43b0825512d2096c3c7859700fe0d9c430406385fe018c4f8416b8afe2414158414b85b61c9a066c9f7046a0332072c4e31402010629f84e10535000e4fb89f300060a4c030842b007a0c544f8876501ca1ea40a589f51336125402085c705f20e9c1d582550e4e165c29988d30a361b040c584a306ce074c0ce414b80c2109c4f940e5862a1092023c57f0421000e4fb8043000627c4363818f13de1b94030876513e60c540238535040623b422289af04aa249403f833e808f018418a842b13de063c37284a703d600fc15089810685000e4f9800313e227dc03084270ba627d2001c9f108ce27cc17c804317fa27bc5f481d90f1a1acc372848100c233fc2158315084e01344fb842513ea353c41a84a10eca0e9c1d587670f86266c2ae825b0baa12546b28dcd0b2e23c44db8591015231dc6258357025e1aa4072894d00fe11444f68b7b000603d4230857f10361b842e0822b008e243c6b6855516d207f2072ccff009a010c4f789f113e601844fb842713ea20d412d87651336157447880a918ee2ff45f481d90f1a1acc2158315084a0eac1d387c30b220d5c09786a9189612544db85971b9a1d9c6b285d50942353c1bc84670dca3454415890505ae03944f889f300c2109c4fa89f7106a096c3b2899b0aba23c42158315084a0eac1d3859111a6165c2ea82f90ec21e3c489861b0aa600fc4c3867312b503965bd84611036123c2f9822b113e011c6b6890f1af235ec1a984b9071e225c44e830d0d02052c072414d8aa617ea0a4c2430d42103a093c68f08f9041e12382c90d49011e6ee8dcd0582011a054c7ef0dda1652023c83b008d023e19082c107a501a604583fa80cf0c9c083406193ee018403389f313e20b342e989ef12fe27d2033c9f7029a266c030876b106a01a42ea89f305f202a40338035052627c43f7808f13ee01840a6876b10e1023e04781490a6620d4477899b0ed6175401e825b0f0623c437685a70eba105c093878f116e191c13284bc829314cc41a88ef007a1dac4ba86c101920d9c26e825b0f0623c4376834d0b4e0b8c093823c80d301844fb814d106a266c4f8878880cf01844f6867713ee1dac02186870fb2053441a86af133627cc054803d052623bc299812112fe0be42ea812700ce1f042c082cf0fea1be412d87830f1624bc3c7816d03ce191c0508685097a219439b8151069e0d52033c0c7031620a4137814900ce01a4346414d815227cc4bf89f4811f10d401e82df0a6608ec2b9844310121664408808f076e17fa07bc2e305e20e52054c9f713de01844f887d7034219ec33c876b10da0bfa03fc92511e623c437287fb0ec201fc30d86330e121cda03fc7610ca501864fb89f3033201844bf89f5106a18744f8406193ee01844f689f303320a4c0218c7700fe2dec05482ff01ee05346a788dd1b9a2ff42a18d65045e363467f89f118960d5c233812f0d5205ac4f68b7b05fe08bc354814d1a9e23746e683790e2a35946c68bfd1a2a0b145b4895e82d72fac5b4816a824f049c2738413032105ae4f680f516f62ff40b5881b0dc20b5c27d85e50109053646e8597029903de4fb82ff106a266c2ae89f081530664299803d052627cc030807f13ee05a405488e712fe27d44cd883501ed02a618b89ed089e02a422f82f90a8a27c44fa8765133620d42ea81730f961104272819b047e0dbc25e419993ee27bc0e582ff06d2239c4b081990f750da64f782ff13ee072c63b804317fa01845bd8be912121c542a184810b7604bc4f9837913da01fc6b2822f1b1a0da446e8dcd06d6353c4f88d150fda33fc162c467090220ac48282d709f602143ba83bf1ada227c2f982c510350ac627d85c105610dae6c6822f0e2a0de44f78bfd17d224242a184810b7604bc1b488dd1b9a03d44f88c4b08ce118440d853b1a2a24342c584fb010a1dd426286f311422da40fe4369906a266c2ae89f0819b021406688dd1b99)) (q (ReplayFast.packedGroup 6 0x1b62d4899b0431016e2e389bd137627cc17c802300b615144bd832706fa11da02dc5c7137a27cc17c802300da01ac02d406d815626ec2e389bd13e60be40118445000e27ac54e8255106a12a409480af0252139c4f989eb0726107c20a842100da04144f9844505f2013c1be8025052214fc2a7893d0a02228c2568161005a06f414782e9067a0854135808b051213ba082c1f10b32236a057c09708ca16642e5804f06fa0a442a78179014a00b2055c2ff13d502962ef8273037a0cf204bc0af0ffe14cc31f850080db27cc17c838280d727cc18a89eb05f20df42a9820d06a227ba02dc9bb09ce27cc4f585c70b32178c1868133041a05fc18d89ee804b1b9437e860f13dd008e1d584ba800f029446e8597137626f44f98d1513d6171c0018c3700461e7c4948c4b17fa0e940fd8629004a2da409e85b1123e08b43f6895705f2312c3cf89291b1a139c2f180ad015602bc2a7853f13d6000c2cf85a3020a16946a78c3717fa07ec314813d0b62247c1478dcd1aca33fc1bc882b011a05ac1d984090ea6001c5bc40259376008c4f985970b8e029446e84e70bc604cc4de82f9015e154c4f5812912de25e454e8445004a022c04489f500b6184c1f381f10142061c0ed81c300d60d7417480c309661b9429a88b1128101ae4dd89eb13e6171c4de82f90b2e008c27385e30266009402d8613088a0f9c0f880a1153a061c0ed88a50385016e4f989bb0046165c2e388dd09ce178c09989eb004a01f42e5844505f202b405580af0a9e14fc147896f12f2016c00389570b46046420082951046013c17481f10c19016e4dd89f305f2165c2e380231252022c057855309ce213c4788979153a27b43fd806b0c82076a012c9bb13d627cc2cb85c70046000c27385e3026602b4147846903ca19f44f981f105aa05fa011c9eb004626f44f982f90b8e016c0c18083004a11144b4818d012e01b41f34025937627ac00180a511ba008c02d8183189621444de8881004a353c081828f186e373468a89f31aca363467f8b6906f20134288853d039a05ac314882b123e16c43e98150831b27ac1478415099101be037875482a32de4087405b80b600946a789f503ba008c4dd89eb0206000c61b80a511ba373447888f3137a27cc17c8d65003220c44ce81510032016c4f5802311da27ca0a8cd8d0c2233fc5b48239007201342888343031a07343ae8581126a24bc16782d1070e0a545fe813d16f2015c3fd84eb0d5a05441fe82cb0dc609240b541ef803227cc11c803908561c8414a41e197d22ff44ce8831186e27ac227844516f236345b48cff07620244026853b0119016e4f5802313e6016c041818311a6008c4f5805b0106060c03e808b105200944fa81dd11e223cc4bc859713e60be44db89ad153a171c26f86110c8222fc46088b303b60b4413781210ff616cc16186330d020ed439e405b83ba27ac14788f111e625e44de89f305f2171c02d86110836105c31e415d839a241c0b5405b8046060c0ee88f311e218444bc841713d60a3c2f7402593d625e40ee815d1052187c2e389bd0046000c1478089033a27cc17c805b018e00941cc415d93d6000c1478089033a25e40ee88f300461614336817f073206240ae878f0306187c2f741dd93d6000c1478023137a27cc17c85c713da113c0ee85c5011202040ce809504de27cc227838683bb26ec4f58003014a27cc4de802313da08f42e382f903c2037c0c1810316f61fdc6258c37038a2ff40ff8d4f0716234c38a89eb000630dc2d881c5039a0e0446e8dcd1a2a35946c68b690ea6088c11687ed19fe20ac046816b05ca0eca06fc9ed089e000c147808300e2039c04a80df03b907866a78b7b137627ac4f989bd004627b411e87f70e2a000c61b844f189616c40e28bfd03fe029446e8dcd05f234546b285c719fe0de41c387e1009a19a40f0853d123e36340fe41e193da113c001828f010601c40738095074e077602783e70b920264234407f93da113c6b281831102214407380951036013c34b89891b1a01fa0dbc9f313da113c0ee86c30305009e04f802703e1029649b89bb13d6171c01182ff014a27cc18b85971376171c31281b912f6151417c89eb097e07bc1b68057036e08e449889390e660aec3fd86c2814b165c47988f1014904564f983170306075402c88c3110902964f9831712f627cc30889ed0fb621f2011c9790b2e26ec4de89f30b8e00740118021022a02942a2895a814b165c4f588dd09ca0bfc40f830d01ee14d40524115905208442cb89bb13e60be44f585c706e2045422285ab08560a542a98057126a139417183910cd6178c35d873305761fbc3fd89ed11c6078404f8588822b267c68a89bb13d633fc026853d000627cc1b88829042226f420280210046007417c8d651b1a08bc2a2853f0a9e2374479878f1b9a139408a82e304060a3c1888d4f0a6614c4201816b105602445bd8b79123a1ac440a422f93e60084011801d0b2e26ec2e3895a8423165c4dd85c70615083e41a82fe83ff073427586290e6a1baa0fec82b02d506b60d6821483d717bc4c880790305023e16985630656023c0d341e793ea10d417084330ba22702062c969018a12aa046cdcd10563594046409b8726026a0f0c1e500fa0eac0af41d3888e0e442158003051e1e4c04a80330d2e172436c4087851e) (q (ReplayFast.packedGroup 6 0x172436c817e80bb000c1478089010206744df405193d61f0c17f404593d60144022802513e6149c4f782ff0b4a008c00389bb137a27cc4f58a9d0b8e1f0c41a849110b6216402e89f3003209b202ec53913da137c48e878f08d604b41344051808a26ec4f58003186e01945fe81fb13e615140118c77004a36344de82f91a2a35942e389f51a9e1f0c41a845f1b9a25ec220852709ca312c4f78be9090207640ff86eb025e089c2d887ed00a2262416b84fb00ba312c141405d80ba006402c82cf089e27b40ea811506ee16044998825070a04c202ecdcd1bba220442885c10ace1dd403183da808b01944dd89f313d60a3c01285c70bce177452285070a2a25ec31284410372139407c805d13d627cc2a28003051e0be4044819d073a01b402c804503ee10fc0f288e300d616d2036c9eb00060224147819d049e034c21a8399128501764fa806d106a27cc2a289eb004a0be400c805900ba113c4f681150ff60ddc4998385055101b61b3808307f501ae05f846880cb01ac03282ff13d501964f989bb0b8e1454220897b0a0e177401280650a8a27ac1478007153a1f0c41a84a901f21c3c3a7897680d705d44f9845f0775019610081390a95014661b89f30092206c5bc8851089e0162024c1b517fa12042b4402593d6083c0038a9d0922008c414804909be059445e89bb13d6000c01284a900ca30dc0288dcd1b1a34544f989bd1aca26dc4d68cff06f20bfc02688bf109a14f46bd851102d60734415806b12ca27bc5f4820509d604bc63b87f10dde07d449f87d50b7901ae4f58003186e0734189882904de016c2a087bb0f1a25742758c4b08b61c32024c007137627ac0018a9d004a12a4032828f00a2373441480231b1a26f44f982f91a2a35942e389ed16f6037c2278cff06f20c64532831312d6013429e8509032a353c03589f3089e0be468a89eb00fa259405989ef01221c8c415836502d60124440406b84de166402d812305da16bc3484065862e27ca028c9f303ca078c1374025800e1d8c17f89ea804700944f98445000e0be44f58a9d00060a3c18a80510136181403289f508520fcc1fb86150112177c2f48375140216940368025000e2a744f589bd13e6008c4f687fb062a01442e382f9088a026c1f280a100ca27d4035849108521744044828f0aa60db419b80c680db08344f7803d01a203fc06089a1049d01ae18a8971115e229c45680ab091220fc46f4065804a001c3b1405183ae27d441a8997092100962e389bb137a01444f989eb11a60be4222807106ce01b400182ff07ca028430280250046001c4db89ad153a20d424884a9132627cc16a806b13da1fec21589f3062a10942f485df088a0a3c17f88d306ce0b5417c837513da1b9403d86e5085627cc18a89ed088a0be42a983c3107e19340dc80ad02521cf419e82c30b92231c0198065041501ee3dd85fb08ea228c45888a90452080c24488ed00ae04a403d800302520a3c04485a5035a250a03dc291095a06f41748959042901b64f98241018901ae4f7824d12ca016a032c6a70c5901460128dcd00462de44f689f3137a111400389bb05f234546b289eb136e26b454e85c707260eac1d389b913ea353c2d4899b132630dc0288bfd0e2a1fec67f88d306f20c54215804d0a7a016c372806b13d60a3c17c87270256190c01e8533012a22dc1a1851f06ce019403d80a706b21352035cbe9012220ac035838f08e618c412885fa80d7241416b890909020b046ee85c1045611744878d6d113e17cc2fc8c770cee2da430481070761016e14789ef0e4e101a028c9f300a2252c3da40258be226f42e389f3088a26ec2a2845f12f60c9c17c84dd0c2e0e4c4fa80071372266c2d480fb0c4a009c02c895b13d61474249828f0129008e4f989bd00da016c2e382f9088a01ac1f280dd03da153c088829100e227ac0038a9d00460094280831f000623b44fa802d02f204a441a828f0bbe12a4139821c804727cc4de806d00b6171c17c844500d60f9406e81ed0a9e0a4401189eb000e2a7400184ff02f2177c0de809d051e046c0f187a5067a27d42d488350921027616a817e80d7171c4de89bb13e60be40118007153a0274035800f1372026c2d4859905d901ae4dd89eb13e626f41d385c705f2008c0bf806d064a00941be8553013a0e4c4fa800700d626e449e85010b52266c17684c7025227cc4f5802d0856139c03687df004a0be41be854f0aa61114027829100b61564051808b014a1fec4f989eb02c224740de878f02b21b2c3a4873a81470a3c059821504e605840de409d937a0e9c03685c713e60be4011800713d6027400789bd072627d42e389f305f2008c00389eb137216a44cb85990246234c348808303a502760bf837d004a1404101842b006608f4316409580de2342036c31513e5016e4f9831500b627ac4f9844505f201b402780e704720a42036c9bd0b8e27cc17c80230b3226f402d89f30b8e01b429f854f015e16a44f982f9004627ac22280030e4a0f344fa8997072205fc09186910d8601bc04a808307ce02f414f821480db016c4dd89eb13e626f4222800705f2171c1b1877100b2137426983cd0226185c4fa81b7030607c406d809d01460f9c03689b8815f26f402d89eb13e6111400382f9153a171c4dc860500e202ac280810d085d02ae37d86f51221) (ReplayFast.packedGroup 6 0x7ec2758283044501961fe818480bb02d409484b080b327cc06a80ed11a901464fb80070c6901164fb8007093900b64fb8777000e20d42604023816202da008c003051e0224003802d002227b4001828f000e237402281e903c607944c184f7004609bc0c3863b03160a62022c43511ba00444f68003051e022400380b30b52260c1d084970ef61de43cd81410f52148c1c489ef06821c04092814b0af100b609485a50fe602ec0f4802d0b2e12c2016c38d0f8e0f12008c003051e022400387fb005a237402288dd00060a3c044800703d2260c27b8023108a211c0c381c100220a62022c0b30b52260c1d0877b0ef21e6c0a086190a460e2401f89ef0a6a049409a402d8ff6000c1478089003e006c00381290b4a1fcc05d821503d2079412f84d1099e1b2c32c878f005a12641c482990a6a061c407402d8b4a165c0ed882d0509004600386cb00222222012c5a5004a165c46e8956804b1ddc4f580070f8e0e341e24023811202cc2e487c7071a0dfa008c12d1105001e4dd804500a209d401289f3153a008c003802d13ea161c13b89eb0006312c00881e50b3217244b385a91b9a353c4de828f186e363417c8d151aca171c37c809719fe01341bc82dd080e098c5b48511039a01642f5872b0cd21f4c0b5862916f2121c415405993e60be44f5823901e210f401c850100b101460038a9d008a00b44fa89670b5200444dd89eb00060a3c01289f30b8e017402884630b5227ac001828f05ba1be403289f305f227ac3f28239087a149428080f100720db2032c9ef0a661a8a02ec9eb0166139c094807d067a16640804051800e2a7401689f512ce16a42c38011137627ac001828f13e6171c02880b305da01f42cc4051808a27cc4f5828f004a0be40288019003a0ddc01c832900b20a441c3855300ae00ac4f686f9072e01a400e8019004a001c4f982f900b20e1c48b89ed123a1e3a028c007153a00b44fa89670b52161c00889eb00a2020c03e836702fe166409184b080a3011454e8007005a27d44f989670b5200444f58003051e009417c821b00c60624028805d13e60be404c83d10472060c26d88c50522154c48b805702e501763f281a280a3011454e8007005a27d42c389f312ce16a44f580030dae27bc377828f0022018c10d89bd004a0be42e383e902be01d411c8367030627b43cc82e30fe207d41eb8213019900e601c8377059e113c4f683430cee1602016c01113d6000c1478025000e27cc54e8089005a163c21a85850b9202cc0ce82e7073201aa016c06d13d500463368011001a008c02289bb13d600946c68007137a27cc17c8d15136e26b454e85c713ea353c3e1883512ce33fc02685a913260de40cb805b0dca2da402889f30022000c006805b0dca0a3c17c844f06fa013c01687d30522153c280827904ea0cd411c81a9124501464f68b790cee182402e805700a21d1c20e82c280bb27ac0088003001a016c2408bfd1b9a30dc6b285370c422fa4048882b011a05ac12c83b080a3196c112880c808b26ec4f58003186e00940118d8d137a27cc17c8d151aca31dc0228051001a004402e866d00a101764fa8d4f0f86373467f804d06f2065c02d8bfd0dca07ec0328b7b16f21fec227837d0c76013c148855317d20ddc2fd81d908e61e3402e816a80cb27ac0018c3717fa07ec6e68d4f1aca1c54275812f105602340b582e5103616c4625405d89d6224a028c9eb00da27ac00180510f8627d4044828f000e2a74248858f03ce1b3421a82db0b9202cc0e5405193d6001c54e806d095226ec4f58003051e27cc2e3805102520bb4231819b0b3101464f5806d1a2a27cc026805113d6000c02e818903ca01f44b289ef00ca27ac001828f042e00944f98071090a122c21e87e5047101c64dd89eb00060a3c10b812d000e27cc54e85c704d21e3c3f287230f8217bc4ad406585fe27aa02ec051008a008c63b89bb13d6000c1478c37004a36340038d1513e626f46b285c70b3201740118c37004a363400389f3137a26ec4f585c701160224041891d13ea353c03285510e1e045a032c9f304720be468a89eb0ff601945bc844f070e1dc414a84e50406154c02b80f70a6a05b4155406597fa07ec67f838b1b9a35944f5871509d604bc415808d02d610140e7810309da17e202ec0630b0a27d46a78cff06f20b7402e8bfd03f601c406186e50a0210f425b837700c901c64f58003186e359467f805d17fa07ec4f9837905f2345426e84e50206019401c837700b20d1429981e0809b33fc1bc804d0a7901b641a82fe80d70d1c23f406589ca3734440885102d6312c483405d93e60de46e68c371a2a15443ef830b0e1e2de4625888110a207140ae4051808a008c63b89bb13d6000c61b80251b1a001c4de89f305f2359454e85c713da2dec3ef81c50e2a07342758227025e1fb40288dcd00ba27d46a7883509520194041807d0b32025c035406593d6000c61b8b7b038a07344f687df0e2a089c3f689f3089e0a3c17c8d1500da0794059806480db27ac4f6805d1a9e0b046e68003186e2dec0e281cd0fbe1c5411384eb025e1fb44f9828f05f235946ee8599012e018c00b8c4b0b6201ac00c802100fd01ae1c589f3089e345467f87e103f901964f58003186e07140e6871509d604bc14784690dae01bc4f78be90716012467f808c80c7)))) (q (q (ReplayFast.packedGroup 6 0x61421b811113d624c449585970dde12045fe8317009623045b480af0fea233438880570e6e27c4161828b08d9012e4f589f50b4a0b9c325808910721afc4ab8665025a113406584a4807727ac01d811310d60f1201dc05113e100e643583c513d500164f582ff004a27bc3778113000a044403b8781020900164f98379004a27bc08189eb1a2a013467f8113000630dc5f481d9039a01143c684eb09022ff43778d8d0076029c30489f1000e014423681730fde12542cb87dd16d216a44ab872f07fa019404680af01a616dc5018c4b12ba0a0c0aa804b0bf60ecc00288290e0a081c01c801916f102be4f68b7b01ea081a053c28b13e100ee01d828b13e100ee01289ef008a27cc4f581130dde0a3c304813513e2001c305805109e21fbc2dc83f1023604344ab803b125e2574122403b809620a40cd849f029e022c42b81b907f622e447e874313da1cdc11e805900ae038401d404b82ae16f44a0404593d60bfc4f9802513de01144f58113014e01544f6804b143e015c37789f1000e0a2c14780bb00a21fc40ba846d092a165c05788cd116624bc24d40af8faa034c2d4895701f216f40578051026204344f687f11052209c0cd830302da1234167808b0c9a03f41fd40af92ba2502053c9eb13e6029c4f5811305fd029e4f880070516125417f855105f225ac4f68513116622e40cd885702d9014e4f982ef06e20d92022c9eb004a27bc4f9810905fd00ae2a080ff1175009601289eb03460a7401e86f913e627c4003828b005627d4089802d071a12542cb85a902ce05c4299812b096a0c3c07f82dd0e4e190c0678239030602e402980c9082e16340bb402b93e60a2c00389eb053a00f421a808905ee00442d280d1022221c4057811f008a1f1c16d815905f20f1c226802b0aee03dc1eb800d00e90096012811310d60f144f54025814e009400f89eb010627ac14e89f3062e074c4f989eb053a00f42958107022a1e3c31341d393e2001c2b28854814f27d44f5897f13e500964f9854513d614ac01e81d3014e00944f840a793ea044c4f880070516029a0e9c9eb13e60be44f9831706be08e41b08176826b048409a849482d327bc0b48406835b16c4315417d835a27aa0b8c371065d034e0b8817d01a500ee010801d007627da03ac01500e907460a0813b0665069e0d3832a8203000c08041cb8006072a0e7c1a305d502c60d184f880e701cc05840f7807a03da078c0f113d5039e07389ea80b3035c02c41a589960692067c0cf13d5018e001806283631bb40d841c7800e0ea200cc01b0031017602e89ea83870a3c3c940c1818227aa0cdc007033506460c889ea837f071c0d5401193d600444fb406d8bbe01b20cec003033904760f1811c836f001c31a4199833227c20dac003186e14440e64065986e01920d7c2270fd9059e299816680932fa402441ab97fa1ab40d541a78642069a0d6c01b03dd06a634787a68007000c4f541a3800627aa06ec0dd13ed009601289f6812b02544fb4039807227da03fc07f13ed066e11089f6800f001c4fb4195906a27da0c9c2a513ed01de03b89f6831b0dcc4fb418b8f2e27da004c00913ed061641089f682ef16044fb4175837e27da0b9c97d13ed05b648e89f682cf1a8c4fb41658eba27da0afc7a113ed05763cd89f682b31b9c4fb41518b8627da0a7c26713ed052e15789f682730ab44fb4135935627da098c8f113ed04864c789f68237264c4fb41198ef227da08bc77b13ed04563bf89f6822720d44fb411191ba27da086c8f313ed041e3be89f6820b209c41282b282070e8c4f841018312196418e806281ff27ac00181e512c903ee4fa8d4f0a9210643d582bc819f192406740f98cee1fa43ea80d281ef09bc393870a81e310ac15b40ed87da006600c801d070d039e07680ef12ed038e4f6823d089e038a06fc9eb051e036a06ec8e708f1036e4f586fd0dca101a069c1770839033630888b8818b230426f40978fa6025a061c01f00360b7410940c181de1b6a05fc56f046501ee2f9807a817b1da44fb409792ea255c04b40a7803e006c27b80a7092902ee4fb88dd00a102be4fb88dd0d9a0112055c07d09e900c64f580308077165c4738367136100c64f889f7000e00c441a8c11181e12044f780af03f2073c055812b106200f4299803b118602ec03e81d1016d02ee4f7853302560a340c983670b320a8c25a84b30b52053a05bc0030146125c2d486d6815f120405780308163024c32484690b5207a424a40af93de020c146812b07f627dc00189f1000e020c049864908d216a40f48835092900ee24089ef0a661e7460781cf00760b8c42f8a6513e501ae4f7812b051a064c035831b0b9102ae01887c313e1029e2d48946808737344fb845511ce017a018c9eb13ea1e744188089006216941e3403193ea010c01840a1814227da021c86b000612044f789f70f2e2612018c9f513d60224418879d049e029c021848113de0a340ce82c700620e62053c9f5086a27aa050c1e901421302052c79713ed028e4fb81e9071a028600389f080e314d4038409d908227da04dc1af13e9025e292897680ff001c03f40958eee001c24a4091851e0a1a03fc2ad092901ee47c889e80e30c54101406d885a0582035c003051e27bc090840712ca059c18d817e80d330dc5fe8be903b227bc24086eb0b62) (ReplayFast.packedGroup 6 0x6240cd8029071214d407383fa807315742cb802907f6055451b859f01e614b42064029831204c41fd815501ae035407380530aa61802007c9f300ee27c43e1800518ee044c0018c37000e312c227896b17fa07ec01481e903c60ee424a826f0b5200643f0812b001e04bc03486290cd2147a014c9eb13e600bc064844f000a0a3c140827d054e0ae4014801900b2011c0bc803b019e00e40208294807327ac21589f305f20dd40678295004e138c072868b0072025a023c9f3089e00a43f0800512d631dc0078003186e2ff40fd812f027a13aa020c04f0b3100ee03689ea801f36340018c37005e0324007896b17fa002c03b89f10f8605a46a78d65058237746e6800518ee077c3f68111008d00a64f589f3000a0a3c14082b9054e09f40018c37005e0324007896b17fa002c03b89f10f8605a46a782f91aca0b046ee8dcd18ee0c54189826f00523634393809f029e010427181df0fda1bfc4ba88810222011a007c9eb13e6312c07e8be903b206644f7802f00ee27c40028c7700060a3c4b5814f05f22ff43c681df0fda03240b48d4f0142003c00b81e308ca1e5413e809f0082138c0b383150e5e00ec4c480bb02e1059e4f582b9054e1bfc6258be903b225ac017807713e6001463b819903be1fb45fe844f00b2059c4c480bb02e205e41ea868b00db168c298806c82e32ff40b380c913e21f0c6e68176814300bc03b89f10f8605a46a78c4b17d207644b580c9000a31dc0cc814f03be1fb45fe89f3089e3734137801902ce262405d8171014205de6c684fb010a1dd42fa80f882e327ac4f9844f051e013c43a823d0e9e060a0b4c9eb13e6113c1478089086a0674137858502fe00cc02788750f61053e4f58003186e2fa40ec81cd13e6312c09780690c5201543348239017104ae4f589f304de112c0bc83a702fe051c47b40fd93d601dc4f889f30f8600141478035007a04ac29980fd0b32053c4f8800703d20fc4184414f85021d5c18982dd10860d2c2e6414793d610ac14780830f2600cc03140a18722028207ec9eb0876051a070c11313e2001c09c80bc805f27ac0178525051e27cc18b80e1047a03f42e482dd087a1d3c11c40fd93d6001414788ff057227cc18b8525029e27ac002828f11fe0ae44f983170876033c07e414f829e03f4067c9eb00060a3c067413593d60a3c0b440a193d61724055817e805f27ac017823d13d605ec29b80d5000a27ac147817104fe23fc2ee84f30a4a0b8c050402f93d601dc1478177005e04d43a7818282ef1f0c4f841758f02044c4f88729028a01fa050c11313e2001c05083b9108505ce4f58013002e078c0d441718bce0ae413f4167800a31dc625807313e1044e089807682b327ac0028c77000630dc00581df0062056429d41618692186a0accb69034905066b2816a823f05044f68633023d055e2fa80f882ab249c4f5414f93d617740a3c5a302c1050e05983c8826b008400e82e3042504b62108d8c823f13a44fb411b85fe27aa043c549010d04562c189ea822327cc68a8108821f230c0ea403b986e16c401d85f918c2318c41885d70f71042667f88d8820f30dc5fe81fb09d604bc6b28049121a162c6a78105925a0b5a07ec45313e503e620c848313e901ee61b85b10c5601ea07bc1c5039a13ac31481a1021d01ce5f4820513de1cbc0398467103612041f74073986e01ca074cc3708ae06fc2f985e104c1012602489ee81c314941014051869223a2002c077000a044c02889f081bb0b3c035880481a701dc0a381410ee5034637080e881971bcc2a440c993e227ac14780db0196045c064819b01b9033e11c81bd1079032e03b80070eb60e32064c19500ed02ee16b87f901d102e62a882f5015f150445d40a79092216424a409d8cfe27aa04bc3ff0305025628a891a810f35444fa82d901d101de4f589f5086a0b9c237407397d227bc102872f035901ae4f983770601019641280450335012e003882502ba22b4022876c800b04c40868004808b050c09d81c6800b1bb4002403b876600c443740398862067a016c123096100964a088df12360cb2002c9eb000a27c4003828b004a044c24a85a900d600e44f8828b000e009408984950b520e342cb802d13d600144f9842b12ae00ec11c833b0ce500ee4f989f1004a00b400289eb000e0a2c1c6813105f20c5446983910b2e044c24a85a90f16255c21586ef088a0a3c08683430cd6268c1b68291007e154c02b87ef03921cdc2e481b10fca21da01cc9f10516001c0128113092a16a41c68597005a1ffc01c801d004225da01cc9f3000a27ac4f8828b000e009408984950b521e2c016838d0b2e1ffc222828f062a10ac1c8803902fa048c0c1808303d500e64f9831501e205f40398690804b27c401289f313ea0044002808713d5009600289f313d610ac2f8806704c500164f889eb000a001c145828f004a02744c6860b100206142d48597032610dc04b89ec804b00944f780450516001c68a8039000612045f481d90f1a30dc0e684eb17fa1cbc0328381045a1fb40028d8d13e6359401d828b000e00140258113071a061442c809480970bfc4f5403b93ea353c089838d10e2262467f8185012a373403082d706f217cc42684fb0eea227c6bd8899008500e601d8113007100ee4f98005007600944f7804517d2000c49b81571166)) (q (ReplayFast.packedGroup 6 0x27cc22282f9085600ec18a80db0f1e10942f481bd06da0d0c2a9803f127a04c430d400993d6003c03b89f10f86057400589ed1196197c08b8113000e003400a808b0112020c1c8805b0ff6002408f813f0f4615744f9847107121c8c3dd85a9088a234c29a894d0c9a20fc1b3818f02520f7410584ad114a052438f401593d600344f88117051e19f44f589f10016044c147839100c616a408f813f0ab900364f5842b051e01f403c85ef001a003c064400d86ce27ac4f8815d00fa0eac006807507b207a41f183e1002a004c4f989eb051e000c234842b062a1e6421281eb015a0f0c26b80db0129004603b86f30196227c27d80f90081003e4f989eb001e10ac033400f800a27ac2f8800f06460a5a007c9f302f617c4131400b80ee27ac005811300060a3c4f880050f8604a4007875b031615742d480b50192004428585170969004613e85150961003e4f580050016008c0f4801113e2044c3e18119022e00a42d4855d001e02442cb813709ce06cc14d400f93d627c401181170226002c3e1801103d2046400180290b5215742cb85a30b3e04a4147800f00fa087c1fd80f30049003e4f5800f000a31dc001800b0f3e312c01181e9036a18a40978c37074a08b400889f1022636343e18ddd0232045c01485a90aba04f42d8881b0a7604c40e0813f0b2e04a414787f31a9e139c00d801f09fa373400e80c305ba210c2998d15050624344c48567114209842b580fa804b095c05684e705360ce44f9401d93d6000c3cf8c4b186e04f42d8881b030e27c4089855d0b2e139c02d817f004a0474099829b0aa609c467f801c805327ac0018129051e139c059895700fa165c232846308be05fc02d80df030e1eec28181810aa612b4174815105f627cc137837c8047002c4f887c309ce04a40898007092a12642d48597096100464f887c30252044c003815d00ca12542cb84e70b5212c2007cc4b000630dc005879f074a003c5fe81fb0c5227c40148069045a1fb44f989ef005e00d401180111a9e044405d8dcd17d207643c685b1000a31dc40d85f501f208ac04280bf0ad60a0c2b3402393d6002c27389f3062a00ec0018129051e17c431b854508be030c0028127096217243ca807d0b3e0a9c15c80230caa0afc35883fa806b27ac21589f30192040c2f8863702e607c4485402f8f8627c2014c9eb001600944f98351024a044c4f88007005212540f4828b005e27ac001828f063610ac01e803b062a05fc3e68342805f0ae42f4827a805327ac005802513e60d442d480ff063605fa012c1e302c61b3a00ec0030f3e312c61b8bfd03f618a40978d4f074a077c354818f06a6034437084fb010a1dd41bd80f8803327ac05783a705a9003e4f9800b022627c40038551001e0ee405285f6801f003c4f9855113d627cc04880ab02de172c1798694801f002c4f8811313e6056c0db85970aa217da005c9eb13e6002c02a8113001e006411c801d004a0cc406081830aa202e402980d904a500764f589f30016038c227801c804b27ac4f9811313e2066c0c480b8803b007400582b5073500664f5800b01d627ca005c9eb005e27c403b8113001e1a746e68d1513e6000c61b828f0062312c5fe80c9001607ec00c8be900d207643758903045a1fb401a8cff10560de401b8d4f011210d417385a5004a27ac01b8d4f086a27c417389f300720d1c0028c771896000c61b803117fa00645f481d90dd616c44f786e50092206c5bd86690e0a1fec0a683ec804b17cc01281c30f2200cc1e78063025a00a2012c9eb006e353c21a802f13e2044c17389f300720d1c2d28089006a00644f786e5051e08e41f683670cd6154c03180250312066a01cc9eb051e00dc6a78089033a27cc040826e806f001463b8c4b005e000c4f8801900d230dc5fe800b03f600c45f481d90dd6240c11687ed00ee044c34e80c9058237746e68d1513e6042405d8037062a363427d845d0eea03e403985f4806f001463b8c4b17fa00644f8803700e617d201bc9eb00ee312c017800313e200640348c3717fa002c0fd803117d207643758903045a1fb468a89f3021202ec01a81130d3a03241608ddd1b9a03e4115845d0eea3634469842b006e209c02588250336165c03f81890b52051c11c86910cd615b201bc9eb13e61dd46c6828f006e01c411e80f0806f27ac3ba8d8d085627cc225802f003227bc372828f1282154c0c880ec806b005c00a80a10033006401a8423001d00d601b804713e201dc089869d09ca27cc01a803908f5011e3ed8182806f27ac00c8037008e02246a789eb01de267400e800518ee3634414802f13e201dc089800f0d3a03241608ddd000630dc5fe81fb1b9a345407a8c4b16d233fc3168511027a0cc40ff81af16f6045409781ab01d220ac2f986e101f2032c11580418eea117200cc9f30082113c00c404193d6010411e828f0306020c1fd404793d60a3c34d404193d601dc4f881130d3a27cc31d803909ca11ea01cc9eb022627c400385970b3201f405b40298de6021c27d80850eea03e40408520801f27ac03b8113051e27c400287c3001e003400a818900fa1e540cd82a7057200e44f58005001e003400a879513d627c42d480ff051e01f44f781130312066c4f980290b2e1c8c1fd815501ae0354029402993d600bc4f880770f8616a4147807d0226) (q (ReplayFast.packedGroup 6 0x4fc1ef8050800327ac00985970002003c008800d0eb617dc00589ed0012044c68a807719fe001463b8003186e312c5bc89f1021a2da407b812f105604c44f98379009a37346c6870f11020054413819b00fe05b400c885b11ea353c0a0401593d600240028c77000630dc625800b16f227b4000801316d203dc097875b0022001c08989f306f234540268cff001e00346c688b302be0374046872b0cd215f2009c9eb0002002400589ed00ee001c08989f306f234540268003001e33fc6e6800518ee36345bc8c3713e2312c2ae806509be057c45e884d16d235946bd80f7025e20ac064816a802300342a889f28003046c4f589f3062e00342a68113000e002400988b3059e01ac0b28525040600440cb8003051e27c400a801313e627ac16e80010a4a003433f83170a9a001c004800b13da044c45984df02ca06ec00c850d00ae0f7c0e4801a802b22ec2e4807d04a611a40a180930b5207542ae875b0ae9004e08989f1126e0192008c9eb13e600340098017015d001e00589ed0cea19c408989f1000e16a409f855c800f27ac004800b13da044c0068005051e004426c8671003e137c21b8015018a31dc0018c3718962de45b480f7025e07140cc822d19fe1aa400e8d4f0cea05d404e8dcd1b1a27c400380bd027e04e42ae8121109a214c6bd8151004227ac001828f0fca117c292851900ba222c4bb40218f76246401089eb001627b433a89f10ce200340028007022602f409c800116d231dc5bc80030b6e27cc4ae802b0d4a07ca010c6e101a213ec04281570ee9007e089819b13e100764f5800d0a820a3c00880030112169405984350cda17bc1cc824f128500564f5800d000a0a3c00884d9001627b43388113000627c44fa80890b4a066c198824b0bde026c0a14011801627b433a8671022627c400381e90179003e4f887c300ed003600689f10f8601da006c9eb00122ff46258003186e002c5bc87150b62001463b81c5039a240c097815913e2363408980311b9a33fc006800f1a9e00545b481a50dc202ec27d80111aca0074098855d024221346bd85c10eea007c4f88007001627b42db80c912c21b4409a86e50b260c1200fcddd1076017c44d873e803b27ac0088d65001236346e6800d17fa312c0018c3700162de438a85b1000a31dc0e281cd120604bc0ac800f1a9e33fc018801516d2069437080bb09f627b408989f11a2a17d40308d6d0eea00746bc8d7b080a225c42686510aba1ab40588042803b27ac0048d8d0022001463b8003186e002c5bc81c5039a1c54481812f19fe003c6a78031189616c45fe800d002a2da40d286e113da056405d8d650036345403087750bea35b46e684fb13e21cfc22a81d100bd006e0708019801627b408989f1027605b442b807e80230054006800b13da044c4f8818d023e00644f581450012002c08f89ed031a001463b8003186e2de40e281cd0e2a240c0978cff0062312c2d88bfd001a00545b481a50dbe003c6a78dcd02b23634089828f13e22094098855d01460b042d488530fca0c1c4f98d151bba0de42f980110a4a043c22f810a803301fc0c0885702d9005600589ed0226002426f89f1000e00542d4815d0929005600589ed0226002426f89f1000e20940ae876d002a05b46b2808b13d633fc004800518ee000c61b800b16f207140e68715120604bc68a882b13e60de40078d4f001a37345fe8c4b0b6205644f889ed0ff636341478007022e19640a58045099a054c4aa86e3126e05aa00ac009001627b4089818d11960332007c00d0012002c4f6800f028a034c4f5828f000602240ce85a5086a27c400380a707f617bc33681e902860e641fa8942801f27ac006828f000602240ce85a5086a044c4f88007001e2164053855d00fe07a42cb818701660e644f9894305fa0fd40e5400f801a002400589ed0226137c413800b13da044c4f8807f01c2216c0b6400d85fe27aa004c9f313d600344f589f1000e044c0048499021a002c4f681310c2210ac1478187006604fc2a380c6801b27c4003811300121264086800b13da04c43088077092a1e042d4859712ae0a3c2158391020200340b081230106234c348400d93d627c4003811300121264086800b13da04c430884950b520a3c0bf810100fa0582004c9eb13e61114006800913e20a2c0f4800f051e234c215803b062a00544f9800d00310056064839105f2005403b87c313e1005600a85e90a9e16fc13e842506b6009c1d7401593d6373406481e913e60be41ba801506ce016c68a8cff13e20a2c63b8003186e002c5bc81c5039a1c54481812f10560b046ee8c4b0b620a3c06d804d1aca045c08c807713da044c00e80891a9e0444082801b0b520824630881b0bea01846b6822b0abe069c1e9883b121e11cc0ae85290262157200ec9eb00b627cc06482f913e20a2c63b8003186e002c5bc81c5039a1c54481812f1bba0a3c06d89ed0ff62ff41bc8d15009a33fc6b281e900ee312c23481bd0cd60d0c1b6817f007a154c0ce8be90152012408385fb1a9e242424784730e0a01ec0e785671ada08d4118808e803727ac00d89eb0252017419e8599037a19aa00dc2390cd605fc2cc802c802b27ac17c8003051e008404185d908d209740378099012616fc345400d93d607a4147800300fa11a41d589f1022e0464007800b13da) (ReplayFast.packedGroup 1 0x13d6003400985410262004433f8007022627cc14782f9000220a420b841b04de29940c4807d06ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800080050000000800010000000000400a0008020000860000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800080050000000800010000000000400a0008020000860000004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800080050000000800010000000000400a0008020000860000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 53, 54, 59, 77, 87, 101, 103, 114, 156, 175, 204, 206, 219, 235, 250] 0x4000800080050000000800010000000000400a0008020000860000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j10.mp hpred)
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
    exact (j13.mp hpred)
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
    exact (j9.mp hpred)
