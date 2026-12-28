import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x16e2bc548a7)) (.fork (leaf 0xc21442784d) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1be36c6585b)) (.fork (leaf 0x1021c437851) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1722dc4c839)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x12e25449883) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1622bc568a9)) (.fork (leaf 0x1ae17c2b853) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1de3ac658ab)) (.fork (leaf 0x106a0b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xee19c31847) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xae12423843) (leaf 0x7e0dc17827)) (.fork (leaf 0x17a2844e81d) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1da2f4568a5)) (.fork (leaf 0xe615c29843) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023846f8a1)) (.fork (leaf 0xfa1d439835) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x17e2dc5789f)) (.fork (leaf 0xea1b432863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x12620c09803)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x16a2cc52835)) (.fork (leaf 0x1b61742d81b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x14622c41803) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b235c4b857)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x20238440861)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 83 [84, 87, 91] (by decide))⟩,⟨(up h 40 [39, 38, 48] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 86 [82, 94, 118] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 90 [89, 82, 26] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d62bc558a3)) (.fork (leaf 0xe214426811) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1c23746a89d)) (.fork (leaf 0x1e61ec39853) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1822f45a8ad)) (.fork (leaf 0xce19431843) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x16e2d4598a3)) (.fork (leaf 0x1b21642b855) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea3646a895)) (.fork (leaf 0x1d21c434867) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1722dc1c837)) (.fork (leaf 0x1be2844f897) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1de2c4578a7)) (.fork (leaf 0x1aa1d42a845) (leaf 0x120890))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1da39462865)) (.fork (leaf 0xf21dc33857) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ca19422825) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xa611421803) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ee2dc53897)) (.fork (leaf 0xfa1742d81d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13a2444688b) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1b235c4c859)) (.fork (leaf 0x1da1b42682d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1da394568a5)) (leaf 0x10e1a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 85 [87, 81, 117] (by decide))⟩,⟨(up h 40 [38, 56, 8] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 87 [88, 83, 119] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(bitC h 15 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x15e2b45588b)) (.fork (leaf 0x1a21842884f) (leaf 0xb5563234))) (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xea1cc29833) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1021842e859) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1aa25449815) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1822c457891)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1b635c69853)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x107607262))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0xba1642a815) (leaf 0x11f88e))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1e63ac718a3)) (.fork (leaf 0xfa1d432855) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x2023045e8b1)) (.fork (leaf 0xea1a432845) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762744d88b) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1b616c2581b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15226444809) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c23646b8d5)) (.fork (leaf 0xda1ac2682d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1c22844f899) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 85 [86, 87, 69] (by decide))⟩,⟨(up h 40 [39, 48, 104] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 88 [87, 96, 72] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x17a2c4568a5)) (.fork (leaf 0xe616c2a853) (leaf 0x11d80a))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1822fc5d8af)) (.fork (leaf 0xe61ac33863) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x79072)) (.fork (leaf 0x13225c4a889) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1762dc598a3)) (.fork (leaf 0x1b21642b819) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1021fc3783f) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1d61bc3686b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xb613425843) (leaf 0xee19c2b847)) (.fork (leaf 0x1be27c4b81f) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1de2fc5788f)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xcd593242))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1de3b4758e3)) (.fork (leaf 0xee1cc2b837) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1d636c6588b)) (.fork (leaf 0xde1a433863) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xca13422843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ba2744d895) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15e27c4788b) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ea3946a8c5)) (leaf 0x1ca2b4528a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 86 [88, 82, 94] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 87 [95, 71, 119] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1722a453889)) (.fork (leaf 0xc214427849) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1722d44c839)) (.fork (leaf 0x1be17c2b84f) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1aa2644a893) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1622bc56831)) (.fork (leaf 0x1ae17c2b817) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1d638c5586b)) (.fork (leaf 0x1021e434839) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e635469893)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x105e04262))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ba2744a81d) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1da2f45682d)) (.fork (leaf 0x1aa1642a853) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1d6394718a3)) (.fork (leaf 0xea1cc2a835) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1ca19431825) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1322240c809)) (.fork (leaf 0x1b627c4e89b) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ea2e45a835)) (.fork (leaf 0x1b616c2984b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e634c59873)) (.fork (leaf 0x18628c41803) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ee37c6b857)) (.fork (leaf 0xe21b43584d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x2023e440879)) (.fork (leaf 0x1822844f89d) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 84 [83, 92, 68] (by decide))⟩,⟨(up h 40 [39, 36, 48] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 86 [94, 118, 22] (by decide))⟩,⟨(up h 42 [41, 44, 106] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d62bc5582b)) (.fork (leaf 0xe615c2a853) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1e61cc29833) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xd619431843) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x5b036)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1762d459893)) (.fork (leaf 0xf21642b849) (leaf 0x12581a))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1021f43d83d) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1d21a433849) (leaf 0x133836))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xda19426845)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1de2c45782f)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1e23a472869)) (.fork (leaf 0xfe1dc39857) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x10f1c5)) (.fork (leaf 0x390360680ca18822024) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x4207c0e81b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xba1542681d) (leaf 0x128820))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x15a2744680d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfe1bc35867) (leaf 0x13683c))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1de3ac578ab)) (leaf 0x388590aa14c29051822))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 85 [87, 117, 21] (by decide))⟩,⟨(up h 41 [42, 43, 57] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 87 [88, 119, 23] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d62b4558a3)) (.fork (leaf 0xc214426849) (leaf 0x11b806))) (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e61dc39863) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1021842c821) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e22c457831)) (.fork (leaf 0xc21642b855) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1e23b4758e5)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e636c69893)) (.fork (leaf 0xd219c32829) (leaf 0x10960b264))) (.fork (.fork (leaf 0xd212423809) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0xea1642a815) (leaf 0xc758730c))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1ea1d432835) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x19631461883)) (.fork (leaf 0xea1b432825) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x7a0d40e815)) (.fork (leaf 0x17627c4d893) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x16e2cc53837)) (.fork (leaf 0xba16c2a84d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1f23d4798d5)) (.fork (leaf 0x13623445883) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1b43282d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x14227c4e89b)) (leaf 0x14227448821))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 85 [86, 81, 117] (by decide))⟩,⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17a2c45682d)) (.fork (leaf 0xb615c29843) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1101df)) (.fork (leaf 0xf21d439865) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe619c31823) (leaf 0x12d82a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x640a813024043084)) (.fork (leaf 0x1722644a889) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1e62dc59893)) (.fork (leaf 0x1b617c2e85b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x2022043f861) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1d61b43582b) (leaf 0x10de14426))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xbe16c2b853)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0x1ae1642b853) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1da3ac658ab)) (.fork (leaf 0xee19c2b837) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xd219c23827) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xca15424845) (leaf 0x7a0d416825)) (.fork (leaf 0x1ba2844e895) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xc217c2b81f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x14224446889) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1ba36c6585b)) (.fork (leaf 0xde19c2782f) (leaf 0x13783e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ca2d4568a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 86 [88, 94, 22] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 41, 107] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x16e2bc53827)) (.fork (leaf 0xa213c26811) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1021c428831) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1822e45a839)) (.fork (leaf 0xfe17c2b84f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1622bc56891)) (.fork (leaf 0x1ae15c29847) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1d638c658ab)) (.fork (leaf 0x1021e43a859) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1b635469853)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1318b2))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xee19c1b827)) (.fork (leaf 0x17a2744a88d) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1da2b45288d)) (.fork (leaf 0xe616c29843) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1e63ac728e3)) (.fork (leaf 0xea1cc32835) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1ca1d432863) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x18620c21803)) (.fork (leaf 0x13e2744d88b) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1722d452895)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee3cc69873)) (.fork (leaf 0x14624c41803) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1be35c63857)) (.fork (leaf 0x1d61ac3182b) (leaf 0x110619268))) (.fork (.fork (leaf 0xba13425845) (leaf 0xea1cc32863)) (.fork (leaf 0x14227c4e899) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 83 [87, 91, 19] (by decide))⟩,⟨(up h 40 [39, 38, 8] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 86 [82, 70, 118] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1d62ec578ab)) (.fork (leaf 0xb615c2a853) (leaf 0xba56d236))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1e61cc31853) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1822f45689d)) (.fork (leaf 0x1c619c32863) (leaf 0xf15db256))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x4f01e)) (.fork (leaf 0x1ae27c4b893) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xc21642b819) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x104a07) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ea3746a855)) (.fork (leaf 0xf21a433829) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd216424809) (leaf 0x20230440841)) (.fork (leaf 0x1be2fc5089f) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1de2fc588af)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xca58d240))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ea39452865)) (.fork (leaf 0xf21dc2b837) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ca354648c5)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x13e25c0f817)) (.fork (leaf 0x1b627c4d81b) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xc21742681d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15a2744688b) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1c23646a899)) (.fork (leaf 0xe21bc3584f) (leaf 0x11562326a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1622bc568ab)) (leaf 0x16629451883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 85 [87, 93, 117] (by decide))⟩,⟨(up h 41 [42, 43, 45] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 87 [88, 95, 119] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x15e2b45582b)) (.fork (leaf 0x1a21c42884f) (leaf 0xb6565234))) (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf61dc39853) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1021842e821) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1aa2744c895) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e22c457891)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e635c69893)) (.fork (leaf 0xf21a433865) (leaf 0x1328b4))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x7a0ec1a833)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0xb215422815) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1da39471865)) (.fork (leaf 0xea1942a835) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x202304588a1)) (.fork (leaf 0xd219422825) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1722dc53897)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12789e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1922a444809) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f23646b8d5)) (.fork (leaf 0xe21b42682d) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1c22844f891) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 85 [86, 87, 21] (by decide))⟩,⟨(up h 40 [39, 56, 104] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 88 [87, 72, 120] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 91 [92, 83, 75] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x17a2c45688d)) (.fork (leaf 0xe615429843) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x820c416829) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1822fc5b89f)) (.fork (leaf 0xd619c31823) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x610a212422843084)) (.fork (leaf 0x1b22644b889) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x1b21642a849) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x2022043f87d) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d61ec3686b) (leaf 0x10d613424))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xbe16c2784b)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0xb215c29847) (leaf 0xce595242))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1da3ac718cb)) (.fork (leaf 0xfe1dc33837) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xde1a433847) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1422741081d)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xc217c2d84f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x12223c46889) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1101d9)) (.fork (leaf 0xde1ac2782f) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1ea3cc6a8d3)) (leaf 0x16a2b4548a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 86 [88, 94, 70] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 41, 35] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x15e2b4558a3)) (.fork (leaf 0x1a214427849) (leaf 0xb4561234))) (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1e61ec3a873) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x17a2ec5983b)) (.fork (leaf 0xfe17c2781f) (leaf 0x12a824))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x10ea1b)) (.fork (leaf 0x1aa2744a893) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e22c4578a9)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x123896))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x106605262))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xf61ac1d82b)) (.fork (leaf 0x17a2744681d) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0x1aa1d42a853) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1e6394718a3)) (.fork (leaf 0xf21d432835) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x118a2f)) (.fork (leaf 0xda1a432825) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x10613f) (leaf 0x19222424809)) (.fork (leaf 0x1762744d893) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ea2d452835)) (.fork (leaf 0x1b616c2981b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15224444809) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ee35c63897)) (.fork (leaf 0xda1ac3282d) (leaf 0x11161b268))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x2023fc4087f)) (.fork (leaf 0x14227c4e821) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 85 [86, 87, 81] (by decide))⟩,⟨(up h 40 [39, 36, 104] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 88 [87, 84, 120] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1d62ec5588b)) (.fork (leaf 0x1a615c2a853) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1fa2f45689d)) (.fork (leaf 0xe619431843) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x6704e)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1e62d4598a3)) (.fork (leaf 0xf21642b819) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023c4778ed)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf21a432849) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xbe15c27847)) (.fork (leaf 0x13e25c4781f) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1de2bc5588f)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x121812))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1d239464869)) (.fork (leaf 0xee1cc33857) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1b232462889)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x130830))) (.fork (.fork (leaf 0xca12422843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x13a26c4a88d) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xfa1742681d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x15e2444788b) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1f23646a899)) (.fork (leaf 0xde1ac3382f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1ea3cc5a8b3)) (leaf 0x1ca2a4528a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 41 [42, 43, 105] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 87 [85, 71, 119] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d62b45588b)) (.fork (leaf 0x1a214426849) (leaf 0xb8569236))) (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1e61ec39863) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x17a2ec5689d)) (.fork (leaf 0xd619c32863) (leaf 0x12b826))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x5)) (.fork (leaf 0x16e2644b893) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1622b448831)) (.fork (leaf 0xf21642b855) (leaf 0x124898))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xf61cc3585b) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xe21a433849) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb212422809) (leaf 0xf61cc1d833)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x17e2c4578a7)) (.fork (leaf 0x1aa1642a815) (leaf 0xc8589310))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1d239462865)) (.fork (leaf 0xf21dc39857) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ca1d432845) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x13a2540e815)) (.fork (leaf 0x17627c4d88b) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xfa1742d84d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x19623445883) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1b235c64859)) (.fork (leaf 0x1da1b43284d) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1be36c4f89b)) (leaf 0x1c22844e821))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 85 [86, 69, 117] (by decide))⟩,⟨(up h 40 [38, 36, 104] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 87 [88, 83, 95] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1622b44682d)) (.fork (leaf 0xb615c29813) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023846f8dd)) (.fork (leaf 0xfa1d439865) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x17e2ec5789f)) (.fork (leaf 0xe61ac31843) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1b22844c889) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e62ec59893)) (.fork (leaf 0x1b61742d84b) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ea3cc59873)) (.fork (leaf 0x2022043c861) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee3646b897)) (.fork (leaf 0x1d61ec3786b) (leaf 0x10e615428))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xf61cc2d853)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x1ae17c2c857) (leaf 0x122894))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ae35469853)) (.fork (leaf 0xde19c31847) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x15a29416825)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1722dc54839)) (.fork (leaf 0xbe16c2b84f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16228448889) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1be36c698cb)) (.fork (leaf 0xfe1bc2782f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ea3cc728e3)) (leaf 0x15e2a4538a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 86 [88, 70, 22] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x16e2bc538a3)) (.fork (leaf 0xe21442784d) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1b634c6585b)) (.fork (leaf 0x1021c437831) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1f22e45b839)) (.fork (leaf 0xbe16c2781f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x16625c49883) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1822c4578ad)) (.fork (leaf 0xae14c23817) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1021e43a869) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1b635469893)) (.fork (leaf 0xce18c23827) (leaf 0x131832))) (.fork (.fork (leaf 0xce12423843) (leaf 0xde19c17827)) (.fork (leaf 0x1ba2844e81d) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17a2b45282d)) (.fork (leaf 0xe615c29813) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x2023846e8d9)) (.fork (leaf 0xea1cc32855) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xea19431845) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x14620c11803)) (.fork (leaf 0x13e2744d893) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ea2d459835)) (.fork (leaf 0x1b617c2d84b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ee3cc71873)) (.fork (leaf 0x18622c41803) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1d61ec35863) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd219c32863)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 83 [81, 87, 91] (by decide))⟩,⟨(up h 40 [39, 38, 56] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 86 [82, 94, 22] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 90 [89, 122, 26] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1762bc5588b)) (.fork (leaf 0x1a214426811) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1e61ec39833) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1822f45a89d)) (.fork (leaf 0xce19431823) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x87)) (.fork (leaf 0x16e27c4b893) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x16e2d459893)) (.fork (leaf 0xc21642b849) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1da3ac5686d)) (.fork (leaf 0xf61ac2d83b) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3746a895)) (.fork (leaf 0xf21a433849) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xd214424809) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1be2844f88f) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17e2c45788f)) (.fork (leaf 0x1aa15422815) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1da39452865)) (.fork (leaf 0xf21dc33837) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ca354628c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xbe15c0f817)) (.fork (leaf 0x17627c4d81b) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ee2dc53837)) (.fork (leaf 0xc21742a84d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x15a2444688b) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1c23646a8c9)) (.fork (leaf 0xe21bc35867) (leaf 0x114e22442))) (.fork (.fork (leaf 0xde14427847) (leaf 0x17e2dc578a7)) (leaf 0x14e29451883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 85 [87, 93, 69] (by decide))⟩,⟨(up h 40 [38, 8, 104] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 87 [88, 95, 71] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d62bc568ab)) (.fork (leaf 0xe214427811) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1e61d439853) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1021842e851) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023f4768bd)) (.fork (leaf 0x16a2744c895) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1822c457831)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e635c698c3)) (.fork (leaf 0xe21a433865) (leaf 0x10760740c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x720dc1a833)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0x1aa1742c855) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1e63ac71863)) (.fork (leaf 0xfa1d432835) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x2023045c8b1)) (.fork (leaf 0x1ca1d434865) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xda1341680d)) (.fork (leaf 0x1b62744d88b) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1722dc59897)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x12781e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19226444809) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xe21b43284d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1ba3544e895)) (.fork (leaf 0x1822844f891) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 85 [86, 87, 117] (by decide))⟩,⟨(up h 40 [39, 56, 8] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 88 [87, 96, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 91 [92, 89, 75] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1da2c4568a5)) (.fork (leaf 0xb615429813) (leaf 0x11d88a))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1822fc5b8af)) (.fork (leaf 0xd619c31843) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2102202402803004)) (.fork (leaf 0x1422644b889) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1762dc59893)) (.fork (leaf 0x1b21842c855) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1d61b435863) (leaf 0x10d613266))) (.fork (.fork (leaf 0xd613425843) (leaf 0xa213c2684b)) (.fork (leaf 0x1be27c4781f) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1de2bc4782f)) (.fork (leaf 0xbe1642b853) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1de3b4758cb)) (.fork (leaf 0xfe1dc33857) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1d636c6584b)) (.fork (leaf 0xee1bc34867) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xca15422843) (leaf 0xf616c1d81b)) (.fork (leaf 0x13a26c4681d) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1822e45b8b5)) (.fork (leaf 0x10315d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15e27c4780f) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xfe1bc3582f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1ba36c6a8d3)) (leaf 0x1ca2d4528a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 86 [88, 82, 118] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 41, 47] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(bitC h 45 0 1 (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3a05c0b015229852028)) (.fork (leaf 0xe214427849) (leaf 0x11a804))) (.fork (.fork (leaf 0x15e0c417827) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf61d439853) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x17e2f45d83b)) (.fork (leaf 0xfe17c2b81f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023e47a8b9)) (.fork (leaf 0x16a2744a893) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1822c4578a9)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x123816))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1d632c5586b)) (.fork (leaf 0x1021e42c839) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b635c698c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0x105e04406))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1da2b44682d)) (.fork (leaf 0x1aa1742a853) (leaf 0xc4581300))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1e6394718c3)) (.fork (leaf 0xf21d432855) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xea1b434865) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x15222414809)) (.fork (leaf 0x13e2744d81b) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ea2f45a835)) (.fork (leaf 0x1b61ec2d853) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13224444809) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1be35c4b857)) (.fork (leaf 0xda1ac3284d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2023f44087d)) (.fork (leaf 0x1c22844f89d) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 87] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 88 [87, 84, 96] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 86 [70, 118, 22] (by decide))⟩,⟨(up h 42 [41, 46, 106] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1d62ec558a3)) (.fork (leaf 0xae15429813) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xd619431823) (leaf 0x12c828))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x6604c)) (.fork (leaf 0x16e27c4b817) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1b21642b849) (leaf 0x12589a))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1de3ac5786f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1d21a433829) (leaf 0x1338b6))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xea1942a845)) (.fork (leaf 0x1be27c4b88f) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17e2bc5588f)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1f23a472869)) (.fork (leaf 0xfe1dc39837) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x240280300400420780e010) (leaf 0x1ae324638c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1422744d895) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1288a0))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x13e2444788b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1b235464859)) (.fork (leaf 0xde1ac3384f) (leaf 0x1368bc))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1722dc5a8b3)) (leaf 0x16a2a4528a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 85 [81, 93, 117] (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 87 [85, 95, 71] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 8, 32, 48, 80] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d62ec568ab)) (.fork (leaf 0xe214426849) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xf61cc31853) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023c460881)) (.fork (leaf 0x1aa2744a815) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1622b454831)) (.fork (leaf 0xb215c2a849) (leaf 0x124818))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1e23b4758ad)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e636c69853)) (.fork (leaf 0x1d21a433865) (leaf 0x10960b414))) (.fork (.fork (leaf 0xa212422809) (leaf 0xee1cc1b833)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1622bc558a7)) (.fork (leaf 0x1aa1d42c855) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ca38c62865)) (.fork (leaf 0xf21dc39867) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1c632c61883)) (.fork (leaf 0x1ca1d436865) (leaf 0x12f82e))) (.fork (.fork (leaf 0x10210418821) (leaf 0xba1540e815)) (.fork (leaf 0x1b627c4d893) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xba16c2a81d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x15623445883) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1c23646b859)) (.fork (leaf 0xda1942682d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ba36c4e89b)) (leaf 0x1822844e821))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 85 [86, 93, 117] (by decide))⟩,⟨(up h 40 [38, 36, 56] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 87 [88, 85, 83] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1da2c45688d)) (.fork (leaf 0xe616c2b853) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1181df)) (.fork (leaf 0xf21d439835) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1c61cc33863) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1b22644a889) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1b61742d853) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea3cc71873)) (.fork (leaf 0x2022043f841) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1be3646b857)) (.fork (leaf 0x1d61bc35863) (leaf 0x10e615266))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xee1cc2b853)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0xbe1642b817) (leaf 0x122814))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1ee1dc33857) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ae35469893)) (.fork (leaf 0xee1bc33863) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xca15426845) (leaf 0xda19416825)) (.fork (leaf 0x17a2844e88d) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1722dc5a839)) (.fork (leaf 0xc217c2781f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x16224446889) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1de1bc3384f) (leaf 0x1378be))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1da3ac728e3)) (leaf 0x1ca2b452825))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 86 [88, 70, 118] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1622a453889)) (.fork (leaf 0x1a21442784d) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1b632c4d85b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1722d454839)) (.fork (leaf 0xbe15c2781f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023e47b8e9)) (.fork (leaf 0x13a2644a893) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e22c4578ad)) (.fork (leaf 0x1ae15c29817) (leaf 0xd259d338))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1d638c6586b)) (.fork (leaf 0x1021e43a839) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e6354698c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x105603262))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x620bc1682b)) (.fork (leaf 0x17a2744a81d) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17a2b44682d)) (.fork (leaf 0xe616c29813) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1d6394718c3)) (.fork (leaf 0x1ea1d439865) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1ca19431845) (leaf 0x12e82c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x12222408809)) (.fork (leaf 0x17627c4e89b) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ea2e45a895)) (.fork (leaf 0x1b617c2d81b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e638c59873)) (.fork (leaf 0x18624c41803) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x110619430))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x2023c440871)) (.fork (leaf 0x14227c4e891) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 84 [83, 88, 68] (by decide))⟩,⟨(up h 40 [39, 38, 104] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 86 [94, 70, 22] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1d62bc5588b)) (.fork (leaf 0xae15429843) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1e61cc31833) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x17a2d45689d)) (.fork (leaf 0xe61ac32863) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x5602c)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1762d4598a3)) (.fork (leaf 0x1b21842c857) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e23bc758af)) (.fork (leaf 0x1021f43d86d) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea3544a855)) (.fork (leaf 0x1d21e434867) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xba15426845)) (.fork (leaf 0x1be2844f81f) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1de2c45788f)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfe1dc39867) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xee15c1b817)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xfa1742a84d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x15a2744888d) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1c23646a859)) (.fork (leaf 0xe21bc3384f) (leaf 0x115623444))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1da3ac568ab)) (leaf 0x16629c51883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 85 [87, 69, 117] (by decide))⟩,⟨(up h 41 [42, 43, 33] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 87 [88, 71, 119] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1762b4558a3)) (.fork (leaf 0x1a214427811) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1c23746d89d)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1822f45d89d)) (.fork (leaf 0x1021842c851) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1622bc48831)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xfe1ec3983b) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e636c698c3)) (.fork (leaf 0xd219c32849) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xb212423809) (leaf 0xea1cc1a833)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0x1aa1642a845) (leaf 0xc758723e))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea39471865)) (.fork (leaf 0x1ea1d432855) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ca1a432845) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xde13c1780f)) (.fork (leaf 0x1b62744d81b) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x17e2dc59837)) (.fork (leaf 0xc21742d84d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f23d4798e5)) (.fork (leaf 0x11e23445883) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b235c6a899)) (.fork (leaf 0xfa1b43284d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1be35c4f897)) (.fork (leaf 0x1422744c821) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 85 [86, 81, 93] (by decide))⟩,⟨(up h 40 [39, 8, 104] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 88 [87, 72, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1da2f4588ad)) (.fork (leaf 0xe615429813) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x10d1df)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1822fc5789f)) (.fork (leaf 0xe619c31843) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2402803004003004)) (.fork (leaf 0x1422644a889) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1b21e42c855) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ee3d479873)) (.fork (leaf 0x2022043f879) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1d61b43584b) (leaf 0x10de14266))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xb215c2a853)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0xb215c29817) (leaf 0xced96242))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1da3ac7186b)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ae354698c3)) (.fork (leaf 0xde1a433827) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xca13424845) (leaf 0x14227c1081f)) (.fork (leaf 0x17a2744d81d) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1722dc5a899)) (.fork (leaf 0xc217c2b84f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ea3545a875)) (.fork (leaf 0x14224447889) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1be3746d85b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1be36c6b8d3)) (leaf 0x1ca2b4548a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 86 [88, 94, 118] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1762bc568ab)) (.fork (leaf 0xc214427811) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1e61d439863) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1762cc5583b)) (.fork (leaf 0x1be17c2781f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x110a1f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1622bc54831)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1b635c69893)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x106e06262))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1622b41882d)) (.fork (leaf 0x1ba2744681d) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0x1aa15429815) (leaf 0x11f80e))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1e63ac718c3)) (.fork (leaf 0xf21d42a835) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x2023045f8a1)) (.fork (leaf 0x1ca1b434865) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xba1340e80d)) (.fork (leaf 0x1b62744d893) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ea2d44a835)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19224444809) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee35c4b857)) (.fork (leaf 0xfa1b43584d) (leaf 0x11161b434))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1822844f899) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 85 [86, 87, 93] (by decide))⟩,⟨(up h 40 [39, 48, 8] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 88 [87, 84, 24] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17a2b45582d)) (.fork (leaf 0xb615429843) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x17a2b44e83d)) (.fork (leaf 0xe619431823) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x6a054)) (.fork (leaf 0x117197) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1e62d459893)) (.fork (leaf 0x1b21e42c857) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023c4768b1)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21a432829) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xde19c27847)) (.fork (leaf 0x1be2fc4f897) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1de2fc578a7)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x121892))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1d239454869)) (.fork (leaf 0xee1cc33837) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1d636c658c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1308b0))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x17a2744d895) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1ba1742681d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15e27c4888f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1f23646a859)) (.fork (leaf 0x1de1bc35867) (leaf 0x11762726c))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1ee3cc5b8b3)) (leaf 0x16a2b4528a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 86 [85, 94, 22] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(filled h 41 (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 87 [83, 95, 119] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 46 [38, 14, 110] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1762bc558a3)) (.fork (leaf 0xc214426811) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1fa3746d89d)) (.fork (leaf 0xf61cc29833) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xe619c32863) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x85)) (.fork (leaf 0x16e27c4c897) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xb215c2a819) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1da3ac728ad)) (.fork (leaf 0xf61cc3583b) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xe21a433829) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1722d41c835)) (.fork (leaf 0x14227c4d897) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1622bc5388f)) (.fork (leaf 0x1aa1742a815) (leaf 0x120810))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ea3b472865)) (.fork (leaf 0xf21dc39837) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1aa324628c3)) (.fork (leaf 0x1ca1d432825) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x9611421803) (leaf 0xea1541a815)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xba16c2681d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1f23646b859)) (.fork (leaf 0xfa1b42682d) (leaf 0x114621440))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x17a2d4568a5)) (leaf 0x340380600a113c26048020))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 85 [87, 81, 93] (by decide))⟩,⟨(up h 40 [38, 48, 8] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 87 [88, 83, 71] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(low h 80 [79, 76, 72, 96, 112, 16] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1da2c45682d)) (.fork (leaf 0x1a616c2b853) (leaf 0x11e80c))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023846f8d9)) (.fork (leaf 0xfa1d439855) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xe61ac31823) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x11620c05803)) (.fork (leaf 0x1b22e44c889) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x17a2d459835)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x12681c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x12622c41803) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ee3646b857)) (.fork (leaf 0x1d61bc3584b) (leaf 0x134838))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1b235c2c857)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x1ae1642b817) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b6354698c3)) (.fork (leaf 0xde19c31827) (leaf 0x103e00260))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xea1941a825)) (.fork (leaf 0x1ba2f45089d) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1f22e45b899)) (.fork (leaf 0xbe16c2b81f) (leaf 0x129822))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x340580a012223846010) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1be36c6985b)) (.fork (leaf 0x1021c437869) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xb0d5a2b2)) (leaf 0x16e2a4538a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 86 [88, 118, 22] (by decide))⟩,⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 90 [89, 94, 26] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 0 2 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf9a1f6c8bd117605e21e3c995078d0fa659287750efe1ef21f3c7b717b21ee21f1caff16790f3e45c88b702f10f3648e87470f290f2e4098a96878f264c0bc43c5965223c45f788e8874b21d45f2887687471e545ec8792874324bc1a9439f964e213c5f2884c873b2be457e8b3c873715a45d5856a8733266445c874f0e090e5e2c58bb10b190e564cb817886cf2cb41b28baf07e90d961fc8b2c86c722d4598436186820c421afc3af075205da1aec5650ada02f42cb817c86b72ca458088e686b306b445687ef0fd10d5e59888ad06ab2b9c5664353848a0c421a8c49f093605f21a7cad116610d365138a2d167905260a3814902f90d2e59482b1170a0ab2197c433085e05da195c5030a1e0c9e4ba8a0e86470ffc202817c863f3f1c7eb425184a2388218bc2511c3d0bfe1288e1c85f3094470d42f784a238620f0c1e11a6d0bbe0f08d3485db078469942e983c234c2171c1e11a5d07c60f88d2885c307c469342db83e23492154c1f11a450a7e0f88d2083ef07dc685429d83ee342214bc1f71a0d0a460fb8d04851f07dc6814289801633ea143c225194909de1128ca284eb08946504273844a327a138c1f31905084e1098c7284db084c63840038006319211ac00318c507b662a823503da311a135c235188509a659280b10a0e04e2133c7611225099621e817684c72cb42f5826187220fc212ec8810fea215212bc1ab0e1e260c3824255827a2c92128ce150002385a018cb25027200c409f424b8356266c04780848487293c5288178847f2c9c42b86e907a508ee0fa885684532cac1ea806107b908565938855179e214a104cc7b18fa027205ac72b016a2ca20fbccff035a34020f8cd1d1a3e069640281a5165107966868b7d1a1d078e69c8d3b039b073440a8b2683c334ac0d88d2c824b33ac6748b75197d0466669811919a9002e0058ce519a633540ed800b042e08946728125192a329465b800b044a07cc672812519ce332c6668cbf1966328c11d8c9283b732a45b88caa824b33546698c8b16ca3232005c23f024a0894653821719320854644821318f2078c0f081e503e207dc0ed800b1faa3f4c604400b8016305a0edc1db184907de0fb8c2e83e307c461e41e583ca31320f0c1e118b9078e1048c6a824b089410b81f30426000c65d8cbd195232ac6528c95192e322c6468c8518e6319409281ed03c631146238c41186a0554619412598aa313c6288125045108fe112821703e6333c6688cbf046e32dc6528c970477320c63d8b5d18f908de65f8ca916da32aa11ac235186206a4619423583c630d2114c7a91649089664d81af1939085e0f98215190d07ce10b822503e607b40f18c5718b231446228c47188230d40a68c32844b000c6334217842631d210ac215000608246344215842631da001cc5f00063182109cc6d035631ba104c1e103e6316a0f0c1e503c2312a0f2c1f103ca30ea0f8c1f703e230b20fbc1f704123f4c7e88c068413002c60a41f783b6308a0f9c1e103da31220f0c1e503c230e20f2c1f103ca30aa0f8c1f103e63f447e78c0483e7002c60941f183b630820f6c1e103c630da0f0c1e503c230a20f2c1e503da3f3c7e68c0283db002c60841e583b6307a0f1c1e1184e078c0f28fcb1f922ffa0f2c00b1819078e0ed8c1a83c307840f18fcd1f9630020f1c00b181d078660e81db96423062005cb1d181500260048bcd001506e60048bcb001506de0048bc9001506d60048bc7001506ce0048bc10015001e0048ba5001500160028b4d000d06c60028b4b000d06be0028b49000d000e0028b47000d00060008b45000506b60008b43000506ae0008b41000506a60008b3f0005069e5918b1f167105f65908b1d166d05e658f8b23166905de58e8b21166505d60058b1b001105ce58b800a82e32c4c005416f9622002a0b6cb0b001505ae520800a82d328f4005416792a2002a0b2c94f0015058e39b800682c31ccc003415f8e06000a0adc7010005055e37b800682ab1b64001414d8dae000a0a5c0070da60012096c0070d9e0012094c0070d9a0012093c0030d920002091c0030d8e0002090c0030d8a000208fc0030d86000208ec0030d82000208dc0030d7e0002089c0090d76002a088c0090d72002a087c6a70011043634580088217180400441018a26002207fc3a5000903f61d1800481f70e8400240f9873a001207bc39b000903961cc8004819b0e5c00240cb872a0012064c3670001031e1ac8008818b0d4400440c383720012060c1b7000902fe0da8004817b06cc00240bb8362001205cc1ad000902de0d58004813706a40024087834e0012041c17300010206066800480ff032c002407d8192001203dc0c7000901e6062800480ef030c002407581820012039c0bf000901c605e800480df02ec002406d81020002035c07d000101a603c800080cf01dc000406580e60012031c07100090186036800480bf01ac002405d80d20012029c067000900f603280048063018c002402f80c20012016c02f000100ae0168000805300ac0004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2cc2067c1af019d193e4778b288c9323ac594464791da2ca2003c00712ad191642b8b268c8700044ae41b983721aaa320c00106d118fe0598b230e5918f60d6817a8c7706ac04243d587aa2caa31cc1a900650f4e1e98b2a874f00141d34637836206ea102c205164d18d60ff8b2683f707ec593463384022c9a101c203164d18c60d687e885570aac59442ad855a2ca2157c2af16510fce1f98b2c87bb0f7459543db87b62caa1ebc3d7165518be42a8b268c5b213c593462b83722c521fdc3fb16590fc61f88b2c8c532b44598462780122c62312cacb1661188e5698b308c432b3c598461f959a2cc209dc13b164904e609c8b248c3b1ef4592461b83561c12303c7c11649168e3db8b248b3b1efc59242978f762c9213ac0090d65084e2ce85a3167501160228b2a81b30a5c06c8cf3024a33a46758cf50f9a2c9466a8cd91986084c65480f11955076e654876519550366303827519aa334c0ed827519a6181c06c8213198a32b4139854f041209b411a857904d630fc5a88c4083b732fc66181db0425036665480d919551866122833b0625114676d84511db907f60fe8b268c2f0ef41e181768c2b19e40d181f28c2703b407481768c2335b44448d6e8c1f1094306c35108e114ae29581768c17002434c86b2827f04fc59245798af2314a13ac27519b90fe61fc8f9a8c130fe47cc460784ea337a104c20918fd153e2a78c8e8c0b2cac020806507ad180e1d58b2c8c033dd42fd8f768bff09fc5bf82828bfb17dc2f38b3a880f3a242038e8a8beb36fc47d8dc08be73b6c4ec8edc8be32cac1ea80f707ad178644b8241034e177e002817c8bbb37ec1388df88bb337346e78dbf1b8236cc5d08daa8bab239c59445cf966229fc56643d987b22caa2e4c3910b1d171659585af87ba2d3c1ec45ad86f6119a2d3c3510b4b109426c846e8b43068449c8b288b3f2b8456d8b3c8b372bac1bd85648afb2cc41f18b3d15b62b3a28bcb2d0756140c28d43f786f619542b2435b86ee165c2b44347965202c433c82a6867f2ca415a82ae85132ca4394835a84ef206440e817884e30cfc1a38b29128e2c9211bc321061108960e58308842f0fdc59641f7905620b40bc41f38bf2145a0f8c1a90dbd0796413882102f107864c1897f02f1050e592825516c6050a08cc49d09322cea08bca0d17e62822005c1e50afa07840f881ed1a3607dc13b8271001607cc10b822519f633a467e8ca9046e045c6558ceb0ed631f208bcc83192e04646558ca919d633a46458c8d022e1e7c5924119994a324c6518cb919960464670427184e232cc1448125198d09de144812504ee332c671800b19f915f60f18d4483cb35646ab857d1a8e07946a4457d83da345c17082ef053b078c6a141ed853a15f413a8ce303da09dc666457d99f209d466e8cd319aa33dc6758b7719d109d60f68cc9198e08dc109c003195d07b600182711969000e13a857d0b36084c001857903d9166e1048c808afb153c64845798af22c9462886f3189d15e6627805b18a1158670380071c11157e72080051c85157672789731ca1156e78784211e2115667b584871ed9155e7db81b91f710a1e7df80091f8109de1388cb9050e153c10b8c9484e309dc2ab820904e1155e2a78c928aab38d41c98e32854f0a9c59445538a3a0d7216ccdbf05b237022a8cb31079e0e54565454f991602cc646454999d233ac3ec87d7034d151e04880848a8b109c1b7846e8a872cc45688ad3132e0f3a29fcb3115ca2294568453d87160ef41b4453980020ec429c453b95422a3a29cc37106d114de3a286e50dbd14c64c4870d0e0914be4a0880310e914b65948679095e149e59484ad015205f2257cb29033612ba292cb3115962fd4568426588720992158c2b11651147e5478be91529146e596832302fa14660278366819b122c06684908a2f0e442c24515948e29240bc451390a22c9a288cb2d0a0e143e02a83f0896b2c943dd84b50a131f1c0d34501848e09240bb44f996560f74114856d0aca03f405e817c89eb2d7c14044f3856e062414144f18c9e0aec13f44ef83420a9a272c249010913462e685290ac913262cb859902f9130e06d80df02ed12de596842107f512d659287bb02c21eda259c32307ad12be15b82ae895b0a9c15680b709530ae40be44a795460dec1ea44a18a4a2a32244c27d16b20a02243c5dd165512160c5839a890716640c5856888ff16640c5856a88fb0e44596447b8712165c2c78b830b11016e02d8b2c88f31f6c3ee8b3c88ef026c0be439593320e5201ac035165511d63a78999141511866ca88c1119a2b32221c5eb088511464f089dd034d113649e8428888f195423343f587ea2cb2222cd731b110af66df82bd1b81110e1c883fc8283050459243e395f60f8a220cb2710ce21b442841b59efe06d47c0443b97320c2221bcedb09423b7221ac91d06720e8209ec143164902d65928b61027902ce05980b5164910c67568ec283673c6c0d98f1c88473e842114429923a1d1c40d83ed122506de0db8faa884706dc7d444218a122cb220ec41d0f79107e1858b95060d10765e887be8837206c54944198e861c1220bc755141d10562358bab08d910464418887167910367a8859b1ea5102e593886310d621421fccf950cae3e5a0dbcfa5036e3e9a1f3c3e716490fbe592886710ca) (ReplayFast.packedGroup 6 0x38602b80e08f732a6c5508b3c8f6f09dc54747af8d4a156c0db86a7053a108c17747ad9552189a3d5c59316750d0e1a18b3a8f530cec59247a7901a20440bc47a18e16186a3cfc30717120c323c5c60717ae0a5a390cb250f8a1c8430e47898e4a186a3c2c719124e1e523bcc91d0ef11dfe59280ef067604e23bec67b0c491dee48c8779901e244a3bacb270c6a2dec102477386f2126c237477183ae0764132419796520adc0cb872e8edf071c0bb476d816602c42d1476b89fe035c26a475d86720c4a3acc655031e119c13d83730a011d0e291852102ed1d065298b308e0309c405985a281bb10f406e8700837b060c0de863c8e7f0f5c5d483da8e7b2ca415c80a905551cee48c87399036244a32bc6570c411cde33f8624846308b411883508e6b2b9430f4733964e089c02081fe8e632d7c236472f96520abc5b382b08e5b195c30f472b90362a7c54b452b8a5214aa38ec18f0bb60dec1fb8bc30ac507061b7864081c300dc07081c10c711c6e0c582028e2f2cac01d87028e2b0dcc32047138446089c1a84711964e176c0c781fb170e07f2384c223044e05f2383c09908cd1c1607784ff09a91c0e595837b0bb60f52380c0af011a19aa37fcb3115c6291430f46fd8a6a1baa37dca4b149a05e237cc97114111bde59584ea86fb0df459546f59dd210da376c5950cc2163a375c6790342161217ccf2b1e0e0be2371cee11de50bde17b8ed08dbf3adc76846dd9d6e3b2a36dce8f1d4909b61368e788db3398c73c45619cc639fa2aec5610ab91ab66e28dd88d4337146ef469f8d1636ba34ecd991b5d1a5e6cc8db485c70b8c6c441e383c635922eecd4d1ac9157e0f18d5e8aab35346af42f785ee1a8475c42f785521a7c75342a98552177474842a984da157c73d426d8aaa09b415482f71c5515562aa8e6484db1a44136869d1be11a4634786971bb51a3e34686911b8d1a36345868f1b611a2e345868d1b351a2e171868b1b150b8e14f82e31ae90a7e0f1829f1ac1078e14781e31a9d00ce007800d035201541af80328bc3108451a40858356036c047825b0109156644782390bc110664ca870b035622bc39284188aaf253439743f9961a1f82001c0030d5908d60018cd9046a1564678428f80060a3c2ab8cda836b06d41fc46a9836a1aa2352c6a50d511b5e7a68f5c8dab3d3c7ad46d39e9a3d6a368cf311e811b3e7988f3e8d9b3bfc18b46cb9db23bba364ced71ddd1b1e76c8eec8d8b3b5c77646c39d5a3b12360ce851d351afe7438e9c8d7b0bb473742519bca094235dcde704a11ae66de8dd08d6f36ec6e846b59b7a374a359cd911b491ac66c98da68017002c6c046af801635fa356ccd9051d000e356800319611ab66568cc4850f3ebc14342ef9f5a0a1a170cfaf1f650a767d68fb281b303646b4426b81b2359a005c0d9001635aa0f6c26b1aa10366356829d05de0b8406c81ed1a311ab61358d548d5709ac6a942879f620a1a0dbcfa3036d0fe67c983f88d533e441fc46099f1e1822353cf8d0c1106d67b481b48d4b3d9c0da45799eca15e22adcf630af1153e7b0854e862f3c3418b42ff9e160bfa0d9cf090366156c78a41b383663c82350cea30d3f3a342eece770abf155473042ed9c620bb2174ce2f05d10b6e71682da8abb38a4154455585ee15742af8e270aaa38da2afc55f1c8915762ae8e5284a337dc12842919bea0a42139cdf304e515866f7826c85ef1a7417b85611bda17746fe45618ac2382a34ecdd70d2f370c348cdad0d1f365c346cd870d1735c4171cd5d053f078c6a5428f99de08d20f1c55903c60b8c14f8d1119da0a3a0f1c1e31a79156666b8557995a3302104cc4104110c7e61f8208850f0c7c14385571f790a1e1438fc4863f0c7c2ac85571f7515661438fc2836b06d47be85591ee506d60da8f868af315e47bd85591ee115e60da8f848a9f153c7bc85591edd153e0da8f82862f0c5c2ad8f18862f06cc79242ff85fe156c78b42ff83663c8a17cc2f90ab63c4a17cc1b31e3d0bb617682f90aaa38fa17cc55f1c990bb62ae8e5a85d30ba417685551c790bb62af8e4a85d3157472c42db85b60ba42aa8e3a85d3157c72442db8aba395a154c2a905b6155471c42db8abe391a154c55d1ca9094612882a90bba3812154c5611c250a4618b82910bba380a148c5611c2109ce17f82730bba3802139c5611c1d09b617c826d0bba37fa136c5611c1909ae13582ed01b2345416d426b83c6350211ac23505d20aa41488d12846b078c69f420984e6153c104826d046a09ac2bc44ad895a2ca2272c1ab01561392344c319031e0a02343c1ab011a0212342ca930bf62cb229ec0010a7905ee0d68523030a05ea341c1ab01a202ac0424681964e2a7c3fd88548b372b942cd4531835614c233ec1ab0e8614c227ac2b7031213d4279467196022ca458184ee8a6f06a429b466f955611f42c7466d835602bc042466b83561392242c59909090da600083710a420da2334c1ad03a2067c0bd400980122c62333c1ab08310e8648e83a0873306ac1cc425d84ba2c9a332c3ad1659197e18d83528cbb2cc45728a4b1599196e67587cd19d1151e2488bb10925118607381ab015a10ac1278546840312545b1848e8377282c5ee8a10836306c42cc81990446062c0dd41ff964e07fc5bc8200816b02d40a041af88c2))) (q (ReplayFast.packedGroup 6 0x4fa4f0c74f0e16228c4f049f1838a07240bb49ef81f605f24f6c4c913d709ec03c828093d32ca46d485f513cf36cc6e44227844e081a4f2ca1117b628222c6c24312de190a004c949001112a615b84a881cb1614072858c9317262c4c7817893c725bc4c58a0a93c3263c393861a93ab076400683b9007227524efc03907a9277632a83790aa517666e785d91b5236ca4edcb2d075a098a12fc25f0c4927665968217175a0fd220ec41d1649275e1c584270e2927560bb84c30c71204640886e503e1274e40487e1034d27464c089c19436282a4dfc8110a6d13be594867909dd26f60c18206920f36fc4838dc093772cac1ec8ba707ad16b637b8a1b165616b24dcc0ad0c75034606880d302ed18162f8860502f926de37b8a0e936b257c79d4769974e11aa3b3c7690ece05e24d9c13916d204ea4d8cb0115a926be2488bad091d26b61bc817c91c3108451788e1164926ae48e8183164d26a648d87190f29268e02181fc89672cac1d684b28b5f061c13d40f981f203ec2d749a196560dec27c499f96520abc5b082aa93370ca413d441388262cea37cca090df2266a4cec971133725bc1f6499384e224e459480b1054d26465808959165109560c585990add01c612a807102711e263ad8788930f2c940a380a7027d09066b68d6f047209040be47c58a0e1cc6058848a8a8b109c1b787310a8914263e285088b3b2cac1bd85cb07a90a5e592829717aa16724c2c27b017609fa4bfcb2b06ea0f720bfc17f12fb065431e4977884e0e3c0e0496d81fe05f24b4cb270ff22a7c316477b927a1dea47dc5cb07ed225e7a186d30d4a06dc7a48f570ab61a9c211889691530ddc2b1489b964e063c3d7c03b039207f2355c6ab08c91b3604c88fb0caa1aae5db846689731bdc21084b914210c7e18f87ae8d1f226c36642f99152226c17c454f863e153a0d9c89b0365180630086aa8abb1eac2ae42db8f560b6a104c60104121a3c6ef42e98f560ba235ec7ab0d7909ae300826a83db18040f641e3841218040f140d98c020362136c2090c021eac136469f8c02082434f468d8c02082434642a9841218043d582a91d49157e10486010abd1a4630082090d21259e10486010d1e3762171c60104120b8a14fc60104120a7a147c60104120a3a001c6010412000a345c60104121a2c6da46b380161aca358c00b0d610bde30087ab04120bda352c31f0d4906d618f81b48d530c7c3544579863e15e22adc31f0ab51b4645486d08d9f22a436742ff91360bfa18bc89b1e020c5a4b2c8a91e59257e4548f2e92bb1d343a8817892b71d343a8824292b3068431e49578676197a4aac75b133228224a9c17704ca0e3c2454951923624424a7c1fd00be080a4a6c1d103a605da4a5c17d09920ddc2b34947861e2dcc18847458e8a209c0f8494583ae07640bb4933964e176c0fe8043008e0e8a495c2bd1b99242654c8a9d167912d6592812d0dde12d2483c909120e069a494c421145e2cb41c8848a924701540bb4911927a2094489490b930e26240bc4905964e010c194871092072cac01c873e920309c44a082ac91ff36fc16b8dc091fb2cac202803f07b50ede1d883b702ed23ee04c865508c923e659888b51602189247bc8b516511f3667587cd19d108d67598437046923d63518a0e91e3075419c830e91df2c9c37289270c5923b619d80d5061923ae1048601053e184422248e994361d4c50548e7948a188a472c32103960c42471c40108062cea470cb2d05720adc28d88df86460e1c1fd48dd81260ae414148db831e236a3f1c6550fc5236e02185db040d236673a8b2d1d2e3a642038e7d11af397473348d19d263a542038e5d0db123360db86a70846225a465c4fd084a122a44ac42107e11abe0c182828017180435788cb1ab6232444a800a919709ac00548c98456351a454cf270e823ca2300cd0d0322343a18fc6011659082645482090dd20c7a454cb2716560c7c023820891373c142758f02912f3ed4143489583da0362448c75b0e46186a447c813164d223606a81c91099222e0e588898bd6171a43dc6111a9121de1c8871b8bd61612026c04d006a18e2111c2230e3521b637b84db037521ae592875b0e46181a432c7fb0ee605f242fc0b30e52123a42bc17903ca21563af86f103e1214e1c4849b040121461c884fd0929213e3ad875f02f1213602a80370c7105560aa814d0b4521165988b010c4120fe580867b092920f63e487cb16791c7e59287c50e3e181a025c035009618e241bc7230ccd20d60ea88338682107a418c5db090e2c9c13b8a90905b0dcc411c38d0c8113ae2758b2a903f00ec31c48158cc62cea3f1c0990fc5202e7a28f54872f06642cc8396901336fc47e8dc0900b175c402480786f60f4a402c651037108d675d81259d9e3b92001c003024a08d2400ce930fff399c73e47fd9ada226c6b747fb812a127c20a422b9ada08ac6b744b19db612c476e47f58f72144a3f6c589175e16323f5c2430c3d1fa66b688971add1f9e33d86208fcb36546ce47e3831e09ea2abc55714751f866df89011b811f5619a83450b291f4e1e083bb02ed1f4612c825b02ed1f3e126824f02ed1f1e19081bf06151f066b6888f1add1ebe7a1840d0da63d247ab87ae8f57388c1be8e248b2b16543d547bf8c6205e23decb25068204e23ddced31dd1) (q (ReplayFast.packedGroup 6 0x251a0c5c18b0b32158a454cb270632063c344894f040627ac05f84c9115205f25d0c1850ac92e7e233807b08dd05ee0d0817a84e71eac139455d8f561572148c7ab05211aee3d586ba84a31eac128426d8f5609b2154c7ab05512e7632a818f0ac62f0c2b24b9b960222943124b99898a132c2454b9797da188a5cacad710792e4e0be835106ea11b212cc4ef04b22ca25c8c177030a0e6e3a184c907350e061c08640971714ac2e585c69713026c04382028b2302c44f9429583461642145c295051617fa5c3c49500ea122a5c1c67b0c512e0626c842509a91d7618c875c91b33a0c46c4355966226041aa47bd964a01643de4b7d831e0c643e7809104f52926598898d0c491fce52487f294ab06342cc856a8fcb37342ec85f50fc9050e59280590285227632a827a8b571964572827a8b5316a42d5817c910f121c52a87410ac9220e6b6889d1add21f615e8dc88bdf21fc43e805b0bde0fc21a6c883110e0d325bbc005034d2dd6455877a96e3024c08a4b6f96520cec15680b7054d2db638d85eb16d702e42c74b69856e0a025b2c0bd0ad92d8e19d82a696c3069438d47bf823a048440687f110061efa5afc07d05592d760528a2096b70aec15a8b3a96b30644490888304752d56052813e8ebf25c43af4257915e095a5a8cb29056e066c4cf4b4f8bd61a125a6cb2d07f62d5410b4b4b915a22bc0bc4b49965a17e45a3c05907e11ea63d4879e8ebf1d7c5834b458bf616c45494b43885a18925a0cb31148a08ca3d5cdeb065a37a206cc7ab01b22cfc6b140d981b235ea59fcd6d1ade2e446ad4b399d423a7c21647bf8df61efa59bc31901de072c30c4b358cb218a2599cb9304f10e0e1c18640909b073c4264b2f965a016428183f096471c3430d4b2182fa12a404b8b1f944a28d451e80ce952b2a545f38a8c963b2c9427f8030963707cc2fc839116332f0c2c349c1965613641bd8228845735242ee8b271aee35e41158d5b0aa910ee21d830a83c307844e04b1786321f3c1844239964e062411c8202962b1d8c1ca8a089627079443a475d848a1d7239cc93b0e8e1ce2588c74712252c3e216842117722792440c05711291fde59388810fee18ba379c28113d602fc191405b8de6016c5924a6394c607c2586cb25126a1f243034b03823e2c0a26ec4dd1675242e18d80e306111536485854c961706342b145338a6614d43b24b0985022d7c141423393021eda117c22f04660d42583c98d145e2822581c2770a6d2bde6df82d31b8129e62368b5f08dd276e21089da94c7011c59549ed92de25c41e7430f86122dbc18747b795c61b3a35cca9f0f6d1ad635c86b51b7e37046db8dab174236a24afc971151d058e3cb81630f29005e008801704ca0e2c27e848a8da31084245838b16591b3e598861f17de188a334c1870cd1017e2b4820303fa017c2644317862e1b4216dc3170d9d09ce13982da84d709ac6bd47ab81b235f2368c95f0da10bb64af8f3c836706cc7708ef885d30ba43d582ed1ce125961748e6c925f0ba473541b38366259217fcefd05fd1d960798a6284771ba411d474b81e21d2c59245fb8bf62cb23b1c0f10eca2c92196c32d125e2c9a371c0f10ec62c9228ac51514f1153609186e28a97152c2a689ec95eb0c6c3e7830c95e7185c0bb852b13ad25463a389509063172c4184af189fa10842838ad516491e264ba870f0f1120b61dd842f105926c64bc89b08e0f1954383400995520022111c223164d239e4738b30896b04a425a48db8652236a426c0d310992bbe59683910bf61612576c521105919ae21588b50cd602bc594466b916a2ca4048866a8e2b14841c7871481f303e459543b3876614cc4bb49bf8de226fa4c7c98f0f1114f6294842706e614f2336c25b01e610f4336480589ce2012575c52108720e3c29c48a7914e1fbc40b86308e7f1cfc59545dd8c0217721ccc70d07312ba621284fd0722124a1ccc72707312b5650d8749141d2b462128850959f007c00c8350959b06b40bb4a5994b22ca2565c33b16512b2645788ad158f25c44b7817882772c940a08b6f02752b164b88242958711d41214abd8bae174c59d4abb95ce188255bcb010c41042e0858b3a956714cc29a8176956322ac30f4aaf96020d2a556c755155724e445a877895473bec17f4357966229441ab4a8980ae18e2542c31d062a2cea53cc17903ca200c45087f294eb2cc44b88a6f84861892535ca6b166129b65228ae30c4529ae4bc8ae714d322944224a678e8620b40bb4a6381ea05da52ec6e907a9296e59386e512d11fce3f986308e8b1bc43a24a5986760d2a52bc5670ada0644243862c93632b9c45289b08dc31b840f84a538a061352526c0f30c750c9e50d83269497039c0758176948f145428f468f8d1e1b3a521c4a9133d290614f82e3088a08ac6ad4a3f9436283a09fcb25027e2d5409e4a3d80de01cc13f4a3b9dca28e64b28ef7036528d603d808104fd289603b807d04fd2886010801916520cec2564a1d8f322f3c3cd4a199276244a50ac6f7143611941bd8b2a82a733ac67481530f9a2c924b1caef0c551b8e28a89630c850be637182f893fb120476349fb9436284a102cb27040a2d4c10146498c8e2f8c32449f78b32066c3f649f5931605e44b78a088eaf1d5c655800319aa334c3e680d5197e0a3a4f9cb250676) (ReplayFast.packedGroup 6 0x94c45a83190611200673a8b2d1656397c20388008fe7208440187f29833286c3ca4c178e4e2c8a5f8c55f17e12fce2bc854a91e3091447844ab9db612ac76e4bf1888a21ec07848d19cea2cb47348e7d11a12f5e386883697a719fc311438f865a24741c742d79b7e0b5c6e044b58a1212d43778bd70c0d1e6656386e1945e284a0fbc1f70dc205e23bdc1830c791a9e0c78a4080931dec3cc4035806a0122085c6a7084504061ea83d90202042a59cc975145e2b52520c65915c615924b3cbf117a503c65f880f11481225e5f9889691d72fc407888ea863f2fcc18f46db96721b6a104c0f117e20822361cb390d8510c659c843083c703c40f1426d81e22fc4136469f81e22fc434f468d81e22fc4346455f81e2157a348c0f117e21a423d5c0f117e2259a171c0f117e20b8a14fc0f1053d000e0788002888b2fc4222468b97e203c434546b397e21aca005cbf1001636446d342f796722fc407887ab05ed06de5f981b688472fcc2114abd96723aa2558cbf11b1d26ae5f88d8c8c732ce4755456981460224526405f8ad218e402f49a38cb2187a07ec3dd045203f425446398aee1cf2024c0490c7125de50d87551415233601d80328ef713ac1ea4185830a18f2076c03b01da00ca0c9c1930c791c063aa891285532fc459c80f11cea0aa22a5cbf30d522332239c2bd1b510e3e5938189040a02fc14042ab9652066c59482b7095e1c0415542678b42264a07cc2e505f603e41c78267166225cc4b88a45165625dc26181ad072a2ac404c8c088853372c6ca869c84cf2cc413380f9148a2cb4214838f01be036c182830108e6243c45a8b290a9617ac1c886eb0c2d152e4448487152e152c579447388e62caa2a5c1a115dd11ce2148301060a0e3c59683ad1112174459380d5164a1b8c48e891084cf03e45228b2d0852035459282fb05ca19ec33c88f70efa11cc59a8b291332265c04c827b127607dc13389ab01be036c579442981f20e3c18082e501b62cb421484c316560d7c4bb44a3953e206c5474429894610a440d8183164d10a62148a8f153e060c59344a38462147c5228b3088e719ec33c853f165110a65228b30846308c4595438f81be036c3a14231890e2a7c4d18b26821b2cc44c086fe81f3041c07c40ff859e2cea07cc09901f22cc406d80df0e86035459282fb05ca0c043718b2b06e2130c236818712b22ca445a891d122103e62a584c305f6037c06d823101aa2c9417882e50dc62cb43a18b31071e2cac1af836908e610a447e8b2b0bfe020407f80f9021a206c49d88b5123a244a086cb270bb6063c2b440f9821a2cac594852d056a128c07d80f9157a17dc1fd46a18d4209ca214c8ab0852305c5ba8b268a97036c06f874301aa2c9417d82e506021b8c598818712b22ca445a891116562474236423184622cb4595854b176604141e9454b846204141ea446d964e010c606442996560f54021877b164d08c659882310cb2035459280e305f60b94371854b0852305c593846d023a046c60c446d800211b41f6861f048624f460d454b898630245ba8b270bb62caa214c427082908c606d80df0e86035459280e305f60b943718b31182e2c9c1188c17164e061c5ba827a8463130c0008b2b165a0d7c61088fd165a119449e8b750a9609ec0c88c1d0462307c60c811b085130862908822983f22ec5288b42983b24f460d8c19117629444154c1b823610a260ccac713a1305e2ed8b2a982b121c5474ab196622b945584c1397660f4a608c421145e1232607cb2b02fa0c8c1b583da981b2c9c0c28c0b8bb607f2604c187113911b6216898108d903fe07f80c302f9301e49d889f0e75301603f806313dd09d628282748e5f2ca40d1872e980702fc1414c018cde2a425ffcb2b0bb60f4a55dcb3113022aea5fac18f113923de33c88f716612fce7ce867b1f3d1ac65f88d8f0d6117666dc85d88ce32c94281833b0efe01540bb87d10ce108c60d2867b0fd908be118822f02310b5e16b82d302f92fc66c182531b0924ae5948dab1b6e24aa5bfc56d16fe15a25f6c4a90bfd2fae04985fe97d3010420289ba896701042594be7936a3d225f0c04707a9277e27489de8edf13a45f041cf839e1dba5f2c6ad0ab91ba62108a0e808f1ba40238b26810b02bc21580848bcb0eb44718b3b0bca0fea5f1c37b07b92f8601f83de97bf1b7417c4bdd895205f404b828296cf124c5b3849497b70dec2b14bd987160fc25eac3ad16552f4e0788611164e09040a98a4093cf365415e8d9d13cd2f4619d80ef0f3d2f3e0c788dd865223725dec4e917791eb651887ac8c8705e44c58642856303c45928cd30f9a0a7a147c4a90561076e14780f1995232ac0ed80f1164921f66cf8db310f92d8e0588b62979b24bc7404bcb82ee02bc2454bc986460b344714bc7831a09f2147c28f00061f3466a4bc58eca13f45c04bc1865a2434187482b905618c202ec05d00c60f625dfc053005e0f625dec37b0d992eee1bb835b16fe15b23cdc79b0f322874023832d03f9137626b84dc958723a45614bb982fa0de41ae47318cf21cc24d6c9ad06a22ee40be47c5872219e43e24547893e029c2a34bb989920e9a5dac0b1174d2ebe1398dc91bb92eae2138176974f122c5db848c86a70c641a94b97972e18925d2c2351471214e1a888530922029c0be4ba3848a)))) (q (q (ReplayFast.packedGroup 6 0x18261918b528a9f080424a885f08420f9a211cceb02b233a20dac1b50a9e06dc30482e108460a1a4b3c97112de1452483c12118c923362b68b7b0acd1e9607588cc8ecf17d46d5463f92ce15722f0c76716490b260208bfe82c3058431f417382d605cc3d285e0858b36fc6e0890705920b142ef4b639b7e370416482c506452af61768f4893df011c3ca496798b21ab211cccbf1a9208e4222800512cd279e72f8b2b165a39d42038c2a802f19e459689f7164a02c427f8679165a0e4400b845f0c2601541e08c51016922ce73e8c6886a70cec1a943138f9e0c4a44bc48715211f0621482bd1b911b6e27f8b788b532c9c0218c0a8aef109408c84948aeb0f044464573890e2dfa280ca4f079e2f5c121423d9bc20a42080c89b0e85017e02f86db164e2e7202fc05f020217ec412857081db3d442d48f5280bf225c36d8b2700be2c9427f80ed1662040437f88bd11762b1a076c0ed164e063c2b9897318de120c5bf8b2d0aee15d45958aeb164e30fc4b6843d0f8103b65948b2d16562bac4b987c5087a27c43e2843d15d613fc07687430a0208f23e0c89b13e231c202fcb2d0db622cc5938101112e1f045948b2b15d615cc1c884fd13ce13f41c88b2916562bac593818f0ae6017c129817b08be0c64623405f964e0c644a8805e8f832cac575818f0ae62cc445a8c6f0f82120c5bf81a90aea15dc59687cf09fa31cc0e2877a9167040459888b30dfd279e0e481c508bd22ce45d88bd158d225e36d810116622c9c4bb896f12e20fb437f8b9c80bf2ca41228b27031e15cc02f88a90e82268a3e0c6ff166222cc63782430d4e187a39ecb2b00862b2a36dcb2b0bb62c9a155cb5105550f8603289ee82032cac593810100862cb42ed83e109d11ac66bb89aa87c30f841ea457195222fec5464239997e3524593844501e21f042a4410196562c9c596839115e231d45948679048a31dc36c8c7716562cb42038e5f1baa35240f680d90d622ac465f81db045626ac6d186b504a21af473a86c118ea24ac6f08291125e3a0474b86390d862ca412286791b563e247a185f91ab615545938f5f1de208e40808f33081a063c2b88c3916fe0d6c55e857710021cf462642399de231dc63a8b29048a19e47c48b311e8632fc0ed8d49165a17e46ad8555045626ac59383191ebe1b6c11c8f33031e15c402f46db943627440dd876316c62c9236cc89b15d6117c320c1c502f5117e1328bca847b19e46368c6a820320a47788b29057a36ac7c48b31165a2cac20385f71cea375472f8ec70bf63d7c37f8a45151a25cc4b8896f169636544f38641081a37741398801157a3b0476986cb0dea2a8c18b889705da28e461786db0db21574356869d088a35b46b781dd047a0f5408084e684732c9c5968973187e25bc4b88ef11656101c72f8dd51a9207b406c86b11562368c35a82510d7a39d4360892b1bc20a444978e811d2e18e43618b29048a0af46d58f8916620c647638f5f0dfe2d2c6ca89e7081a063c6ee827310022af47608ed30d961bd45518317112e0bb451c8c2f0db61b642ae86ad0d3a11146b7823917ea2f7422f8c4b87fe25fa5b1c33b062115c65958b2d080e397c6ea8d4903da03643588ab1197e076c11589ab1b461ad412886bd1cea1b044958de1052224bc7408e970c721b0c59486791b562c9c2bf857116c6312a63bcb2b0bb62c9a63acb2b164e1edc2ed8b9c98e72cac1d58265187e25b2638caeb04ca1f3c3bd4c6f8e8215c436786590ac515ce2bd857316fd1ede5988a450f6d312e7a88b2519a630e43e680f1189531b60c1895898d70e441328823179515662ac8d6e856702a4159470f8e1e228a634ce9315790f861f083d298cf1554222460f8132183a632c74f03c1318e75d8ece9147228c448495781aa255a1d3c3ff074d2de6056848a916722cc5eb427f84fa2de413f4c61888a367a62fc887152131765928cd30f9a1a2a62dc2450d113166222869c98af1a745f24c559d26314e55e8eba91a3234455e4205964e0c640df820498a30d94602848c989f2cb41c283ff06c9312e55e887d1895274e16b800513a5313613982411bba111443e4c4b988a2002214cd9f0851226e59383191135312600285488f5f1ebc5934c47807607f2214cda913d236cc2144c399d8e3b0461c4c459bba09ca621c17d06460e9a620c4451b3e36ca044c0890c7525b624a8b8712d930fe5958041080a0f6261ec0b116dd30ee65f8b2519a61f3434f4c399da61b2c37a868f15461b4c4da8f491eae156c2a54c37890e2a4a61acb3116960d525a9cb5316551906122864d05761a2226ec38b0c810f6e59583ab09ba238c1ed4c33970e0c8a618c80115792d4e1ee8b5307b51a46348855c906703bc419472b948a1caa617cebd1d9e10dc77249b3807200ca3b3c0b113650aa63b38a0a84db09b415486db185b101c72e4c2b8db21b6a565cb2b09be0f5241bc9b316491fd62088644860f094c4528acb060d170612185248b7f0f3c41b45bd814a05f22ddcb2708221fd22d8c5bb0b6216fc2e085bd11122cb231ec1870c7930a656389d082a3054425280ce984f2d8c5944c2587da244239cc8b50e71308e45b8631900618c23fbcb2710262a7c3fb4c21967a24c43804c1f89b2268260bc8b3182d307649c89128dcf2c9c44286e70a252fc66ad8bf09837) (q (ReplayFast.packedGroup 6 0x2ca255bcb31131a23e655b8bfd11f12f8e59585cb17c50da61c6836884ff025c13f4cd19daa1b2c34786d30d4a06dc085855b1eae3d244da8aa3199f10dc7744ccd8cb218a2665c245063213d2664cae51661319e358861104552dae6ad8b271a8e1844633489196d61612164cb2b080a0b22222cf4305da3d24222480998ea20245f2465191722242273c6f707b911be273865106f611ba065cb2b165a032c1ff85c4998f2cb42f5838d07e1326664c817c998b0e445b64cc382fa0ddc1ae4477885231121bfcb4d07ea013c02a817d06fe05da032c06508ed33065968b51197b05f41918387169912ce4c08ad489232cac2e88019003612ca03cc07909210b6630b82d882832c940a3814093df2cac23383d5013a27ba65dcb9f09f12d1e5968507168d13460c784d08423084410783f095132ecc1f947e5929a2a223b4c76908d112460408769197504ee6ce892b1b721f9203ac01f0032029c1a8849080df01bc09d807f00ee11a2037c06f00ea11a265dc08100f211a2628c74918a1098e02d826299730dec2384cb78cf2125a65ac2650e6102b6596839109fa2d2405687d28d1713f41c88b86859b0b3413c442983b618046b186b11b3e1a2c214820899672cc44c0861e99632a7c5474caf964a140c07787bc84e71a3413947ab9b561eaa167c08d059d32b659883950c3d32ae048863a848309043088b2699532cac26c859c994f22d43124ca588d210b42348465142a12ec50548ed870a2cb23e0c6950d362cea2a5c33b0fa21e7a239c31b048a23b2222cf431e723d147ac854a8413076c3008d630d62155422287c11b2a1a3410484730d41328e2e8888a994317344454c9f8032006c00e8516993b202c2bc4c9b839e17442e34c9989920e1c2c74c97831a16642b3499b8a0e098a204c93d0ef10b3e0c7899a81ff03fc20482ce8dc325d43704b6596ca159249dc93b116a2c4264ac0ad054d2cde1f6861e954b10e463749638cc60aba209c3ff1929103e552896286871c3450e42d587fe101416a42d9909a05da167cdbf1b820b6416b82cf081e104a199c33306850b5616a8b36992b0e141fd48ef8e522ca233bc8ef02f109d633b8274963f12a458f817c852b19e41c88294962324745884ab7966222d455b4c9383aa1a8c2e34c9180a20fd2536ca6d16610a0e0468282991f02f413c4c8d857e238a1fec17d064601441fe454b8a9615e4405cf43081a202a16ac2d505a205f22f0cb2500b20d242f04c8b958e284a58fc093163d32260d182a6990b177430886b096ab2c940a38b5481ef0adc64240cb819603dc5a645e1964a141c2f04c8780a210144ec4c85831a1222641c4fd09a932066e4829089af2f9426b80fe98ff1d045464c7d859618da63dc9eb02f931ce0ed8c728c8f1ca43234c799d2e18e261dccbf164a334c61d87cd18ef2f942fa8b4498eb2d1434f85f517c931ce2ee86b098bf317c5464c7193022cc2637c3bb09b931b63f08b0591fe1562459cb2d1cea101c4594943927220946364627945a2c144a18626800b2c9466a8004850f17340c786550add06de0db828698db246c3804141814e05023b3cae7166109ce3508767041104a6094827298d73b9417f4c6586722e8a60ecc2f05fd202640485489807035c529477b92ca3a020e3c1c70ef507ee60181fa800b36a45948d951ab6352465f81db0aaa001211ccceb08f233a2002c2390d3a001260bc0bd0c650bbe5718b30853b0a7417749e993d231124eac3ab14a500165f2880911fe27546758ce90a92056400282d697d3000c2aa4bc99d2e26aa5e2c0ab0c750cfe198833e978300d40bb47c19b2a367434b87c096fb3b5477441b59eaa06d25a2cd950d1a2f9423987aa966f2f2416588e293bf0084256c0a509591d363a68c1681ff36fc6e082d901fd27566a48b2717ca1eac3f085598ab235b2483c1c513bd16fe091811b0b7d1efe00a800d16f9153608f81270a991ce648e87388b1b047c091858c8d87046c48346bb824e22dc3df46698a460934334400f8022003c4ea42e98d760ba2128c25105d11af635d86bc85c3094435e41b7836e0b8214ec1b7053918e631c86c2956318e476049ab8c723afa135c26b1561036606c8ab08523378c148460f9af226aa2f2c5e51659136e26d860e96070eac5e24a57919a295a42bcac710ad288e60e8b3093bf091c636430791560c1a4eecbe9165526ce4ef8b2a92bb1a8c59b47618ec22dd24a4c11b1605228624f8679084a13f40548391092d08ce1198b308da328bc368487d804200744ee470f93061c3a3f9c8a10fe5034e06989b28f5b25243d6482d84a62f023d2c487168908ee0c8823a8e2b148441644b5884e1c52214c4b508511ab643e84288d0707243d2455d8d5a1572272c0ab02ed07de046868282af25740ab81f6813f02442724089813e02224b1ca2312c51d760df875c8f571eac2ae4c539272227c4894b7b9b921a8225acb7b10f909ce592812d09690826104827298a328bc5074ba386322e8a626c74f0ea605e2623cb2d064605f41bf8364987309145e84c33888a1a5a356c69f057a1ab260ecadf0c451e6650d87490f31302e392841c824b049417f4bfb89921622115c22b13552f7626487ec88db2c9c19081c508d92f2e4128c1c96f71d9c6e44b799662140436748019002314a42fc3911865) (ReplayFast.packedGroup 6 0x2cca26ec37109b9338e0108023165a0eb419183870bd62d32664c191031e0e7a654c7cf1215329e0d487ce9937204c1154c3581be00e43f24a199cea397c5e64113916a2862088c113022217f213bc99713320e5413b895e864b25bc4b88c3483730c940dc4c85948a3212649c19902f91bee37d8b30990f17441d688888df71bec642cae50c510de6242837898df090c5984c37876a326a5fcc3b51925142e285860a86270c641894bf182ee14ac0c24be1965a141c1c88b4891bf237c0be49b789b226da477cb2504e20ce447785a288d710942354bdb86361f3c1884b8f947210dc77241558e5205525b5c25311560ca25b3c24501ed2c762398b8d12ad14fe5988a450a7d2b4e1c88507092d0de60be84c906f1117e33c845e84430d2402c822095832cac1da8ca88f3b1e7455cc04716552ad659583b90e2d0ca619487e2950319646564a7d809605da375c3910dd529ce59480210032091429648eb83b62fc2078c8eb01e22c9a246c391091926be00f8019085a0d444d7499f94aa2ea464b499b916a2f2a4bdc5fb0bd62a524b6c2bd0fc22ca220ecb250e9228bc20e479996560eb45f0456d999615b2135c26b1ada03640f68d491a8e2e3c6b7437f86fe2cb2139c273041110a64ba879884bf047412f42e385c610a23f2c0110fc9250e594819b133e030c3f6438f92360e3a23bc2e308ed24b64558950919b247446642958bf20a52209c4131659241e4cd8b2c91b31d1c204485f990e2cb2426c89f128518a6598862917f2187a324c6491651208e5698b3086d30ea41b4465193321942070c3c101c1103e496840e83ef09240fb4769878621323a6c97b0e9916364cb858c8ecf321411546cb9656136438b46ad812e1da2353c01d0032090233fc023003e0902246c6790919199e1ba849b14f116ae4cc87a08b3719642cd8bc317b5134e1a88b66898f2cac1d58b2c895b2c9c489832d13e2253a18fc3fb00a60fc217fcb2501622c720c1cb2b05fe03bc59280fb164e0c6407a8b2d166229142668a0312e6208c67387650f9e241c0c18b290b7e1b3c04e85aa85ff03ec5938b2b05bf063c16f42ef9656010467a42eb96a2327c59484ad0a2d0b7e2ed83f684bf0f3c31842298b9608a20afcca7166103ee07d8a0319c633dc0778b25165a2cac26682df0eca06b45988651158d03ee5988a0319c625c44b78cf701de334c592897301f62a1c7af8b2b099a2cb41b482431652134c26384c101c603d43e88765197e057c560867f131e1a9a0afc7cd165206845228f33048636ac001860101b2002c5968b2b080e39d472f82bd120e19a431e86b71a8e2dac6ad830105d6321435686111baa368c4958291188a0b842ae892f1cce1b044f388d111b23af431c8ab11daa1b2c0af8ab90cce02cc277415f9b562ca415e8f890c422d2c6ca82f71dd60b6c18f82ff136903ee50180fb0c4625cc2668b2b165a33dc12f8b290cfe27e467180ef164a057c26384c10ec6038c07a8a1d0f961f243b287d10d4e2bf457c87b9034218f440982ee85ff0bfc77284368d4f2cb459589f710be06841c8873f06ce1fb4017896c85df075c549425f86e231ba07dcb291406338c67b80ef164a2cb459584cd098e03ec33f8ab519de1d940d68ac70cce263c0598391091503ee32c8b29140627e46718cf701de2c940af8b2d1656280426684d3098225cc3b180e301e6097c50e87cb0d4e038c32c8a9f19920bbc07d881315251a9e5398a7b1516172c353865916560dec3b38cba8d4f03ec3538371128a2222353cad915be19642b286a703220854004841094e71d8c0718a1d0f921f2c32c8b2b099a130453e8ad9102600245394a7d99c20dec04b8813186e13e2539c7b9152503ee5958ce1012e0dec2e58be301f627044f7832309520cb41f7c18d0501057e1f7815f16610fbe0778b2485bf0e2c29c415f99ee2cb45958ce3099a280c0af8651158e06b43b2838b0a71057e5398a8114fa33dc5968b2b19c6280426689f9140625cc5948cf901de33ec16f88230eca339c483815f14ca0fbc10a42df99f225cc50189f919c625c44b78cf714fa29cc1298b4b19f619645948b2d1656133426384c106d21d940c3895905be27ac14082b712960c8c39f802f06cd33ee0718763143a1f243e58b2916561334263862319ca19fc2fd8b2d13ee33cc553839c99f32ca46718cf714fa2cb459584cd1406131c312867f19de1d940d68ac70cce263c0598391091533de07a80f30e8533d6202873e99e733cc5964b9595ba2e52679c85f07220fea678c5fb15252fc65f88b6a99df0e2c29c4ced86462d5a59bcb3716612d5e596836516ae0fea673c765035a2b1a411c36f1045338e04e84cd0982338c6708b2a99c71c346718b2d099a2b1c59581ad0eca0dc46374ce5925a18aa671c0f301ea1d0a670c37b088d1116369844489a319541b984d094cf090c0d48a6697e73d547c48bf29667163c5c2858a919b0cb4478437986f223324bfc2b703611c1e0c7865516662fd2143c51d02fa13241bc82868adb0c644ee8b2081f70dd44bf80fb14f1119e1bd870688b30dbc233445588aa11642b64969964e249c4b44ca18a3a1a8c1df8ca099bf17444dd4cdd86e6159a235c097093e11aa47cc8f91661336e54f8b2700862caa66ccb2d0bf201645448b4899af2914251428f851e))) (q (q (ReplayFast.packedGroup 6 0x1c2c328441b930228fa1d3ca9f08350dd61a88375074d13c650b8a0e89cf13bc4a944e391ee2e0a0e0c38b038113764c18bd68603336c2438301165502fe05d80bf040513367c48f4319a1124659584f50ba21244625817c89832d7459444b7965a0e345a444a1923a11f640d87008817286c3a68ac705150c06609830088130ec459541bd86de2d4a0cec19d03790fe63a085b318290dfe59683230bf2324446f42058046007c59381890e1208121a3cb2b0312182203cca35012e01e40674301890e336c1ea42fb953a247c50f8add0c550bc65538a9915250b9659287cb14561872145ca0d17ee282a111c7f910b107c6517828b13e9040634f82bd0d4103e65638c47159901b63c58b2480d30dd45a94047990a2cc2016c3ff080a2c82014c0470202243c28e85210a462cc43b288bb117a2b1c25085fb005204040238b31115603e4290852314962c94371876511762434036806903e100a63a1802d035200a458a847d112907c659581ab18522b1c67086550f7e13ac59381bb141a0e544a486e50f461e5a0c9c18f129d06060c68b6882e72cb41d58cec82d719ec59a4101808e040459280eb01ce1d0a080cb3111b22c9c59585db1656011c46c8b2705f60b944968101031e01a444e40c98cb22de2016c0c9005a05da0b2cb27031e16a2037cb270bb601bc593406b95b62be4310404785ca1b8c17d8301008e2cac0358b251662039c596835f12b20dfc5558b2880d7011c5988b2b165a0c0417d82e502ca25cc1d58739165219e44ac835f137e2364036806b117624a458a4165964e0dfc1af8069125a2fd2037c2230e260d440208774808f19540238b2501ce03ac596806f13ae05da0b1c191042905661ce81578f722a9c20d40cd8b962222037c0cd008e2c940778b31096e130406a891d10360c0417d82f10dc60b940378157008e2c9437b82e50dc60bc417d8301019a12dc2608b2b165a1aac0ac801d004600841ff838513590566596850716620564455873b0b4224e41a341599656025c0c3863d050202dc28d41579416102448985a112720d1a05cc18112f901be0d68b2b10362cb45928999085a0e5456386e503e2141c02d806f189e055c37b81591656247440d8b2d11561cec05c84870bb6102a0acc1870c7a0a0405b851a82af06b44cc8ac7072a1b944c68997123a2c943ca879702c6283404e816b02ae302465288ab0e7605940b98a3707f21f7c0ac899b06a2064c59444c186f62caa25bc047164a0b9417d8301096e292c1bf8b2a896f2cb44eb43cd82a61ff4624824086ff2c9c606817b00822ca4426837e830b121c2e58a9281732cac1bd83dd13420c8c4b48181030a02e42b7428d831a15ba0fec9911661011e59880471659044632c862881fb2cac27480430e05011e412892d01fa011c496865501fa0c0417d86e305ca1f8c5fa818f013a025c595837b0bb607f41c78048808f2c9c39c8b29123a195418282fb05e21b8c1728b2b06f620140238b2b06f6195417d82e509d2041447e8b670e7e0ffc5904047879a02742ff827b130a13c415c82b503220c8c14684870ba618b4023873f09c62cec0888274879b247450e84eb079907f604e837b0bb60c8c27381fc879b1954089879d16521cfc1ff840509520fbc5904381931a3142146c3dd09d60a32024c79d00910a3659583d9008e17143cb40fd87022c9c14682e50dc60bec2438a9f11b22cac1bd87391652206c45588bd117619541fb8b7f031a0f342ff82b901fa0c8c27584d907b2011c5638a0b141a0e543d18cf6879b2cac04e8099012e13e419184eb07b2011c1e64381851a121c17d82e5125a2cac4ee837e86b710943b9428d85ca0c14371828d05f60c045958c870bb60dec61f882506b629145ce435b86fe246c1ad437f8bb60dec5fa8655031e025c1b6c4c90add0d6e547895f12de3092146c2f1164e1ce45948b2b06b622f445d836d164e1ce41468b2886db2b1c1c8867914e627dc4df832304862c544bd84b686b72c9c48e86e312210a3618082fb0e2a25643b2428b8e16263a113c5cb0b62171a0fec79b1655060e1b6838082c3010411340cd96620c0417d82f10dc60b9450d898102c22c9c0c78183164a33ec5968af106fe03d407984c1099a07f445a890d11562ca459582ef09ba24cc0bb809d030a064c2ff828b051a033429341fd96621b8c07c8a1b13020dfc26680f301ea060c5928cfb165a058418082fb05ca04345958b27031e176c26e81fd129e05dc023818513522e241ad88a902fa19643f3868a86ff1b8c07c8b311302060c5928161164e063c50d830105f60bc417289d1081225c4595810d0bb607f44a7804713520d6c454852d0a02268a0c1cb3102c21b8c07789d108122cac0868b2705bd05863718b3101f2286c4c08183164a03bc4e88409082e108459680e7123a0bec4078aab165202c448989711656058453a8c29048619ec0d68cb313262dbc5108a4b034a0c8c1bf8371105606443d28a4082c32c8c38689cb143a05cc2ab8160881322f445d8ac683072cc418082fb0dc633e407a80f3030610244df8aab07da2ca4000895902ed33ee50d8a2f1672060c5094cf9966227444b8896f0899064e0c0819299ef25c40f84959830e256267acb2b0ba20eb44ee4cef96560dec16447a78f4e18c2673c65906f61aaa2f1c5e30b26) (ReplayFast.packedGroup 6 0x90c0e98a8f00b6280414b41df8f8e2c5c10e821f07762f620e9cb2d09fa09820e8c1bf106505c616a828280eb01d4598416f80ea2cc20b6cb010c8d059e33d8b011929051e121851e81bb06fc1b040d7837e077c6ad8d6d0ed901d60b780dd0ece076c65f878d065a206c12181ab00ea24740a3407582de03743b381db197e1e3440d824303560cb40a3816f00ea03743b381db197e1e3440d82430356000c669833b01ae07b430883a10d6211cc6b184cf098a356c25b894c828f2cac26f8b2708da010c2ed83b707aa0dc44f8816481bb01d40b780dd0ece000c66986a30fc6257459340dd80ea1d9c0018cd301ba1dd459640dd80ea05bc3b381db197e000c66981ed028e10845008a2f165a131c0b380dd09961f1206ec5750162035c19684730c32037448681c50e6e254a0b3cb270baa1f7a0a3c76703b632fc3c6881b00ea000c669816f01ae1ddc3c881ed065a284c4b9896f165a2cac26f814706762cb4281897301ae247430883a10d6211cc6b184cb1ab607dc02c81d303a208640bb838b07e1051e59385750086051c5958b2d03b632fc0018cd3065a132c0b381db120a32fa0b3cd5b1ac61ac4353867f16562c9c02184df01ae07dc0b380f9181d059e59389f102c9051e60181471236152c2174147848a11cc30c875d1ab6358c59b86b10cb235b4353867f163e077c2f840f9828e2dc203ac76703b632fc3c687871652194403a824312e21d1203ac0f909261d9c0ed8cbf0f0e2ca4328816f0f1a1ddc3c8800319a607b403a82011ac61ac46b68d6f02ce05b40f687670006334c0ed8cbf02de124c07c8787165219441008d630d62035c4b98ac7165a2cac28184df09aa06b45968611164e15d4132416d942628c43d88a290f6a226428f817107c62cf40b6886110b62a320b6c3c502da188a100cd5b040225cc5f04201965a356c06b8201165a035c07081bf06822f841dd831284032c9c48e85d506820f041dd8af480eb2ca4196898d085a265c50184ff04061a9c33f83511652250440d885700ea0f3c4018bb10401080e3588d631ab6206c42b81e50a3e0f3c10188410c6103e6249876703b632fc3c38b290ca205bc3c6800319a607b426584cf098a250440d824301f20e544c68a0317c2208445b88031ab62a345968d630bf60e442a386b1169a0f8410040f989261d9c0ed8cbf0f0e2ca4328878d0fd6206c1218b2702de12fc26784cb0006334c0f68835098a133c2658b2913da2cb459586250e5615d45f08b011ab61a2c1c88c9f1ac62e6436d86b1025e19fc07c48358a3e05c441a81db197e1e443bb8a13145228c43c386510f1a206c1218d6d1ade1a9c33f816711322cf4367865915b2219241ac6b11ac62f846ad43e19ada19fc1f0481b904e25c442a47eb82de133c3b3800319a607b430886b11ac62f846ad45d5952a17ec5968391165d13e62ea8a12892705bc2498b2d19422c9a249c6a30fc505be40d87670006334c59685071662076c65f878d0eee1e443c381ed065a20d4249838502de2cb440d84930ece000c66985070162126c246416f965213e432889411ab6358c3588d6d1ade22640b3816f085a265c42b849b116e200c100416f91d605bc4614493906a2c9c5968b3110361d9c0ed8cbf0f1a1ddc3c887870006334c0f6832d121e000c66985071662076c65f878d0eee1e443c38d6d1ade090444c8167014e124c5988d6f1ada226445987eb115e22b45638857132e06ea3f5c775141e282c51887b1145225c42cf87a10fd5124e5948651122e05bc24988ea922f2cc432884931185243e3588d631ab613e41a480b10006334c02c850703b632fc59580d5028a08140a444f99652194410184f91415080e5948941164e2cb4283842d132e215c0f288b7100629440df83910c6208040c88713040616dc3d28b4691d72cc45058ac50d9d124e1c8849291872cc45078a0b145227b41f18a74892710b4249849e916709145e78240906b1d9c0018cd303da18443588d631ab62cb4283839119b22caa415ca0d08ea175654787b30e16090a100c493040202cc33d85d480eb19fc353835104022cb45d6838500ea090240dc76703b632fc3c8838116611f8e3b381db197e000c66981ed123a035441a87df9ab618443b647cb827608f2395c67b0c4918d64b984c713a102fe5938189017e0a0201ec72b133a1de2017c02f007a18d2356c3510d5a05f23d1c8eb0d391e763a0867b10451e6e48b891f167916de4b984870b6e147a3cac5db10362c9a3c5c3870b2e2cca3bac98d085a1f12099cb2903460d2412284c116a20a9c099837e8d7f1afc73a8e808aab076c2aa477392ea27ea3b6cd630d610d0e50d874f06851d3661e8b288e77230c467861a8e4f02cc3918727164a141c5d3470d80061d2466a470b92e22522384c65501ed02e629180b88b532cac1dc89b28a9f2cb401080230b510dd6011801d06e9125624a848f0e1208042a78b248e1310843b68b288dc7072c0778c1b12ba2ca219ec331067a2cea2c8cb2509fe1642114c22916551a865dd84a8819b0eb40664155823e2c944a08857145e055234fc96b12c2190a348ca1f051518f66db8dcc8c57108c4e9460991d6315a269c42509a516c627e84128b5313f40b945a192e232b22abcd95057a1a42293cb2b1cbe28e473388b3046913e64b98be089eb)) (q (ReplayFast.packedGroup 6 0x26041258357185104ce0018cd319aa25cc1d583a90e1a04cc06a8245063603744f88d5b03ee358c21686b11412282c5988d6d1ade28c45148a1f114a224c44c857c82672c9c3ef894d08c1036e59680db1a8e088206dcd490266180406c800b01b606743ef8da30d6a1af4495813b1b2a227c6a48919127211f2115cdab1652002c15e86b68443176c5d9804309d2201a0f7c00b1b461ad20cec0db1a922cc40f780db16623524099860101b2002c11080db033a2cc2110cd95057a368435a86bd1b9a36dc5568daa83df2ab4594419d965a35243b085e081b704cc30080d90016351c6a48b2d0456375417084670d6a36846d18d950fbe0af40df86b7096e36ac0f781bf048a0c8419c831101b614ac0ce84c3038107be5988c9b0c0235243ef88a5164a351c59681ef094e266445188cf0caa187c522871c83df2c946a48d471036212c30a874112bd070621381c082b7052408a41339a92204c2558b310e1a2cb40ad800319a633546a3832102662dd46ea82e1092609ac5f08d5a8267365435984c711b21ce4105844d04a622f45948dab072a2b1c52782bd0a0e25ec35b86bd1b9a36dc6d0826b1ab6016409981a306ce2f4c110865903dd131e06a8b2d045637544ab82e11b52124c35b826b11fe2bdc6ad8323068217e45a6838d17b512de6ea82e109270354233833b0cbd056e6a381cd039606fc6ad826b0016056c6a38d49039a000c66a893d123a1c045b58b3082b7375417084670d6a36846ca82bd0d6e36ac0018cd319aa35243868493166212ac25387750b7e056c3d044a79662351c0218d4904860b644b784e9094e147a255c00319aa1bc44b8853685b3090c16c4493914a2cc2236c8bb185108ae1d7846d045611b430080d900160ebc0068dd5186a356c6b18c671b461ad435e813b125621346ca422b85c2180406c800b001a1ad46d1822b186a1f7a236c3af08da000c4468cd288db000c66a870d075e00345938d4703da036423680d900160ebc00686b51b4630d43ef446d85c21af46ea8c350fbe368c09d892b180e3652233cda91652002c35b86b50bea36546d044598a3a1e2a223c659104510d65638a9688371a3420d442f8866027a0e7c5cd039e171a20dcc770f550f8e595837b13650f860a984230bbe15221e7c27905a6193a1e2c4250ccd0ef649080068143022c050843304b62932049c02100320c6c2548093048a17fa1ddcb2501aa0cec5aa438b950e0c9211acec704690d86598824306a90d761298245108a2ca2189c0991139014e029806301690c2e59280b10a0e04fc03f848c85b305e43f787a68553137c601429789d2119a144c4e908b10a0e1b8856484c32ca44a088030511097e547897303a5092e45c8bd6846f289c278421f8122111a10ec0a3091d08660148c8283df07bc379421198162c92106c19b0b3216220bdc7d102f605da105c8bb127a2c42101c6a312150806559887683d72c041e7862483cf039c04f41df8bf6016c0e941d186f6172c28e8b6506ba0c8c3b741c78bf6144209bca51149e2a1c154413190060d62083c33b0bd6143433a860a820b1f445e24103964e2a7c10a40e19cea2cb435f86c1185a24ba06fc4b10956146a065c3ab165501d61bb817c806f0cb403a8d471a92211c4178849124e247401b87df0c02000c0ed8cd3197e1e4406580751a9200dc3ef860103b632fc3c887870006334c48e87570e922cb46a38849108620bc41c884712822cc432880e1020a072c08180de820b093c00a800d046e2f6c09a81310d0e092c2658a0f14161ecc4b988790bf60e4444a40e19092210c4178839108e03844f8800110360f3c42b82430f4d03860828107165a1da44a08ab301c22cb44a08001077a04dc02d8906826f21fc401885681c305dc3e781ad038e069443f86f10f660382083c10301bd0416596832d046e20b4185824d026a04dc06f8617198e0b62065cb2908e6255c58e881b166207240f581c516520cec1228749165a1dd406581ab13e20e34082897316560dc461f85c507fe14b2082c50703a2284c5178cb481972cb45948775048a079c46e81eb06761d2412184f90d0a25cc0658b2b020a02340fb84f309961ba428d410593e20dc461f852c8207206c12189ed0a3d03861ca88f481bf206c101403780ea35246a388391ade1ac44248843105e211c3e681df19a6000c30081e3197e1e1c10c8b310f9a0cb403a8d471a9224740ef8cd3107235bc35880030c02078c65f8b2d006e1f3419680751a8e35244178843124e03840ef8cd3107235bc35880030c02078c65f87810f221e1c0df87490022037c21081030002194414b86f1040205e2081cb29086a2334081810711ea106c216875881bf06fc5958b2d07160ef410888da806f00dc06f820d037e236c59540df837e239408280db01be130c10e820b17e108762e689bc8433206c598821904a6091459486510405086603a8d491a8e1f3466988391ade1ac4001860103c632fc49383288407090c5478631158d00de127824d098605dc30b80370fc90806528825e83bf2cb4283839119b22caa0e8c7491055038603a8d49123a351c07081d1099e2f82070c0751a8e352448e81bf18ca2ca459684fd0e9220e46b786b1109220bc42387cd19a6000c30081e3197e1e1c3c080e301c22cc432881df165a1a8c267881b0bf2) (ReplayFast.packedGroup 6 0x141c66c45bd80523752164cc3f088a0b222cecb290032277a29cccdf1655143e2e584870f2a2a3a282c65519710d265948349191112f6264860e8117356c12d855f011512c612d8d5b19a632fc3e6855f085d12ae5948dab057a18fa252cdb3091f0af45d744819b2a1d621a0cb25165202941a043df86f60f7a237ca55177111661a88425092d113659685eb0dc511164b986f7097a282a152c1ef1b2a04ea150ce670bb9016602d805882730a84152813886832d7c09f4143964a0d040a1441f878a05f2199c333083d10ae2158baa8137026c04386328187030c64743118e6a2cc2044c0e7049e0222186c311171a0c321c1c177065e0e0a147cb290b7a0a3a217cb2519a6196c04541c3964e070c2e88732882b3b1c61743f79656101c59643d9835e18621d0cb2b02fa0c8c17c42c18b320b0219ec1db0fbe352217cc4df0eb90b060cd8586856f0e4433c850717690ab60bb8743030e0fda14cc17d05270e1c621427f856e2f1a134c2b904fd096e6ad8686846b2f4c4fb421d8c7206be73a8e7c8327124c0bb4151964e0c640c94031964a02c401840dd964a0154134408192e2298a03fcb2b07fe037203dc0af085632aa03bcb2b07fe0ddc1ec400b87221474374800b099217ac59585cb06f6006c00c8b2d075a0c8c5df89d8804f0764026400b801614743518027019a2caa013c00b09fa02a42f5851d0dd60e443b881d9196e01ec33681770a722caa005cb310016009c4ba8a1b00fe2ce45928507015217ac1c8851d0dda11642f1867909560cec1228077003212a203bcaaf14b2020403b807b13e62b4c3b1828b13da2d0a040c15114b226c40d7407f950e2b0a013c00b015217ac1c8851d0dda178c33c8027164a141c246807b00fe12940408b31095627cc3b189d1071609140d7ca850bfd022e630887b0ac9009e598800b015219e428e8877034a07dc4c08b2b075a009c0408a1b15e21d24505826315162a0c43a82451201009e005898101522bc4246400b815200642f5851d0dd619e41c8820d0a7a0d4415688a10a3a19e41c8820d00320d4429e80a90bd61bac04581770c2e2cc412d8679015222842f581f70a3a1bac1c888770a7a083400c83510116185c598842f02ee06a46088ef11d66054c2588d5b00161bb42f1840d1e8613dc282850719a605bc34385bf0d6a1da410e8a8712de29ec24089fd1cea2cac72f8f89080e172c1bd83e3197e1d244a289b7019a2f8c55a859d0f321a4c5b18b271a8e009c19e8611089a15941d08dd50bb231741cf823d175e0b840d780e1179a30c420d8431179208d44f386c51da628e466786dd15460be418b8444843b02a433c848f011605dc0d4821d05320a4c539421d8ed22a1c4b781eb165611bc59d82c10439096e5d3825b0b962caa156cb250a0e143a12dc3f1165600941bd83d50dee0e0210ec33d0559022e0548c11011610ac10e84150dee1dac507876304b618ea3b5c98d16611da633c80a918221da421689e48ed3123c4f2898d1661143e24b842b0a1d160e596840109ee0fea2c0c3870b06160452147679656176c4dd46a185721324350460f8a3a2dfa0edc1db0d62183c59f855488ff11fc661475d807e1cfa3accc33175e17543abc2bd0d391d165928cd30f9a157a39bc6b11192000a386c4fd003a0e1426946f398b223242be45b1965a0eac2d846e98bd62cca02cc05910e91b8e1c885070a1d1afe2df892a8a1f2cb430b850f02ed0cde19b82c1014a0ab2359c8e316991a7e2aa8c588d3b36a462c45678ad62ea42b34697965236ac15e8db31901000e00186b10c1e2cfc5f4468782de358c30787df1a922fa232fcb271a8e184463942218d660882115c5890b7e1ad40f7822a8c8f16242df86b5125608aa01ec7550079078e0b781e28c733a644d546319d322ac230cce990c71181674b8ab08c03259435f45e192ca3a0a2efc92f0d7d17764978e828523372c14845d59b963112135c26b1b4117161358da2801709ac00540d981b236822dfc0d91b45162606c800a81e303c434b457d81e21a722b2c0f11b3d076e0ed85dc8a97076c30040038006177216ccb4b05b107461d681d084bf1a1412f45378d3e05e2171c6a30ee2320a080c2e30201142e46f8b2c8417205c10541eb83d62cc20bdc9f102f50416006810484e70b8c13944f9901e24c448a89128263203409844f3965202c452c42a987560aa2278c6a30dc5131e5738ce6848f091c4ac44b798962caa1d3ca45074d12ae1a2850a894f0d044774493875e30d2217c98d135d03a6074842e87732e5c598403581d60ee40ec8034849726241254375870a0dd223ecaa1143e3392233cb2d0756074a128ce5f01ad088635a8220845708f412842218f9609420b7c0030c0104ce21c876a81b72ca46d582bd0c79035e06b80db03da036411080d701b607b406c800b026636546d086b50d7a04ec3b380030e1a33540b78b31116a2442110cb291b5608ac15e86bd1b9a36dc6d08da31b2a1d9c0018cd5166222ac4a841f783462c6a0f7cb291b5217d431e4133909a035a06ec3770b89035e06d81ed01b2002c5968dd505c207bc233822b0d6a1d9c6d080031b2a334c18d824501aa12dc099822101ba035c6ad8d630d6235b433f81f684432cb40998b270fbe000c5f08cd283ef010c06a831b09d203e4302419d9662))))) (q (q (q (ReplayFast.packedGroup 6 0x234473481af0c621b5416d8ef1022e2b4460e845d0e0e09b2425ceb30e6e1eec7af8c311d763b3c40347079a8e0c6438340fb81f61bd20eecb270e3a2caa033c067091501de1228b271656176c62d88a90952077403b471d8caa1c723fdcd95067a36746ad8b271a9215543fd484998f20f6420388d68b83092c2e0412d9b2a32fc2aa8c590259211e18c818f0d06327c3e7874313d611fa419cb270bb620ca273cb250a0e0e4459482450cf21cc419d80b1087a0374273484381e603d4404462b9b2a32fc19e8d9d1b5236cc6ad862a8643365465f833d1b3a36cc2a580d90276320414883210f4521065928cd30f9a1e8a3abcc810eae0a4241ccebd0f291a7e5938d470c221a7a41ac7550ef11b5676386310d4a1b523d7c9f10f5d0cfe5948245067d20862e58b290a3a1a841a54817902e2082419c24d049e2bac44d8176905f291440c480b83ae091a386cf370e1918ae31587fa8f5f1ebc3e788a88c57157c5d78321864218aa403cf33100d0bfe592833b01de0bfa03ac5cb02a6108c03a84bc90132bac0bd452b964e14ac16f412d901204b440548219ab62082416cf390bd115e6799840d0af120ae26c83b50d4619542e5851d06f6089c4d081d903ae2b3c04b832f08e11f8612181ea872f3d5c1cb46d7990223fc36b45e3884a1a8c2f146d799020a443f0855918b117a67a186d71e8a3d642f481b7193a042a411cc5910f615f2410cc3b160a2f9240ecd951ab62dec5828272902f25b45f2415183960c6432a85cd017e0542143c6590d5905460e58319031e05444f582868e1b1adc176c2ed0e19196e3fd88170cb621ec0784819953e204c549422586320892406cf331019205e24787fa8a572c9c2e5865511361efc295480f8866087a406c437100f1b1c403480b9b2a2f94315841a900f0b6c635811688f7399c763854f0c6210dc767868f154611ea3fec43707a51fee6d48db316522ebc6368758867b152c19e4389871205f232ecb31132e19723d3cb31131a2e6a1e3cb3116020f1a23dcbe7147611ea3b7c5c5125511ee7ab8f371e8a0e5a1e3c9790c410e5e35a8bf2853b19343e041f39d8e10dc3d3419f96622c041e383b883272cc45228148822f3d0c799840d0539023e5d0832e807f2cb401f81f7165100fe598803f022e1d044528354807f2cb40fb8b291656045c3a08b31114a14842918b2d0926064c1bd84e90856023c35587fb0a8205ac58d8199007e2e4a0a4ccb1103a2cc45728cb1103232b20a1c4050edd045e598819f165a18541c885f916520e5c452814915ce26041aa87e706ae293c0f9847b02861c3c4278b2b158e045c10d86e882932ef45954143964a03540a481428af33cdc7ab880b0bd215e408581b68fb31b1c634868f0fb1067e0cf8b2a887f2cc458087e4833f2cc45de8ae7165a13f424983ab0c2a0e442fc8b29072e2294535819f1662185459488a508f619ec55d419f87fa067c34589810fcd067e21f82650fce067a3ecc6d31d76182c5be87d887130e244d647e58fca2cc23f5c0a102f9002657e80088fcb26341dc47e3948a011c5648cb08f4f1b143d347df94d22cc23ecc1b715461b223adc10b036d095e3ad8256836b2f9c7ab855b0d8e28ec3478f3705da3d140da4007926a001a3e5cf5f0ab500fe01f8b2a8f8f1d7c12146b9958e1ae233bc9e10ced1e9e34787a68f6b2b3c65c447f8bb611fa3d8c4370f2b1b1c5be82db0f291c36305870c87a71b1c5be86d4807f00fc20283d283c7000c46481e28d932f9c36447a78f761e563698aa30e9f182c5f3870d836e1b267ab86c88dab1a3c551829d8da62f9c3058f57053a1b262ad810a83673b940d942ed85da1b5235bc2ed1e951ad64da86d48d533b5477546a59da61b222c4c5890d6d186e2c486b48c173e2435245e99f121aa2085cf89021505a65048169141516ae04e861a810f16642b380870fd916062c08b28833b1d240ce40818ea6020203cca3d144a01e22cdc5e90c150f3600183cc89631d3c2d5410580461c32073c0e70209055608d811d02a9049e09081270f4d033628e80cc87872b942cd4385870a2cb219bc4b11649009e1e1802684930cdc594407b849201ea078c56501e1091e291824683830ea40e04493801a124a2b2c1db0ac90e0e1db83828d6314742f6879483c7078c35843df8bb60f7a3d5c5210e861f440b340699656136403445a996560dec2d4460b8ce6182a3cac5cb17f1067e0cf81f28f23323419146f78ffa220c37b478d8722117a318cec70c610a5626482948f0f399c0d746f589fa0eac5c046318dea06bc769454f9d8e1b1421b41af835e18c2190cceb0fb233a2118c32104610ec61d880430bb60dc45654385870a153a3c0c7d314f91dde4128c528ed710b430f4769896a05da3b1c42509fe214a3aecb2d0bf2119a39bce5f04391cd659888ab008d1bde5bb8240882b105451c46eb9d6610dc5ef46e9965a108454488948dc72cac02184e906f603f45d98bfe8d0f23cc003465b9866123a31fcd630e6d12966d584a516510be659583ab080a0be2272cc610d2d04f6272813c8c7731a43184379973e0de22a4c7fd0a910876733821c879b31841e68564834f14dc0d344a598c2129231ccc61186507de33c81f6843b178410e46338d460862307c42109fe27922f1c3b509b21c122eecb2d0722) (q (ReplayFast.packedGroup 6 0x2c406e84590e8609fa1fac655133e327c1bd8b9f0a1509fe32a8c9708c609fa096ccd5025a2c920e7cb25009e014c1fa414798621e1a08bcb2d022e195428e81cf0bc22cac2b080cd0b96267c0eb81d910fa2cc40058b2b0b960dec1d685eb0caa2ca40a3842b0d5a2efc20289d888f73aec23d45e1965a045c5928b2b019a075c0ec85288ac320ac59544d189b2203a0e7c51d0bd6195459381510f7e13440e7824d0c2d106e6ca8cbf067a36746d48db308362ca2294c46115e5102e3088c330eb22dec6ea8c59155a36aa1cbc39713ce3d1420a8f3687ef24743aa8bcb1162102a0a3c7490496286c4c083ad102606ec6148af11506098c297412d825a0fda08ec561023a051a250c981150e1b0c4748242888f0eb4594833b048a2bc433c80b10e9a29cc4108323009e110a147cb2905d6327c33d8b85088e267c14744498aaa1d6461843f787ee30aa20dc5d50c560f4a133c52904cd0a6628e85cd1942222c4b9874913a10a4628183911969099e1b88aa484c309f42ff832d1991045e08b8b3084130c744714147873210a209cc8b704c1045e65f854b1b2a036419e813b1b3a04e46d48db3028e0a64148811704ce39d472f8bcd0c360ba40708b2d1656101c63c8b250f9a334c7af8d5b02aa1584759871d17922c9c6a38611155a08246ea8c3118763aec3a242a3964e063c18c85db0f5d051e13382a31e86051c7598cbf0a96365406c833d02762ab46ea823d044210346ce81391b5236cc7af8f331656397c38e85df07a610c42ea821d08922cac59680ef0de9051e13382a3197e152c6ca80d9067a2ab46ea8221027608f408b80e11cea0e644c68d9d027236a46d98b2d1656397c2038bcd18f2051c595871c828f0f4c2ea8c311cce06bc20d8a5104862b1c474814685472c9c595871c84e70d7432c81b480b309c402c4139857a099c08b8f5f165a32fc2a58d9501b20cf409d861b1ab609cc15e8cbf0a96365406c833d0276356c59682670942351c2aa8d9d164e18446198c81155a37541108baf0c0210347af8f331cbe399c2f083d90d1a0af465f854b1b2a036419e813b1ab62cb408b82670942351c2aa8d9d164e18446198c81155a37541108baf0c02397c73385e107b22cac19d898d073230c40d7841b0e8229441218429158e1d4c4748507102203bc64f805b0efe01c409c82a317b91a36759821d1e86112459580ef0a060eac5c04273964a334c0aa87cd1cea2cac72f84070d7a1b042b08eb30e3a10c45938d470c222ab4078868d04e637546408be5186208744f38ebb0dbe1aa4406456196020e6421488b70b81112677884488837099c08b8b27073217cc5958aad1baa18446a3840d131a2c047af8f33165a36546ad8cbf0d9e14945118ad9116e27b42148a9519aa2a9c5548f430472106c4f38ebd0f2a3bc40a344a196561c721efcdd5127633520afcaab12b6057a133ccbf1b2a36ac59482bd067a36746d9826716f60f4c38e8b2a87a7356c34f4299997e2102141c04107bd099e1338dd5050618446ca8cbf067a36742a580d902761a5c30d82e90c022cb46ad8b2b1cbe101c73385e110920a64759821d0e3a351c2aa84ab0ac231a475d83d2889f1b1c51d868f0e190f4e7598f5f13ce1b7c354880c85332cb46ca8cbf067a36742a580d902761a5c30d82e90c02397c73385e110922cac1338dd50506184408b8f5f1e66356c2f9840d07a6045c50d8b2d16560a643a480fb0dc10a6659280ef05310f4e6188ef1035e1c746a385550956279c75e8f4307a5099e6ca8cbf067a36742a580d902761a5c30d82e90c02099c7598431081a3d7c7998e5f043a3d0c2278b2b165a00a437a444f9de2112640087fc84cf045c5948b2d05060914014875514361c1c592833b053227444f1897312e20fb42508679096a118406e826702ed0a665928b2b1652091464f855f099219541bd84d913aa1124227827f05311d164f386df0d522032383c20b11b222f421446d59652091433c8b2505fe13cc3a68c270982142c2bf86a08abf2ca419d8245003e00842608b85051d0a0e593871d165509b62ed8b2a838f02c422c41179662045c6ca8cbf067a36746ad81c70c2209b45568dd50eb215546a3871d165509b65968d95197e0cf46ce8d5b165236ac15e82b71b662c9466981dd16f61f3441141dd997e1d120e3cb270e3a2caa0dac24f0f9e1d0c1414117966206d47638e75197e152c6ca80d9067a04ec0ee8117155a375411e8eb30e6e2cb411080e10ef6212421b87bb1ebe30c475d8ecf100d06d659681dd022e09b4778898114360e4465f854b1b2a036419e8aad1baa088409d823d01c239d43bd88490c22356c5958e5f18621c7473381af0c62351c55181b513ce157c3e687491282092c56a81bb083630a44b9896f19a606b440184b508c21ecc0bb81c7162506d67998ec7086e10347af8ebd1d9e3d0c0da455f964a335415b8da9025909b659581478e2a1bd407d80ef01e603d459282ad049626fc2438146822f39d47638b2d1b2a32fc19e8d9d0a96036409d861b0d2e0ba4070877b109210dc4258b2903ba2cb415b8b251ab632fc66987cd0abe1d242a58d9501b20cf409d861b1b3a1a5c17480e11cea1dec4248ec7086e1b1433c840d057a36ac3088f5f1e663d0c08b820b11b200a459588bd0dea30a208bcdd50956) (ReplayFast.packedGroup 6 0x29ec5f18a8704521e6423781eb05aa025c594824504c1014e7af8f430f610096595871d164d005e5958017164e1c7200bcb2d002e2ab4592805316520ada00bc61100a62c945958b2d1baa01d40778391193e139c03b8741004a19e419d8017061606845fd4025804a3d0c2068b2d1656101c72f8cbf0a96365401980d9067a04ec35e8e750d8208f45e68c7900a63b1c7af8cd5164a356c7998da90836399c2a78c310c620b6c369860b036e042c2ad8f5717ce30740968d470e3901de5958b25004a014c409811700ea2cb41d5839102b203bc2738aeb081a1a5434d84071cbe32fc2a58d950066036419e813b0d7a39d43608dd5047a2f3463c86110a0e3b1c7af8cd51ab63ccc26589810e623d0c3678da908361964733854f186218c416d86d30c1606dc085855b1eae2f9c60e89e7025a351c2ed83190d06211c3e786db0d1201dc2bd82d507f5056664f837b0caa136423085a708d60d6c64b83f5028f1d043a180898f4a144203ac40d1de22cb46ea802500a63d7c5928f331e860adc5968b2b080e397c65f854b1b2a00cc06c833d02761af473a86c1047a2f3463c814703e5014e5958053164e1c72029cb2516562cb408b802500ea0224029897902be0c0c594824705fa0b9c28183ab099605643a0815c82b300945968117165601d4044805312f2057c5928c9f0abe132459482fd05ce0bcc28183ab104a061c0ac86d4830f2ca4147878b0f4a2eea0aec3690caa079c13f802d07a105663d285410302142a029c979164a25dc3aa8a1b07ee25cc4b8896f046e0c9c1958b2907da28b419d84f9060a0bf402981590e82090c1a1853101660d2c4f986a1056a0aec470815d021e17f20acc9790c3e189456f8ad902b103fe38e8d46811302245968b25022e00944c680ff0e82061a044cb2d1656101c7598e751cbe365465f854b01b20cf409d861119aa356c38e8d4717d236746198757179a2f2401986bd0d8210c403a840d004a3d7c7998ef1155a2ca415e840b18623aec2664077831e2cac1d58cd5164a36544cf856b13d6330c2c9842305de1e8c26b4075965609cc5968b2500ee01d43a08117030e09bc5968b2b00ee045c2658369164a01d43a081871026293c528850307561a5434d839904862b1c0d487530dca1f3c67b805b06ce0b5404488130bb6121c418886708820854196819116110226595865501be0224156426f965209ba139cb270e3909be59280ef0ac1061e5958c9f0a060eac1bd865509b2325c40784cb173e145c191894b06ce061c02a838280eb2c945958077193e009408b8b2d0a060eac4c680ff0d2a1a6c25f84cb06d201d45968025022e01dc4c684bf0996204c1f84075964e063c2ed868304e601d45958b270bb62c041cc86cf0a4a19644f688b711521a2441482d5151a0f741b383d70bf60df402d808108860fea03acb290abe0cec0bd80ab0992039c1a5826f00e9110e1c9864287e32cac1d58b2506f61954221865506f62c9464f85030756121c3d2851f12be25bc0f58b290abe0914074850b07e2325a221c4b707ea025c3da43f5993e1324585851681ff045c5968b251656327c26c865506f6140c1d584cb173e132407f871d164e204c1bd84d9101e2c9428183ab090e1e9428f895f07ea25bc0f58b29048a0fc207fc563096e063428d40779cbe32fc2a58d950066036419e813b0d7a375411e85df004a10347af8b2d1656101c6ce8d5b1e663bc473a8bcd18f203fc2f984471e860ddc1cc86c3165225cc03b8cbf0aaa351c38e4077888635b435386110caa01da223cb2b088e3d0c07f8b2d1656101c72f8cbf0a96365401980d9067a04ec35e8dd5047a177c0128e75179a31e4778840d19aa36746ad8f3308ca351c38e4465902618442f9898d1ebe365465f8be90eb230c430287951d7a279c2558b4516021b3c6758ce90a4a2b643ed87dd13da147c5468aa90f71111e593871c888736543ac8c310c0a12ac4f3883887a3248c1b3437794a2090c3a98c2880eb01d42b140ff965a2cac2038e5f197e152c6ca803301b20cf409d86bd1baa08f42ef80251cea2f3463c8ef1081a3d7c66a8d9d1ab63ccc759871d17922c9c6a3861117d21d646188ebb1e861ec206fcc1f165501d61bb84a88067036430d4025804a2cac596875500162ca4555852a804b2cb40058f33022e1a8c7788b2500662cac59683ad0b96147401284a118e2111c367865914aa141c06f8ec7080e32fc2a58d9501b20cf409d861b1cbe1af46ea823d0bbe39d45e68c790d8a1a3c03a8cd51b52106c3d18e5f1cce2cac2f583910d463bc43498699075a3ccc6188b4d0c62100c07f8aa317ca279c20a8f370d6e17a2019c117004a31c435186930d322cac2e58b2d075a2c9428e83910bd6111c2508b4d0b062c041cc85250806094c4f688b713a22794474874b138a190c1be86ed16fe2a143ea830c804b045c2e18b2b06f6195408b8b8d0b962cb41d68b2511f62d945bf81870a0e14f42948a4b006a00cc01283510992110c04b83d108c90fc659285030a46148430987430fa60154029858107e1014e59280530a310a0e20282828bc317ec58c8aee8b0b161c5e1858482330b2c08c444f9cce1eec73e8aa318d2318c227415f9602057a0a3cb2919aa2c946d483211cea2f3420d81468ac32c94074833b048a140c1c882ff0cf2))) (q (q (ReplayFast.packedGroup 6 0x19a40af826515d61f3c0bb856902e606341d58b5705aa014c104827d0cc2019a03bc14f16562cb400b805100ee14840568187042e10141ff811c842f053c5958b2d002e01444bc83ab0bf2081a08ecb2d0bf2119c02d8749145e0474253852c840f2cb41c88af107f502b600b8669015a01420c3c253048a1f3c59481a91602170203bc051002e2cb42fc8b2b029e19a41d580ad10be061c08e8b2880a332fc2a58d9501b2351c0ed813b164e2cb45958407029e005c2fc8e750066260450d8207072217745788b2519a60ac43e684b303761ba407889731cbe014420986bd05ae1b046408a1918f207dc00b8b2d0bf22cac0a7898115e217745928a1b037625cc25983910dd22864028841305ae397c3e68cd31de210347998d95197e2ca46d487390de637545bd80771cce153c318868f15463bc465f8da90de63d0c5f28be7072d082618a8208840f2cac00b814f1672177459240ad965a2c940568cae830f057414a414f802e2cb42fc814f00a22cac20281e706f6061c26c880f129a19a43b28780830f005c3348b2d165617e40a78051080a0dec10387490722217c37483f312e60d7c5068b0f030d081e59580170bba2c920f3cb2d071a0ea410b41d386be2f020c3c4eb043d053e598814f030e2cac38e8b27165a005c0e9873916520ce415c82450e5d074e38e8b2709921ce45948339048a0dd4296418796560dec59680170cd2061c38a84d9101e057c0bb40dd81ba0cca0c3cb2b165a005c334837b029e19542fc8749030e007c01080970722127c35686ab142a10b421584451102283a0c3c017165a2cac7788eb3080e39d465f854b1b2a036438e8d4703b6375411086c1086204ec11e837b029e1f342068f3302b23d7c72f8187002e053c59584c90e9219543af8b07131a25bc0e9899f0e8207ac59482450672065a0e9cb2d06ea05f20c3cec7086e177466980af0e6e113a0afcb2d0bf2015c1e081d282bb19e4122833903460ae415941598b9612f20a7cb2b002e1774592412d997a2cb207ac1bf0756015c07a881e822f2b7c23e40eb93da29d2057cd951a8e076c6ce8b2701e20a7c05740dd863a2012067c14f019d02be5d788ff1b2a1d645d7896d0ded01de2ea8c3080cb195404b849f084a11a2029cb2d07562d5c0b982d507dd005e00b8b30807703ac06e402589fa2bac3c640179656005c593871c802f3d0c2068025022e132c25f86a31ebe2cb459583ab1cbe32fc2a58d950066036419e813b0d7a101c73a86c1002e1f346ce8d5b1e66184403b8ec7072202bc59680770722009408b86a310263d0c20680531302132c25f84c51ebe2dcc34a869b16560eac00b87cd1e6632fc12587391baa04b40c785db06320bbc01d824b130229442808ac7137d00ee36781590cb2094c17a81b50efa00ec40f8b8707ae17c410383eb099201942c3415990261b3c32c868905aa0d9c1fd805b0bf625ec2978ac6825b2cac2038e5f0a96365401980d9067a04ec35e8e750d8208f45e68c7912823b1c30883ab1b3a356c6a385550eb2399c618854f0c620b6c369860b036e042c2ad8f5717ce30744f38b4519a61f1464f8da907a62f944e988ff15ee2214377850b0bf621e2057cb291b561a5c15e82450f8a19e45e68cd303ba2e6463c840b015e399c618854f0c620b6c369860b036e042c2ad8f5717ce30744f384ab0aae37546a382f30bb60bbc404852d007617c203bc6111e86009408b80530d463d7c34a869b165a2cac65f80170f9a047438385f31baa1c7459584071cbe152c6ca803301b20cf409d86bd1cea1b046ce8697179a31e46d58db316520af45d78c310c0a1b1c122840d1ab63ccc6a383d317ca279c75e8b7d05b61b4c30581b70216156c7ab8be718d60bdc6698679114213cc64f874d05aa0e2203acc1d0e9d014e595837b004a13644078e5f197e152c6ca803301b20cf409d86bd165a101c73a86c11d6610c432a81170d463d7c1d580170f9a36746ad84cb1e861c5438e82a31a8e1844409855518661d5c5e68bc900a6375417382fd06062ab410588d9165222f40c08247158e00b4533850f07b9014e595871d1a8e15547598d950eb230c475d8b2b0e3a351c2068eb307563ccc21b83910d8e2df40ac82db19a61b4c5a2860b13ce06dc36f8c6b0d9100965958025164e1c72012c017004a2ce47788e5f197e152c6ca803301b20cf409d86bd165a2cac2038e750d8236746ad861100a6375411e8bcd18f2204c03a8f5f1e8610345958f331b2a1c740f98d470892181203ac74913a225cc259842104c62a0c0058b29049614bc61440538e92082c46c88bd185100965958053004a045c00b8b2b165a32fc03a8dd50b7a0bcc17e8303155a236447b866b14e62ca42578323048e0e241af804c80eb3ccc77884371cbe152c6ca803301b20cf409d86bd1656101c73a86c11d6610c476386c50d1e10343088d5b0e3a351c2aa8d9d18661d5c5e68bc90f762a8c35a875918623aec7678a3b1e6e1adc2bc40538e3a2c9a026c04d0ed1009600b8749145e263401280531baa1be446c4053965a2cac2038eb31cea397c65f854b1b2a036419e813b047a2f345e480170e92263408b8a2f136e2c1c01986bd0d8210c47788d9d1ab63ccc308875f12de103438e8d470aaa1d646188ebb00a625cc32a8b2b06f614742e586990d26) (ReplayFast.packedGroup 6 0x13f404d8b2b09b20f1427e83ab084a0e445988a450bd60ecc3518263160606b4009853503ae09340bf8c37164e1c2c1ca831f050e1b3a04dcf5f1cbe038421886c501362c944a08b31148a204c35d881919620bc455481df01c9026e5938d49019230c403989e7168a0acc1238da880e73acc21b840d0365019e3f98b31114a2b945928941148a32fc2a5804b067a16fc66987cd0116176430d8dd5047a0ba46ad84371d663b1c5c18067166222945228ae517060c4459289410e92071c4ff86f10b462cb405983911195019e778874905fe071c2d08b271a92209c3788a631cbe1c7c2ef8b2d08620e4436281d5093e156423b8737056a019c7af85270539019e5938b2b0bd62f540e585d10a720c8c04d85870182305a025c0731e66019c7af8cbf0a962c943e68cd303c616fc30d8dd51d662cac72f82e1165a39d420381f70d820a94218823d00962f341774073838632fc2a58b250f9a334c0f185bf00ce052c5938d490596176430d8dd5047a0ba414f81bf166229147af84371d663b1c7a18b2b0e92397c5968e7501c22f34203839108622f2436282b503462cc459685f907221d2459381bf148a2cac065875d00e6217c02d820f04362b940e388a503aa2e0c413897112be298c1a88199090e305a0d1cef1043a2e9461880c913d2071c0ea8615104e1bc44b88a630e26068a0e1cb2903ee2cb20d1c3f903fd052e59289411662291440c88130d7621cc5538aa91962039654f8b31148a2c9413b8ac70d9e2e5443540679656052c593871d02962cac1028b29034619e459385ed03860c6412288f100ce170c0724205964a052c595820503860d44596839100de07564a08b31148a1d2457281c7114a2e0c3b586f10929052e0a583150bda2cac5968391075a160c42f821316622c940a58a450d760754592894116621aec54f8a4510261d245f788b913da1eb421a89bf10e621a45538543072a2e5456b8add02d2181c59e88d3124a001a0eac30b0cb22cac596874903aa170c13a8971158e0e54328877d013a0dec58d86ab0436276c4db4275953e291459583cb137e0e543be89e515de086c4ed41d583aa2cac0668b2c84272ca433c81a3067218542c385c304ea2ca40d18679048a23c419f8067063a084a18ac017165610347998ef1197e152c59287cd19a6078c2df861b1baa3acc7a1871d1a8e0a7c1e685d91cbe08f435e85df165a39d421881f7179a27a418a422d856a08b218acc3108f50c2e2d089bf19590bfe59886bb148a2b9445281c70b4226fa0a5c6b1165501be59385db113606fc39983190e220814334806f06f619542158a790f7e0f2407ac7430295028e293821c80e713641e28b27063208141c885f9075613f407a83fd093e025c5748545014601cc0bb87cf0d5d081e4b9820685ef2cc452289810621098649387190e923064372826082930c44501814885df3bc40f941879eae1b7c0c38be6807700ec59242ed814e3262168cf43081a1ec2165ccbf03b60ac421742bb8b9a147444542b98472182215acec7086e1eea159c817054732fc5928cd30f9a15f214ecf4304390a5676386ea84ff2cc413f8624851f2cc4522862484fb332c269427396520414296421d881a09f20d9cebd1d8e08743dd8c1d0dba1b7c18b81b2833f2cc4098819e80af0c7402b41b3836609ca13fcbfd0c4109f6551831704e72af417642258d460892137cb31048610fa116cba5154608b2130cb31114a13741b0422d957a08b2106cb250a060e4433c82ff0162083422c41f39d662f240f940e986762e8c07489f0848f1a9c33f84d2845f2c9428183910cf20bfc05882c108b107ce7a1840d03e508b67a1840d0da615e210fc71502f5085e3a587490f51071e59888a515ca1fcc65641b596620d3c3b5883e83632f243ec4199872217e42c34197937e05e20c3c43718d5049676384370249054e65f833d011631846758ce902a61f5c2ac41838dbe2e3a0b9c43716f905b621b86c682c30e440e3415f96f625b440e40dd964a1f346698cbf1b3a078c19b40c99a9215946ca865a80cb2c94517872080970dec32a85a5093a12640328aeb019219a43b2894d076e05dc02584c90b4e06640c685630ba6175c06e869b0f8208bc63e414f96520ce41228196829719540bb842b03061ab208ec32f09b21352064c37b09a102be28e88fa815b22f44ca862480a732fc029407782da2ca2029c0af02a6365465f8d4703b63674593875900a6052c37b405796b6258c54240539b2a32fc6a381db1b3a2c9c05785490eb1005e00b8b3080a3162c3ce8586802f2cac02885db031e053c00b8b2d0bf219a418c81bf02c2014c02b83ab01ea01dc0648017165601440a7818f0bb60c640df816100a6015c59680f500ee02b2064c02507222bac27e82651652160c5ab876502ee100c2b4837f040a06c439c82d105961f0418440ad831e06fc2ed831902c20e1408e407795d61f3a02bcb2d0bf2260450d84b303760e44578897312e21ba4209805700ee09140da80c9165101de0338981143606ec4b889ed0a021df410d8b1a80cf2ca419c852c80a717745924051965a2cac02883ab002e17e4334807707222bac27e815f04ca217c2c18b570f9e05dc20180670d361a5416a856902e613240cc818d0c6e014c116829c80cf2cb43348aeb1605014e59684fd0722)) (q (ReplayFast.packedGroup 6 0x10c4362807313ce001435d8813153e20641788cb1169e2aa44b989ed0b42104c18f8ad715ba0b5c15c4067856e213459440518bb61212025c37b0a0e0e4426c842507560a0c2a383510992310a01ec007056e36a465f854b165217d42c48b31114a2cac01b8f5f005e33546ea85070722101c21b8eb31d8e3d0c5728a450a7e1fcc2d081b515fe2bec73a85dd1cbe064c28f849b093e356c19e82e11a922a6454e82410b7e0a943608239047a10c423b8c750d8a30c44f38072806f001c283839116560ecc2f583ad08c225142888583169a0c7c22687cf156605fc2858351014e025c5d386730cc20824187869305aa033c2f2402f9baa001c15b8da907222cac20384371d663b1c7a18b31197e152c0178f5f006e365400b80d90066291401e8b31005e00dc00b8a45197e152c6ca803301b23d7c6ea8007056e36a4594850707222cac20384371d663b1c7a184d9084a0f142a382410a2e39d42ee8c9f1cbe2bdc6ad833d01da0b8431e8d9d0d8208f46d98431175e1b1461881b313ce2f9462c85551a92204c54f8cb10d76097c13b89ed025e1cac465403d9de239d42ee8e5f067a0b841528d9d0d8208f46d98431179a1b145e482b5043a2e946188baf0ff623fc57b8813153e32c41918b4f12e62d3201bc02f1ebe375400382b71656101c7598cbf0a9600dc5988007056e2ca40178b2b09ea00f400382b716560eac5948c9f0a0e10942a3839110260bfc1bd84c906ea05f42308655031a267c0a38562807b2c9c38e8b31056e2ca4452850707222b9432e8a4512ce2e0c0f28571174e17ec0978466806f3bc473a85dd067a16fc152822b047a1b04218803716620adc59484f50e9222944a0850707222cac572865d148a14fc3f9896710ae079428a8b83151a147c57f8afb029a0bc45d385fb153a20f4059812f0dd21f0a01bcf3303e6397c5e6402f800e2cac1d685eb0766141c1c88511169a241c2c187cf080604d4095812f0b360c345d386611509001e596802f1de232fc2a5800716622c944968d95006603643e68cd3086e3acc7638f43007a001c0148b31164a24b4595874715562c9c01b8da9048a01ec665837b0c82176c44d835f187e03d201bcb31000e00bc4128b25125a1d1c595811300963d7c21b8ec71d66397c65f854b1b2a00cc06c803702761af42038e750d8210c436287cd19a62aac6a480f1053e2c9c7788f430dae0a8c5e68bc9056a08745d28c3100de057a01ecb291b56036c15e803d1a92037407882a30d2e2dec17487370c020ad421886c500163d7c051403d964a24b459482450cf2005c522882516560e4449e874704162a7c3bc803d169e22f45538aa9158e128c4df83ad072a1be4210841304c62e9c18f80b3015214b4254860702fa0b7414d8b09172a02f4028404b964a24b43a38b2b15560eb4593815105fa0aea017cb31164a001c02584fd16560eac21284d9125a005c52288250722086417e82f305ce0c0c017800716622c9441287471556044c5938b2b07561364212821906060bf41bd865505060e3c2d3402f84e60c7c20285fb0f4a0d941d3802e80972cac1d5842509b218ca003cb2d000e005c65f854b00960cf42df8cd3164a1f3404585d90c36375411e82e91656101c0338ef11e6610dc7598ec71cea038421886c50d1e026c7af81f31cbe2f3204dcef11d663b1c7a1800b13d21cdc618822c80cf2cac00380670e3a2c9a033c4371d8e3acc65f854b00960cf42df8cd3164a1f3404585d90c36375411e82e901c210c43628e751656001c0338f5f080e10347998d5b1e86184472f8bcd17920ad416d86d30c1606dc085855b1eae2f9c0928ebb186203fc23b406787562bac2e5851d0bd61a8c2e381d71605001e65f854b00960cf42df8cd3164a1f3404585d90c36375411e82e91ab6077421b8eb31d8e3d0c00380530c0210c4362809b1ebe019c77887370181026e596800700162ca2029cdab1b662ca42528baf00a61a9c3f482c480cf2cb40338f5f000e36ac5948b31148a32fc2a5804b067a16fc6698b250f9a022c2ec861b1baa08f41748d5b03ba10dc7598ec71e862cac1c88105075613f44508241094a397c61880e108621b1403989e70aba351c6a48813153e32c44af8b4f12de0c7c13e8b4b0291019e595800716522cb4009c6a307660e442f586fd1605001e21b8ec71d66375465f854b00960cf42df8cd3164a1f3404585d9047a186c1748d5b03ba019c029860108621b147a180130192019c59583b301ca012c03380131de232fc2a5833d0b7e334c59287cd0116176430d8dd5047a0ba46ad81dd086e3acc7638f430c221204070873708620ad43628aa3062e30c45d28abd105a0a5404d8b310d76004c0258067165a0e4459583ad000e25c41ca89ed164a1d2456387230b5619542f58583148a0c640a586930d32170c67a872b0b1e063c2ca82cd0991052e5958b2d075a0aea04dc09b13cd039659385d102a2226c3e740c99de21cdc7af80c1856a028a029cd95164a1f346698cbf0cb6014a04dcd471689001e59886bb153e204c5928749128229144df83cb072a2a9c55486cf13ca05a45ca8ad715ba108459e841104c6249458685ef11aa001a009c04b00ce2cb41c88b2b1b2a32fc2a5833d0b7e334c59287cd0116176430d8dd5047a0ba46ad81dd086e3acc7638f430756) (ReplayFast.packedGroup 6 0x147c3fb86a3000e14cc112402f805e2c9c025800500a2001401b8b2b00262cb2028cb31008e22b45228ae5164a10644c68a2f0e92239c563800915f2147c5098a99153a285c1ce883d126e01b420e86f1139a2984321404b8e3a2caa01bcb31164a106401b8b28805f2cc4592800508322cb465f854b19a61f3403785bf0c363acc6ea8f4316560dec308802f1ab6022c2ec823d05d20384218804b00a6012c595837b165a0eac26c805f164a2cac1bd8005165a13645988047115a2a7c5228ae51026249c20c8b2b131a28bc3a48ac70fca11f40048a130a3e2be450b85d10f32014202fc7150506176c5a986cb0e06100420187d102f607a40fa81f901e602844a3843b09920cc42b1864b0f81014e6a384770e6e05b402988131662249c0028a45008e296c4b48b4b15722b044b78cb080a73ccc20680531ebe30c475d817305b61b4c01b860b1b5606dc2ae810b13ce061c2ad40538e2a2cac1d584d90d46172c28e80cd14ba075c0ec8945065e02844c6881b17c632ec12183230cb208d2028c4110445012e5928b31000a1064594803782aa09ba017cb2d03ee2ca4595800516622c9420c826f0e16016c3ae4005966200dc00b8005125a2c945968066804b0cec01d8050800b001401b801700a62cb427e8b2b07560e4401780ef00be00945968b27166200dc00b88a507220014573804b13022cc2025c6cf06ae1f9c527804a80bf2ca4028867901620cec02a848d06ce051460282450e99014e596805300be2cc44c0839115ce229436787e706ee12c4393405f96520ada029c005166226045968af1072200dc00b8357164a06743a48b29185219e412b80b3174d012e4528a1b189a1e1437282d909621c9a017ce75165a37540128b270c2232fc32f8d47006e1034799802f1ebe3b1c7a1854b164a334c15887cd011231840298e5f18622ca46d586bf0c8e1a5c3008e670ef606bc31881f707b21a946ad82db0aba1b4c4f38074804b012c5958b2d072200943418050804b2cac596804b165200dc00b8005164a00945958b2d0756176c38c892714360dec1d18a5d09b1012e5988005006e017c040801715ce1b3c3a08b2b165a176c1bd84830095020659889810009017e59280051662092c01b8017114a00bc04480970e82293c12181e50de22cb427e8b2b0756176c00b8ae713020dec04087e70906017c1ea84bb19e5025e01e8004804b176c419889b00490226002803704c2005a03dc6e50f0900963208024806f00145988037021a01ec0028b2d16822ca415b8dd5165600bc5988005006e2cb42038b411b562ca472f898115e239d450d8ef1148a3d7c7a18cbf0a962c9466987cd0e9206ec0378635064a1afc3238d95047a1b0415e80dd179a36cc63c8baf1cce153c6188631043a10544f38be50f4605740a7837e80f71d5445e846c80e7204c54f8cb10d0a081a01bcb2d00f600dc59480b106760964039802f164e2a7c4098b31148a0a4402a825e80f72d040024073806e00145958b2d07221a0c5a0805189fe2ca4058833b04b232d201bcb31005e2c9401b8825127a01445938cd71622082c45e8ac680a300dc598802f000a29145958b2d13021bfc45d88bd00a22ca412284fd07222b8c2718ac719ae147c24386d880a32d040024037966200bc5228005165600dc34a869b00f600dc34d8695000a2cac0398b29165a014203dcb2710262a7c30186850b622cb41c884fd063e0fec2018b41165219e4122852d066215da039cb41000901be0f1833c80a30c641228679075613644508ad1093a115c22d845d16a60d1c3c88284806f2cb40178b3100de01445948b2b048a0c6401b406f964e204c5958a45196203ea01bc84315d6190421d81c9006d01465a08004806f0e4427e845e805f00145988051165a00bc01b8b290f8a02c419d843d087209642264051894200f4594800b165900f6598898116821b3c5738016806f0014017803707222cac1da86a31662260457388a50fce147457582270ee21b6c4a240379682005a017c005005e005c5a08b2900162cb2017cb25000a2cc401b8b25005e2cb201bc98114360e2c0dd402f8d460014598800b05322ca41308b26800f0eb46514005965a001c15b8b2916562cc400288b51272019c41284610eaa2ab45e58b27065a1a0c1bd86550bb6063c3a1856f038209542cb87cf095a31ea002c007056e36a45948507072210dc7598ec71e862cc45958cbf0a9637540178cd5006e3d7c00280371ebe00bc66a8dd5000e0adc594850707222cac2038eb3166232fc2a588a5007a3ccc1bd8e750bba356c19e85bf054a08ac11e86c1086201bc7598e751656101c6ea8007056e32fc2a585dd067a08ac36084310b7e0a9411e803d1e6600dc7af8073006e184421b8ec71d6639d459584071baa001c15b8cbf0a96177419e822b0d8210c436285bf054a08f46ad803d081a3ccc7af85071e86109464f854709920dd40be807b0e8201446a3855518c227a439b82b505b61b4c30581b70216156c7ab8be7024a30c475d407b993e141c212854709920dd40be83ab10260dec1c884610caa267c0c687430112158a039cef103e6397c5e6406f964e352434185db0aaa054c4f4877b03e63bc42128c9f15d6012c2a3848303162e443a0816b0db500166ca8017006629142ee8e5f0642106c1708c310bbe)))) (q (q (ReplayFast.packedGroup 6 0x2cac65f854b008236ac03780351ebe00cc5988a45000a00bc4c683b9008e22bc4568ac713922792019cd95057a0364019863d047a0ba4070843100ae351c0ed8d9d1b662ebc39b816d18623aec0b9821d0306279c5f281f707a5015e122865506f6176c3418641031e09a43df835f0e8630fc1b6403580da01bc19d802f000a2cc40208b2d16560dec1d685cb0a3a17ac01a806d000a2cc4017806f01422c9c5228041131a011c04483b904a622bc4568afd15f22b1c04740358caa202c02b84eb0702028c01a804f080a01740f38a4b0279015e1228655165a041c2f583ad06760dec5f182290802100c04b855f170a04b402b81808147157c264828d02590286037802f1656338c2e58b2d075a01041bd806d01462cac0028b31165a0eb415d8693020e17ac28e85cb067629144c68ae5008e02245e98253187e27dc64c8641014a0d041248a5914960b1c05040a38caa09142b640a1871a1aca037c02f000a2cc40208dab16562cb42038e7506f601b44c68ef11d6637547a18cbf0a962c9466987cd0e9228bc044806f1cbe2c1c4db8d950b7e04ec1108d9d12e6195412282bd047a1b046d98bcd08622ebc5e48c3102da3aec0b980a1165a002c03640a19ebe08740c189e717ca0a8c3d18d4712fe2d4c134832281372cb42f583ad072219e41d984610a2208040d0844c812f1304660408f931a27945138b2d0a0e2b945228bd306762cac49387f9153e204c1bd847d0822216428f862f15720eb42e88ce307aa13ac145874b042e0d042e189430a3502265988749160e1d7c4b78b311696106437d406d800a2cc4017898d16562ca4580837b165a010400b88a50f4e27843ef865714ea1d045278a5104de279462681a9051613ac0f2806d16562ca4598801715b62b8400287a70e82263458088a50cae0dec493834d0dca0b7c024406d964e176c5d08cef08560de2024c6450a260644443404196562cb40028b3116022634025827f148a239c12989ed14be27945178b250a3e338c0208b2b16620014580898d04fe27b452288e714be147c28e85cb13ca299456e8ad700961954129837b10260d3410a818f063233d412a8c7a80830544593402f965601045968005005e2cc400b806d01022c9c409892701de140c03383ab131a0dec26c80890e822f0c29183b915fa2be4024808f13f225c4503896f1696044404b8b310082005c0448741000a2cac59684d906f600bc0778503131a019c036808100922c9c40987a5045d025e52e83d513de158c3cb832f03222d6402a839f0f721f7405a408f965613640208b31002e0dec596802f01de0014281898d00ce01b4040808900922c9c3a0897b045d012659880050e820ee457c8afd164e204c4938b2b165a0eac20c8749009227e44b8896f158e2d2c3f783590c522b840478a5d0c5a1e5c54d883c809328bc3a48af915fa1d045938813124e14ec1fc851f1426297454d8a17107a0e742088049126e0ef44628644811f121c0c288610c5d02265958005005e0104598801700da0204593898d193e0224045806d165a0832045ca51149e1064563808a80eb293c28181a900aa090c5a580750efd022e20c819681132cb428183b90cf627dc0b04081965a0eac5988503131a1c5464f833b0d06087c3e880ab0866039c05080810e820ee421f867b0f562dbc2bf812c810313242ed8b2d06f6121422a82930a35019e28e83ab0d46172c44481d900cd01e619d84d916620eac341808100f21f440cd81670fc902062ed84d907561c5425b82830fd601e638b817a80eb02cc258406d96620014017804116522c0400b88a5165626341dc8a4f0e82195c64f837b09b227843f081e5035201b4595801706f6327c49386e514ae16642d3406d964e176c047837880cf0eac35180cd03ae0472029c191078501060178b3116560104522806d048a014c5938a9f1026180c3428c9f00ce00145988041148a014c5938a9f131a147c58089ed04fd019e2af86791981014e017806d00a62cac26c8ccb01d2019c204836f165a2d4c64f855f064501b65988041148a00145948b0100ce2c9c54f851f131a27b413f4067800a014c020802f16562cb45988b01148a03bc1d585030d062634367827f0cb2094c45b88b9193e019c34d869507560c6426c8ac70996147c03c8487153e12dc0be80bf031226140e28281012205dc16a81bc80cf04740e28c1a80a72cc40208a45000a011c45788ad00ce2cb45988005008229145728047114a2ca4017825316560eac4c68bd3115e22b4563851f090e27740294067964e2a7c563851e80a7140c594839101621d3422c404b96622c04452827e808300bc59585e2806f2cac1da86a301de1364598804709e20c1c59381cd0b720dec52e8968805f2cac5968b25005e2cc400b8a45000a28bc3a48037048a012c0298067005e005c5958b2d006e332c0204067964e204c54f8819169e017e59683ab0cf201440ef82aa80a72c945988a2f00121d244c68a4512821ca40aa86cf03d618741728ad7024625bc3e48909148d010659683ab09b210944508667064605f4020876680a32cb41d5839109fa228418f850a809700bc5968017006e2cac0094037800a2c945988a2f00121d244c68a4516562ca409c8b0112821ca40aa86cf04fe18741728ad704a622e44f687c90a6e284c484850907d2) (q (ReplayFast.packedGroup 6 0x1ef41a4850d09f62052024c05d0eaa263411b8b2d104a2a1c09b869109d6012202ec05f158e1e845bf80b3099204fc4b9805c80a72c9c3dc80050002209459888ab165618a4570859f08222a9c10a818500a501ae0178001166224b400388ab12362094182800500662cb45928b290eaa0cec17e80670e0224c449f898d046e2cac39a837b0bb60b24035874109922dfa035cb25165a1a0c39a85db05fa2cc44c6837b104a2ca4455862902222924395859f03160d04553847f0aa605f41918a8d0f560e1c4b9857f1699019e5928b29014a04fc03e834a806700cc5964035997e152c32f86bf164e18446a38b2b06f6139401a829e806700bc019800116622ca44968741041900de59386111a8e2cac1bd8cd5164a36ac5948cbf020200d632a8c97006d00ce0028b31000222ac0038825060a2cac496898d005e18a41dc88ab07562c944c6872b09b22ca417e82f30d2a1a6c1a080350a060eac59487a5193e142c0cd8943055e1eac15f82c300aa00ca01ac3c3096e27040be819b01760aba019c8e306cd00be4268000800f00140008735000e2c9c38e8b2a800f00bc002800100662ca419d8b2b06f6246c59888ab104a24b44c68755106a13e449f800700022cc445588350eaa00144c6802f00662ca419d8b2b0e6a0dec48d8825005224b426c80350e822cb40408c9f0756140c529871500ea10cc19787d10342019c25880b30ce204fc1a582a70cae01f406386750cc6132406f8a570ba6175c55c83da80cf29445278b2b04862b1c3728cf700b6218c43880710c8a20c40c8839a806b2cac26c8001166222ac41a893f0eaa13e4002898d00662ca439a837b12362094014892d005e18a43018a4915c22b6c596808114a61c542198671016612c401a83c314ba0f542dd823b144e285c42e88a71915001e11b8b2d00d61d04528803d0f72019c3a088251656172c09b800709d6287c024406780be2b1c0d584b10166070401d806680d700044128005166222ac595862915c22b6c2cf87b908222a9c54981850a3a001c0b183c280cf09640bb405f8d222a445538b3c80931e642dd403d80d62cc201ac825030a143c43788a7158d00ce598891b0eee1d444ad819e805f00bc595871d166200045928761164d00be002873500032cb45958005005e00d459c8b25166225e401e8001002e2b8c3db8a4506ba2ca45e9833b16a21674191803316560014017803516722c94598800112f2005c3db8057165100ce0398b26800300f40028b31006a2cac0178b39164a25e4573804106ae2ca419d8001166225e41ab86ff14da00cc45789e511d205e44e1854c80030dec02389d113ca1b0c474874b189a28b4513837706c2147c00083b9048a2f4c2438af906822ca4595871d117e23045a88b270646045c4098411047e19142258ab9013e26ec1d782ac808f2cc44bc835715ce25bc4b88ac7189a2d2c2588327138e188201ec005166200d40178b39164a25e459583ad0942338c01e8b29067609140238b31094200f459485eb16560eb40028b39164a25e4573838b17a62744283874b039e0d04096851d13ed011e00b8ae317a62d442ce85070a3500d65968b2b075600bc5988035002e2b8c00289790f6e29141ae8b2917a6011c0778b51067616741918049164e30e41a98683038a0bac26584bf16a60dac23180e702ed01261d58a9f10262d3c64f812c808f012401a80171662011c5938a9f148a204c40c8b4f000a00bc01a8017166225e43db8b29164a2cac571835d0e9228bc02f4049800a00bc01a8b31002e25e43db8b2900262caa023c047006a0c640178017000a2cc44bc87b716522b8c1ae8b2b0bb62fd438a889b012205ea023cb2b006a00140178b31002e2b8c4bc835d008e2c945368af915fa29142078a9f10262a4c553883d139e1072023c3ab0d4617441128533111501065988ae7114a0f1a01acb2d006900de5938813124e33ac67483e10fba1f6c3dc825c806b00bc0028a6b006a2cc459480370676140c0778b2b07562c9c573897909b20dec38a80670082327c02381ab115e12c431080b30ce1011e50d8005166225e41ab8ac7008e293c0248242808f2cc408b8a1b124e00145358b2915ce1c644bc8b2b07722f4c28f897b048a2bf457c848715360d041ee8a5d0a161e4c1608479008d0126626807a808f0f9405a4041966225e41ab8419085100de0178005166225e41ab8b25083210a201acb2b000a00dc01a802f14d62ca40404037805e0014598897906ae2c9420c8428806b00d4593802f166200144bc83570dfe29140198a9f115e10a4592851f006d00d60178005166225e40258b2916560d5c37f8a45048a22bc596842907562c945e884cb15da01e2019cb31148a0c92017c06d000a2cc4017898d1de23acc6ea8b2b197e152c5968e75080e00cc7998017006a3d7c0208b271a8e076c2df861b1cbe0b8436084310c2201bc59386111cea2cac5968407197e152c6a381db0b7e186c72f82e10d8210c41bd80050112289c5168b271026249c598898d1602229421f87df008e195c5708adb0dca104402440898d7e08f45e68bc905a23aec61884a50aaa07dc6ad406f93ca25c402386bf047a2f345e482d11d7630c4252855503ee356a023c9e104dd01060198b2b0e3900d6596800b00d900ce0178b2d00da3bc47598dd51e86) (ReplayFast.packedGroup 6 0x2ebc3008e750ef600d4347801315460ad431d8e5f0ffd012e4c08ae70d9e2ca415b4047977a2caa019cb2700122c9459680d516622cac0238ae7130200ca023cbbd165500ce1d68813164a141c005851d07222ca445287e70b9e1c6c0378b6d034a165c02c851a801300145988dd51656094401f8b2d001200cc3718d5b1a8e07b459386110eda260472f8357080e3b1c7788437009629147a18f33081a39d4360804f158e1c3c594876f056e08f46698bcd00ea011c3ff868f0c76015a027c98106ae01e4593404b964e26041ab832500f100ce5de8b2a80273d0c206804e80132cac59683ad00662cac1bd84e90b962cb4598800900962a1c00580131651012e01f8b2d1656172c274837b00120eb4598804b00162cb2025cb29114a250428e83910026294453f8243072a25543288421013a098c26383a50fce2d82019c0fd164d004e09888a509d232b454081c7098e02540e840098f32206a003c377143611d2002cb2d0dc600fc5988005131a2ca445288450f4e001c66a80411d66012c79985f51b5210345958b2d080e3d0c6ea82511ab62c9c6a3861103da1db42e281ef047a00245938813166229445278b2b0b9629dc1e181910ced00260348baf0c02397c77882a1006639d43ff4007965222943e38941131e231c03b4005965a1b8c2068b2b06f62cb42038b31131a37541288ef1007e2c9c4098081000a00fc5988b2b04a237545968407081a020403d8253114a22b44578ac7000e1d0412181a9011d001e4c687e513922792002c03d1cea1b040038b27011600243af898d007a2c9c409862915c20e0449387490f1e285c00281f0800f33540448741149e294404b8007108a2c0432c8ae1124e27846268a7504de0a2c504816900261b943c1834d0d0e16ea04bcdd5007e2cac596840716620944048807a80672f240194091838200ec3e8808f867602140e080b109de05da03dcb2710261f8c7998d5b1a8e07b4308876d0b8a3d0c4c68ef1164a334c5f4802f047a023c592875f115a01ea047ce7501c202245278a510f8e213c3c487251cbe3acc5e68bc900661ffc03a873b1089022659386111ab6351c0f6876d0b8a2fa4017823d10261f8c7998f43087e0d5472f80751d662f343ff8737006502060058b2c80fb1184156400f80aa003a03dc98b164a28bc3a48c5113ea1e0c10840798e9226fc0f040759b562ca4034848e80cf19e4039405980b22c92028cbe900cd00ce0198c5500a101ce4fb8c9880a305cc028405780ae013a038c51d0a0e0e442f58b6d05da2e9a037c5eb0b9101b62f58391169901ae58e8b2480b3050402c898680d3096c6ad8b271a8e18445f48c4080972cc44c6804a80a7014c2e240678c72123c34e85d4806b3b1c21b8035080e011a01dc33b007500d673980351cbe1ffa028c68f1546013e5f386b5009e01443ad4065965a179c20183fa806710dc019405f8e92092c614405d8c721d5a02bc2b51545014e12d816f0c7d01467ab87ca809f3d7c30540498c321a92023cc790d8900d630c86c480671864363402f98c21762014c5c1166100265198008802f0ec45954013964e204c40886e510e2218c322819118bd001e5548626800b1fbc3fa4001800a004c0148b25000e005c0008ab716621d544c68a2f082e285c50f8b2b136e2ca401780050002004c3aa8029164a2cc4517898d0df100be13f88d915fa2be45938319165a29144128655006e0914134803305e100a60038017166229140028013131a00d413f8afd00022adc5948679005e2cb417d8755046e2cac412803702ea2a641788aa7169e199454b8029000220940038017166229140098005131a1d5411b82fb005e00d413f8afd006e0bc455b8b290cf22cac5948245165a19942f58cf5012d00a6593891d0ef2091420880290b7609c45a8859d19821a040818ab90646013c3f889bb03ce2b1c2d985b9035607f40e94037904a1e6c61040358002001c00b8b31148a001445e88bb158e2adc5948b2b104a00d40008b2b000a2cb40038017156e2ca402b4035964e026c65840338cca1242017cb3115ae2be43114013800e005c5988001002600d45938b2b000a2914301802f00662ca464f83a70bf6335c2af8245131a330433d80ad04fe22ec56340359656001c0028001002e180c017803316522cb464f855f19960c8c034817c80672cc44c688f8805f2cc40038017148a00040028b250e8e24f40948033165600140008007002e2cb45928b31156e2ca43a38ccb005e2cac0028001000e005c5968825166229143018ab71652332c4ee87a500a100be4c68a2f005e1bfc4ce877280672c9c48e88d904161fdc45e803480272cb40198b2900262caa01acac700ca26fc0d34033800e005c00080051662263447c402f89b2228420f4007805e2ca459880070002246c455800516561cd44968825164a0c141bd8033131a1d543808b2d007a08dc19d82fd127e24c4033806b164e1ee4029874114a201245958001166200140198b2d080e39d472f8cbf0a9601ac32f85bf0c3600bc35f86bd0d8222ac0038735125a2c9466a891b104a1c0449f898d007a1d5411b893100a61d0401a8bcd18f2294459387b904ba1b9c22882fd16520cec778840d060a3ccc7a185b5021e174c7af805f008e2b1c75987a1036202cc73e813f0696399c06380371ab6))) (q (q (ReplayFast.packedGroup 6 0x2914595801304a609341278ccd051e00341af81a9111a00941ca4013965613a45228009164a0354002831b0132000c4c28659199a150c31188b9116e27b408f842d0d72147c59383011372062402782308023063432a83130186094c00887410ace2caa008c52516860a5c5954009800a0c6c04c8003128200445228b2b00262914002831b0132000c1298245199a0a3c0068997133206a40f280090729004e4c28659199a150c45c88b713da047c40d86b90a3e01145938487031207ea008c941000a0c6c04c801f0036000c0c686550626030c13c8253048a093c169864f0c92200c3918ac70022189428f8395090e06a41cd40118caa1d041218cdd194d002600188030012308a006c099130a1f3c5a18525051100260c883ce8007000c0008005063600fc00e8b2d17de0264004872d165613a425a87cf130a00dc1bd842b008d0026026800080070044006800300022cac5568048800700040138011001a006401d8dd5000a365401f8ef1003a2c0459683911cea2cac72f8051080e124c2748bbd07c61c5c0248b41090e351c4098cf1002614440018008804f000400e8bef009a268c0138001000a014c127808d059e2c9c02b803b0002001418d827b032200745f7812700bd015e0008bbd1655014e0008005063600fc02980010131014e02084b480a32cac72f840701ae1b02026c981177a2caa023c8fd0c19009e000803f164a009a020c7cf0b5e05da013c0050636026423080370ed100660008027007e2cb415d8b2700322ef459540198caa00ec00e8b01165a00045f7867b1682260430f89a7134a0104596801903a22caa020c071164a06ec3288b2b158e02bc0c88126804f2cb401f867b0d321a4c5c685b50b8633140378001165a17ac002831b0722026401b853d0986011c18f804d004e13dc1278bdb00821652023c001000a026418d803706a22cac2d484e908561412020c0c50bfd000e66980031ab61844028403f8002010401d8973007e06ec0008b2b14362ef201fc01d007e2cb45928b2b075e0ea42db807c807f00741198001177a2caa01dc67b160210945958b2d00020be41c884fd170e132401d8005177a122c0598047003a2bfc57d8bef1302187c4d18adf16562cb41b4804b164a250459584df165a0eac0718c830d361a5427e839100ca204c01f8813165a0eac59283910bc2077c0d2887f082228a41f3403f830a01fc1d08005031a0c6c04c8655007e141201dcb2d070a00ea025cb2710660b3c024c31b164e27c40b240479602011c33d8b2b193e1d8a023c67b16022cb41c88047009217ac66283bf0a222aca024c67b16022cb41c8804700a6012c024405380b219ec5808b2d0722011c27e801d00022fbc1aa89811346063421280530a461d0c3e980550a220d942fb8b2b0552015c069405980022ef459540578d2a0bd416a848880a7224452a826d111e1e92025cb2d019600041c885110bf620bc2ba8b268093166459680010cf61d0c3f6866f032a20bc0bb8017164d011e21e86da803b000404c8001165a1d0433d801d000a16643f680b7031a0c6c13c8654803b2cb400e842706d22caa00ec01d008e2afc00080050caa02644b9804b063600dc59685ad009206ec5818b2a809710945db8a15037501264b985ad099e06ea023c001000a0c6c04c8037003a294425a8049000200740d4824317de1c8c0238b2a80931f3c0bb832903562c9c1218ac7137d011e33e8bbc803b0004002831b003a2c0459683910cf62c942838ba70132118401b80a7008e0d7c5954047965a141c28d8b2a8047020c01582648043035407c401d96562cb41ff8021004600741c4404193022ef4595403f823209e201dc68b19260662004cf33179a3b1c00440139b2a356c1358d4703da2c9c308876d027608f41ef8012806f093460440139b2a05bc06c825b0276356c5938d470c222fa402e40098ffe18ec024868f0012004a012c6bb164d002655182b4800b00140048b2b165a0eac2ed837b0e790026002804716622cac0128009164a014c01d8b2d114a2aec33d82f705f2132c1aa88510e821d8c22d8086801300fc593805300762cb40028047166200944528abb0cf60be43518b31114a204c26589810e1e0d543458357158e1d0400484c918010096595800500762ca433c8b2d004a13f41c883ab164e204c029804716621a8c265898117321a2c1ab80b304ae2b1c01b874112f60b04679403b80a6001459584df01c601045948b2d075619e4575804b164a16441dd803b067602c43e882590e9a05dc191866d02121cfa025c053166225e41ab804a80a72ef4595404f86de27c2025c4190851011e596800501c62cac37a402596520e440128b24807b25145c5403793ee2cac1d582f900e60e842fd889700fd00d626f83b5005d00ce1df82e2805f1a8c3b88704800b2cb43718005109a2cac598800511562c9c3b08b2516522cb41dd8775005e0adc01e80330e8229243148afd15c21d5411b803709f2055a019c005164e2cc43b08b2516562cb45948090805f17ac1d6851d0b960dec0a18066801329c45288a4f10262504387800910ae1bc441d887880131c3c16c4005965a1b8c0238b310066375401f800919aa2cac5968b25000a3bc4128825b080e2c9c6ad8d4717d2014c308802f047a012c5228f33056e2ca46d485f500d2) (ReplayFast.packedGroup 5 0x16640c680770006188431286590e82159c595400b96522d040c680770006015c0328b2b0c421d0400540098022002403b8b2900062d0403480570e822cac310818d0017166432c8566801300445948015165a2c9c00b8b2b001200040088599165a0eac006818d0a06035403b8b290d46003c2f5851d00320174005803d0ace2bd40d586590c9a0cd41a286cf11c631bc1b3805b1021005e5a08b28802b00040088015165a15d40c480771652000c010862104a60d8c0128001000a0c6c595801709be010c00683ab02ee05c439f4025800203541a2869b0f3d00860008011002a2cb42ba8659004e005c0bb4015849a071405c401180020c6c00a8b2b013213a432a8011004200e402084608023000459584e900222ca403b837b165a009447e8655013200540178b2710260c6c191812d0992240c2fd804100ce06ac030402580020c6c04c8037165a2cac230835e802b00545958024805f000459686e2801b000432985d7001900960008b2d0a0e0c6c04c84e9006e0d7c25a8177007201546278024802300bc035806d00be0042036c0011656017406a831b061a0d1459683ad0b9601c40008b2b00ba035418d830d068a2cb41d684ed00de01b2038c07300da01be0008005063601ba017c00116560ed426f86a300e200bc09987ce805f000402e802f040501c65958071165901de023806a80eb1bc4385407380021a4c32981b880e300040ec80d2800f001c598406d80da2cb2037c32305aa2faa035c001165613a41bd86cc80cb25bc032806080d3000c4b78057140629d4032c12102360192033ca910ae231fc2b9404b95d6012a02ec067164e0014000831b00ba2cb459580011652026432a837b09d209140318085006e03dc016835f11fa0e22033cb2d00021b8a01ac005006900a6001802880830014020406580061542010c31b004101860018060801300040048b30801b1a540064037800a00da031c093000b0014000406181d62cc2001c0031661017e2508b3080bb2ab4598405984962cc202bc9ed1661014e2c68b3080a3293c598404f916e2cc2026c8b91661011e4c08b30807f2944598403b8caa0dec38484da806b06ac39185ab0081009e0008005049e0b3a012c0d102b5007e000831b00370004414881302c9006600f801b06e20562005c01900162ca401288b51661009601287491649009600c8253040600d4595400b80162cb200cc019004a2ca200cc01900062cc2012c7550e9201aa00eca6f166100665988a050c4a29445278c4c80270184031811480232cc412982450a4a000c594400d89c206e2004c00506360264001801100122c94002831b0006)) (q (ReplayFast.packedGroup 4 0xc002806b008e0c6c04c8037000e0914042842b02ee0dcc0058047000e1b44004400b801612e42298031092e23b45f6400b8002000c5928005048a1c2432a809908e20d44307803080131d244fd400780060004002824506361c2432a8063165a25cc59584e906f600b447e83888007002450d8007164a01dc00181bb00122ca402c8060801300045de8b2a80072cac0008003165200240038b2500d606a401440039652000c03b80090c4219640028aeb00960004594800300ee0024312803f000e2c94028884f0c42196418d803500ea0072004c001165a0024594836304a6038c18d8b2b09be00341d58aeb0722002c34d85f70ce60c24641846700461612005c001013200045958b2d000a0c6c12985ff05aa240c0bb803680130004129831b000a02342ff843d16520134027800901c6001c5928b2d09fa0e4459584df001a0eac00d8ac719061a6c16a83fb0e7e17ec0228a8d00a2215a004cb2d00020024071803309be2caa004c05d00021a8c0048ca904ce2caa004cb2d1656076435180cc800f01ac594800f009a002403b80111682002c129804f1656005432c80070d9d00560008005031a0c6c2cc8985133e02343a085230a4214740bb8049003e06a454a83f902f217ec2b1837d00a60e4c596835f0a21003e0088b291682) (ReplayFast.packedGroup 2 0x2011c03540018002000c02e806b0cf20024001800100d60c6c04c8037010a001c436800516560d7c5964005896a130c0bb800b000600040028099048a0c6c5958903002600ea005c007143606ea004cb2508e60354058833b12ae00240158001008e001c41b8a1b0842131450840098002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000840080050000000800020000000000400a000a000000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000840080050000000800020000000000400a000a000000820000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000840080050000000800020000000000400a000a000000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 85, 87, 101, 103, 114, 157, 175, 204, 206, 219, 230, 235, 250] 0x4000840080050000000800020000000000400a000a000000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j7.mp hpred)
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
