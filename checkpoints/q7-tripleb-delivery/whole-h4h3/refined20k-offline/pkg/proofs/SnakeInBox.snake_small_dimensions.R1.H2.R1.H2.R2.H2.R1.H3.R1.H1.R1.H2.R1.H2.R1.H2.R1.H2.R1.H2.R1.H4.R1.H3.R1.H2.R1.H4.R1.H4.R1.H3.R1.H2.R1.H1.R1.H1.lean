import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x15deb4566)) (leaf 0x1762b45588b)) (.fork (leaf 0x1aa1d42a815) (leaf 0x420740c815))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e636c698c3)) (.fork (leaf 0x1e61dc39853) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1aa324628c3)) (.fork (leaf 0xea19431825) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1d638c5586b)) (.fork (leaf 0x16a2644a893) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1568fc)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1021f43d875) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1d61b435863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x144681286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x16f6d729e)) (leaf 0x1e62dc598a3)) (.fork (leaf 0xc21642b855) (leaf 0xda19426845))) (.fork (.fork (leaf 0x820c416811) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xee1cc33837) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d6334658c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0xd259d338))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x13e2744d893) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xbe15c2781f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ca38c628a5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e2344678cd)) (.fork (leaf 0xe21bc3382f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x2023e478881)) (.fork (leaf 0x15629451883) (leaf 0x14ee9628c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 49 5 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(pinD h 61 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 54 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1656c3584)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0x1ae17c2b853) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf21d439855) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ce33c648c7)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16e27c4c897) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1e63ac728e3)) (.fork (leaf 0x14622c41803) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be33c6388f)) (.fork (leaf 0xe21b435865) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17a6ed2a4)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0xf61742d84b) (leaf 0xd219c32863))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ba36c6685d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ba344668c5)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe61ac32863) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ce31c53867)) (.fork (leaf 0x19e27c4888f) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1a233448851)) (.fork (leaf 0x1021c43786d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x10f1a5) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 51 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 57 6 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x161ebc296)) (leaf 0x17a2b45582d)) (.fork (leaf 0xbe1642b847) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1be35c69857)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ca354668c5)) (.fork (leaf 0xea1a432825) (leaf 0xc758723e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x2b3)) (leaf 0x1822e45b899)) (.fork (leaf 0xfa1742d84d) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x116a2b)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1a233c6384f)) (.fork (leaf 0xf61ac3184b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1be2844f81f) (leaf 0x146685508)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x151872)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0x1b21642b819) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1d633c6588b)) (.fork (leaf 0x1ce1dc33827) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x17a2d45689d)) (.fork (leaf 0x1021842c821) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ca31452865)) (.fork (leaf 0x19a2b44e88d) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1e234467891)) (.fork (leaf 0xfe1bc3384f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xb615429843) (leaf 0x5b036)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15269d28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 50 6 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(start h 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 56 0 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1696cb594)) (leaf 0x1762d459893)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ba36c6985b)) (.fork (leaf 0xf21dc39857) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1a232462889)) (.fork (leaf 0xde1a433827) (leaf 0xced96242))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x10e1ed)) (.fork (leaf 0x10d197) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x17e2ec5589b)) (.fork (leaf 0xc217c2781f) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1e639c718c3)) (.fork (leaf 0x19226444809) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfa1b43284d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xc214427849) (leaf 0x110a1f)) (.fork (leaf 0x1422744c821) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1816fb2a8)) (leaf 0x17e2dc4b837)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1151dd)) (.fork (leaf 0xfe1ec3583b) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1da3346288d)) (.fork (leaf 0xf21a433849) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x13a2544681d) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x2023045e8b9)) (.fork (leaf 0xe619c31843) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1d239c54869)) (.fork (leaf 0x16224447889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1b635469853)) (.fork (leaf 0x1e61dc3a873) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x19222424809)) (.fork (leaf 0x15229c52889) (leaf 0x159eac556)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(prev h 52 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 59 6 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x15eeb656a)) (leaf 0x1d62ec5588b)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ba35462895)) (.fork (leaf 0x1e61ec39833) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ca354628c3)) (.fork (leaf 0xea1b434865) (leaf 0x11f80e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16a25449815) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1578fe)) (leaf 0x1722dc5a899)) (.fork (leaf 0xc21742d81d) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1021f43a85d) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1a233c6588f)) (.fork (leaf 0xf61bc3584b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1be2844f897) (leaf 0x145683504)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1508f0)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0x1b21642b855) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfe1dc2b837) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b633c658c3)) (.fork (leaf 0x1ce19c31827) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023c4768d1)) (.fork (leaf 0x1762744d893) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1021842f851) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ea3b472865)) (.fork (leaf 0x19a2744688b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e2344678c9)) (.fork (leaf 0xde1ac3382f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xae15429843) (leaf 0x87)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15069928c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 49 7 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1686c929a)) (leaf 0x16e2d459893)) (.fork (leaf 0x1ae15c29817) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1b235c4c859)) (.fork (leaf 0xf21d432855) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ce35c638c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x121892))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f22e45a839)) (.fork (leaf 0xc217c2d84f) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1e6394718a3)) (.fork (leaf 0x18628c41803) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1de37c6784f)) (.fork (leaf 0xfa1b43582d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1101f7)) (.fork (leaf 0x1822844f89d) (leaf 0x14585a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17def42a6)) (leaf 0x1ee2e45b837)) (.fork (leaf 0x1b617c2d853) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1fa3746a89d)) (.fork (leaf 0xfa1ec3583b) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ba3446684d)) (.fork (leaf 0xd219c32829) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ba2744d895) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xe619431823) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1d239c728c9)) (.fork (leaf 0x11018f) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ae35469893)) (.fork (leaf 0x1021c434851) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 52 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 58 6 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x14c868)) (leaf 0x15a2944682d)) (.fork (leaf 0xee1642b817) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1be35c4b857)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x19e324638c3)) (.fork (leaf 0xea1b432845) (leaf 0x120810))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1da3ac728cd)) (.fork (leaf 0x10e195) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x2bb)) (leaf 0x1722dc4c839)) (.fork (leaf 0xc21742a84d) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1d639c728e3)) (.fork (leaf 0x2022043f879) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1de3446788f)) (.fork (leaf 0x1d61ec3584b) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1776e72a2)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0x1b21642a849) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1021e43a839) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1d636c6584b)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1e638c69873)) (.fork (leaf 0x17627c4d88b) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1fa2f45689d)) (.fork (leaf 0xe619c32863) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x10e18d) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1e2344668c9)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xe615429813) (leaf 0x610a212422843084)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1546a128e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(start h 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(inc h 56 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x16c6d129c)) (leaf 0x1e62d459893)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1be36c4d85b)) (.fork (leaf 0xfe1dc39867) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b633c668cb)) (.fork (leaf 0xd219c23827) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1422644a889) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1762cc4d83b)) (.fork (leaf 0xfe17c2d84f) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e63ac71863)) (.fork (leaf 0x15623445883) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfa1b42682d) (leaf 0x129822))) (.fork (.fork (leaf 0xc214426849) (leaf 0x2023fc778bf)) (.fork (leaf 0x1c22844e821) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x184f022aa)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1b61ec2d853) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1c237c6789f)) (.fork (leaf 0xf61cc2d83b) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1da3344684d)) (.fork (leaf 0xe21a432849) (leaf 0x12681c))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1a631c61883)) (.fork (leaf 0xe61ac31823) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1de3ac6586b)) (.fork (leaf 0x340580a012223846010) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xea1cc31833) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xda1341680d)) (.fork (leaf 0x1d22e454889) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 53 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(inc h 60 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x15e6b5568)) (leaf 0x1d62b45588b)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ea354698c5)) (.fork (leaf 0x1e61ec39863) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1aa334628c3)) (.fork (leaf 0xca18c22825) (leaf 0xc4581300))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1aa2744a893) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x188f0a2ac)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xc21742d855) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1021f43d85d) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d61b43582b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ea3545a875)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x144e82502)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1706d929e)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xf21642b855) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xee1cc2b837) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b63346588b)) (.fork (leaf 0x1ce1dc33863) (leaf 0x123816))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023c4778ed)) (.fork (leaf 0x17627c4e89b) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1be17c2b81f) (leaf 0x11a804))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ca38c52865)) (.fork (leaf 0x19a2444688b) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1a233c66851)) (.fork (leaf 0xfe1bc35867) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x85)) (.fork (leaf 0x15629c51883) (leaf 0x14f69752c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 49 6 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 61 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 54 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x165ec4586)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xee15c29817) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1d439855) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1ce33c638c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1da3ac5686d)) (.fork (leaf 0x16e27c4b893) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1f22e45a899)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1d6394718a3)) (.fork (leaf 0x14624c41803) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1de33c6388f)) (.fork (leaf 0xda1ac3284d) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ee35c5b877)) (.fork (leaf 0x14227c4e899) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x153876)) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1c23746689d)) (.fork (leaf 0xfa1ec3985b) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1da374688cd)) (.fork (leaf 0xf21a433865) (leaf 0x12589a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1422744d88d) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xd619431823) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1e23a4738e5)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021c437851) (leaf 0x12c828))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x12620c09803)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(prev h 51 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1626bd296)) (leaf 0x1da2c45682d)) (.fork (leaf 0xb215c23817) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ae34c4b857)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x10f1c5)) (.fork (leaf 0xd219422825) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1aa2d44a815) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x2b7)) (leaf 0x1722dc54839)) (.fork (leaf 0xfa1742d81d) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x2023846f8a1)) (.fork (leaf 0x1021fc3783f) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1be3446788f)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13e25c4781f) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x176ee62a2)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xc21642a819) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1021e43a869) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1d636c658c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x124818))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x17627c4d893) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1de39c71867)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1a233c48851)) (.fork (leaf 0xde19c2782f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xb615429813) (leaf 0x79072)) (.fork (leaf 0x16a29451825) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 50 7 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(start h 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 56 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [81, 90, 18] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x14e8ec)) (leaf 0x1762d459833)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1be36c6989b)) (.fork (leaf 0xf21dc33857) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1b234464889)) (.fork (leaf 0xee1a433827) (leaf 0x122814))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1e23bc758e7)) (.fork (leaf 0x13225c4a889) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xfe17c2d857) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x11e23445883) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xda1942682d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14227448821) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x15587a)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xf616c2984b) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf61cc3585b) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1da3746688d)) (.fork (leaf 0x1d21a433849) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1c61cc33863) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1de3ac718ab)) (.fork (leaf 0x14224446889) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e635469893)) (.fork (leaf 0xf61d439833) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xb215422815) (leaf 0xba1340e80d)) (.fork (leaf 0x1722a453889) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1616bb296)) (leaf 0x15a2ac5288d)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61cc31833) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ca1b434865) (leaf 0xc658523e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1aa2744c895) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x18c7112ae)) (leaf 0x1722dc5a839)) (.fork (leaf 0xfa1742d855) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021f43685d) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1de344678c7)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1be2fc5089f) (leaf 0x145e84506)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1736df2a0)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xf21642b849) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1ee1dc33857) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1d636c678cb)) (.fork (leaf 0x1ce1bc33847) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1762744d88b) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1021842e821) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1da39452865)) (.fork (leaf 0x19a2744888d) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1c234467891)) (.fork (leaf 0xfe1bc3582f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xae15429813) (leaf 0x5702e)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 50 5 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 31] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 62 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 55 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x168eca592)) (leaf 0x16e2d459833)) (.fork (leaf 0x1ae17c2b847) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1be3746d85b)) (.fork (leaf 0x1ea1d432855) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x19231c62889)) (.fork (leaf 0xee1bc34867) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x17a2ec5583b)) (.fork (leaf 0xc217c2b84f) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1d639c718c3)) (.fork (leaf 0x15224444809) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1de33c4784f)) (.fork (leaf 0xe21b43284d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14227c4e821) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x154878)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xbe16c2581b) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfe1ec3985b) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1da3446684d)) (.fork (leaf 0xe21a433849) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x17a2744d81d) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x2023045f8b9)) (.fork (leaf 0xd619c31843) (leaf 0x11d88a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1d239c72869)) (.fork (leaf 0x12223c46889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1322240c809)) (.fork (leaf 0x10d1a7) (leaf 0x1596ab292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(prev h 52 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 45 [47, 37, 13] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x164ec2298)) (leaf 0x17a2b44682d)) (.fork (leaf 0x1ae1642b817) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee35c63857)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ca1d432825) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16e2644b893) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x2bf)) (leaf 0x1822e45a899)) (.fork (leaf 0xfa1742a84d) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ce394718c3)) (.fork (leaf 0x20220438861) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1de33c6588f)) (.fork (leaf 0x1d61ac2582b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x152874)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1b617c2e85b) (leaf 0x1b23542c855))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021e434839) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ba3346584d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1822fc5d89f)) (.fork (leaf 0xce19431823) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee39c638a7)) (.fork (leaf 0x13e2444788b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1c234466891)) (.fork (leaf 0x10716f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x640a813024043084)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x1488e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 51 5 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(start h 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(pinD h 57 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x14f86e)) (leaf 0x1762dc59893)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x20230440841))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1b634c6585b)) (.fork (leaf 0xfe1dc39837) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x19e3346588b)) (.fork (leaf 0xee1bc33863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1722844c889) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xfe17c2d81f) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1da39471865)) (.fork (leaf 0x15623c45883) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1a233c668c9)) (.fork (leaf 0xe21bc3582f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x10e1a1) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x185703604)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf21a432829) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xda19431845) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1d638c658ab)) (.fork (leaf 0x1a626c49883) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e61d439833) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762b4558a3) (leaf 0x15d6b3564)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(prev h 60 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x15e6b5294)) (leaf 0x1d62ec568ab)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1e636c69893)) (.fork (leaf 0x1e61dc39833) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ca1d432863) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1d632c5586b)) (.fork (leaf 0x16a2744a893) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1887092ac)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1be36c6789f)) (.fork (leaf 0x1021f43d86d) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d61ec3686b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x144e82286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x16fed829e)) (leaf 0x1e62dc59893)) (.fork (leaf 0xb215c2a849) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1ee1dc39867) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1d636c668cb)) (.fork (leaf 0xee19c31827) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1de39c6786f)) (.fork (leaf 0x13e2744d88b) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xfe17c2b81f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ca38c62865)) (.fork (leaf 0x15a2444688b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1a233c66891)) (.fork (leaf 0xe21bc2782f) (leaf 0xeadce252))) (.fork (.fork (leaf 0xe214426811) (leaf 0x5)) (.fork (leaf 0x1c629451883) (leaf 0x14f69728c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 49 6 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 61 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 54 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x165ec4298)) (leaf 0x1622b454831)) (.fork (leaf 0xae14c23817) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1b235c6a899)) (.fork (leaf 0xfa1d439865) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ae33c638c3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1722d454839)) (.fork (leaf 0xfa1742a81d) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1d6394718c3)) (.fork (leaf 0x18622c41803) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1be33c6384f)) (.fork (leaf 0xfa1b435865) (leaf 0x128820))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17aeee2a4)) (leaf 0x1722dc53897)) (.fork (leaf 0x1b61742d84b) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1fa3746d89d)) (.fork (leaf 0xfa1ec3986b) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1da344668c5)) (.fork (leaf 0xe21a433865) (leaf 0x12581a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1422744d895) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xd619431843) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x19e27c4788b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021c437869) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x11620c05803)) (.fork (leaf 0x16e2a4538a3) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 51 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 57 7 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x161ebc576)) (leaf 0x15a2ac4682d)) (.fork (leaf 0xee17c2c857) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1ee35c69857)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0x1ca1d434865) (leaf 0xc758730c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1e23b4758cd)) (.fork (leaf 0x16a2744a815) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x2b5)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xba16c2681d) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x2023846f8dd)) (.fork (leaf 0x1021fc3d85f) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1de37c688cf)) (.fork (leaf 0x1d61ec35863) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x17e27c4b88f) (leaf 0x144858)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1518f2)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0xc21642a849) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1c23746d89d)) (.fork (leaf 0x1021e43b839) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1d633c6584b)) (.fork (leaf 0x1ce19c23827) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1b62744d81b) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x10218428821) (leaf 0x11b806))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1de39c718a7)) (.fork (leaf 0x19a2744680d) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1e234467851)) (.fork (leaf 0xfe1bc3382f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x6604c)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x152e9e28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 50 6 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(start h 2 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 56 1 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x14e86c)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xf21dc39837) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1b232462889)) (.fork (leaf 0x1ce1bc34867) (leaf 0xcf597242))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1161ed)) (.fork (leaf 0x110197) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x17e2ec5583b)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1e639c718a3)) (.fork (leaf 0x1922a444809) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfa1b43282d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023f4768dd)) (.fork (leaf 0x1c22844e891) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x181efc2a8)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1b617c2d81b) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1da3346284d)) (.fork (leaf 0xf21a433829) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ba2744a81d) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x2023045c8a1)) (.fork (leaf 0xe619c31823) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1a224447889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1e6354698c3)) (.fork (leaf 0xf61d439853) (leaf 0x12d82a))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622a453889) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 59 7 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x14b8e6)) (leaf 0x17a2b4558a5)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ea35462855)) (.fork (leaf 0xe618c29833) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1aa334648c5)) (.fork (leaf 0xda1a432845) (leaf 0x11f88e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x16a2744c895) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x18bf102ae)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xba16c2a84d) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1be35c6789f)) (.fork (leaf 0x1021f43a83d) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be344678c7)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x17e2844f88f) (leaf 0x145e84286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x172ede2a0)) (leaf 0x1722d452895)) (.fork (leaf 0xc21642b849) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xee19c2b837) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1d633c658c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023c4688b1)) (.fork (leaf 0x1b62744d893) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1021842e851) (leaf 0xb5563234))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1da394628a5)) (.fork (leaf 0x19a2b44688b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1a233c64851)) (.fork (leaf 0xfe1bc3584f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x4e01c)) (.fork (leaf 0x15a2a4528a3) (leaf 0x150e9a28c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 50 1 (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 62 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 55 5 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x168eca29a)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xbe15c23817) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b235464859)) (.fork (leaf 0xfa1d432855) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xcd593242))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1da394668ad)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x17a2ec5589b)) (.fork (leaf 0xc217c2d81f) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x13224444809) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1be33c4784f)) (.fork (leaf 0xda1ac2682d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1c22844f89d) (leaf 0x14b68f28a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17e6f52a6)) (leaf 0x16e2cc4b837)) (.fork (leaf 0xf617c2d84b) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1fa3746689d)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1da3446688d)) (.fork (leaf 0x1d21a433865) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1161bf)) (.fork (leaf 0xe61ac33863) (leaf 0x11d80a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1d239c728a9)) (.fork (leaf 0x11518f) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021c434831) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xba15429845) (leaf 0x12222408809)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 52 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 58 7 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x14c8e8)) (leaf 0x1da2b45282d)) (.fork (leaf 0x1ae1dc2c857) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee35c63897)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ae324638c3)) (.fork (leaf 0xea1b432825) (leaf 0x120890))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1da3ac728ad)) (.fork (leaf 0x13e2644b893) (leaf 0x13e8cc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x2bd)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xc21742a81d) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1e639c728e3)) (.fork (leaf 0x2022043c871) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1de3446784f)) (.fork (leaf 0x1d61ec3582b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1be27c4b81f) (leaf 0x148689510)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1776e75cc)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xf21642a819) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1021e434859) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1da374668cb)) (.fork (leaf 0x398370680ce18823026) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xce19431843) (leaf 0xb956b236))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ee3bc73867)) (.fork (leaf 0x10f18d) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1a233464851)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x2402803004003004)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x148860)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(start h 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(prev h 56 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x16ced229c)) (leaf 0x1762dc598a3)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1b634c6589b)) (.fork (leaf 0xfe1dc39857) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d633c668cb)) (.fork (leaf 0x1ce1a433827) (leaf 0xd159b244))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1722644a889) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1762ac4d83b)) (.fork (leaf 0xbe16c2781f) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1d2394718c5)) (.fork (leaf 0x13623c45883) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe21bc3584f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1857032aa)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1b616c2981b) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xf61ac2d83b) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xf21a432849) (leaf 0x12689c))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1c634c61883)) (.fork (leaf 0xea1b432863) (leaf 0x11e88c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1de3ac5586b)) (.fork (leaf 0x16626c49883) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61d439863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 53 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(inc h 60 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x15eeb6294)) (leaf 0x1d62ec558a3)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1e61ec39853) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ca19431825) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x15787e)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xc21742d84d) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1be36c4f85f)) (.fork (leaf 0x1021f43d83d) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d61bc35863) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1f23dc798e7)) (.fork (leaf 0x17e2844f897) (leaf 0x145683286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x150870)) (leaf 0x1e62ec59893)) (.fork (leaf 0xb215c2a819) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfe1dc33857) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d63346588b)) (.fork (leaf 0x1ce19c31847) (leaf 0x123896))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023c4778d1)) (.fork (leaf 0x1b627c4e89b) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xfe17c2781f) (leaf 0xb4561234))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x15a2744688b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1c2344678c9)) (.fork (leaf 0xde1ac3384f) (leaf 0x12a824))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x7)) (.fork (leaf 0x1662ac51883) (leaf 0x14fe9828c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 49 7 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x14d86a)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x1ae1dc2b853) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1b235c64859)) (.fork (leaf 0xea1cc32855) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x19e31c61847)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x121812))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1722d44c839)) (.fork (leaf 0xc217c2d857) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1e6394718c3)) (.fork (leaf 0x18624c41803) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1de37c6788f)) (.fork (leaf 0xda1ac3282d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x14227c4e891) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1538f6)) (leaf 0x1ee2e45b897)) (.fork (leaf 0x1b61742d81b) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ba3546689d)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ba3446688d)) (.fork (leaf 0xd219c32849) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xe619431843) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f23a4738e5)) (.fork (leaf 0x10d18f) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021c437831) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1626bd578)) (leaf 0x1da2b45288d)) (.fork (leaf 0x1ae1642b847) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1151c5)) (.fork (leaf 0x1ca1a432825) (leaf 0xc8589310))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x2b9)) (leaf 0x1f22e45b899)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x2023846e8d1)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1be3446784f)) (.fork (leaf 0x1d61ac3182b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1be2fc4f897) (leaf 0x147e88288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x176ee65ca)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0xf21642a849) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1021e43a859) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1d636c6588b)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x124898))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1b627c4d893) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x17a2d44e83d)) (.fork (leaf 0xd619c32863) (leaf 0xb8569236))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ce38c63867)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1c2344668c9)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12b826))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2102202402803004)) (.fork (leaf 0x16a2b4548a5) (leaf 0x153ea028e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 50 7 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(start h 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(prev h 56 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x16bed029c)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1be36c6985b)) (.fork (leaf 0xf21dc2b837) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x19e334658c3)) (.fork (leaf 0x1ce1dc34867) (leaf 0x122894))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1422644b889) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1762cc5583b)) (.fork (leaf 0xbe16c2b81f) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x13623445883) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1da1b43284d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1822844e821) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1558fa)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1b616c2984b) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1c237c6d89f)) (.fork (leaf 0xf61cc3583b) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1da3746684d)) (.fork (leaf 0x1d21a433829) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1ba2744681d) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1c631461883)) (.fork (leaf 0xe61ac31843) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1a224446889) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61ec3a873) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x13a2340e80d)) (.fork (leaf 0x1722a452889) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 53 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1616bb574)) (leaf 0x15a2ac5282d)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1b235c69897)) (.fork (leaf 0x1e61cc29833) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ca354648c5)) (.fork (leaf 0xea1a432845) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x18ff1862e)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xba16c2a81d) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fe37c6789f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1a233c6388f)) (.fork (leaf 0x1d61bc3582b) (leaf 0x12789e))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17e2844f81f) (leaf 0x146685286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x173ee02a0)) (leaf 0x1ea2e45a895)) (.fork (leaf 0x1b21642b849) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1b633c6588b)) (.fork (leaf 0x1ce1bc33827) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1b62744d88b) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1822f45a89d)) (.fork (leaf 0x1021842c851) (leaf 0xb6565234))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea39462865)) (.fork (leaf 0x19a2b44888d) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1c234467851)) (.fork (leaf 0xde1ac2782f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x5a034)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1478de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 50 5 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 63 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 55 7 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1696cb29a)) (leaf 0x1762d4598a3)) (.fork (leaf 0xee15c23817) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1ba36c6989b)) (.fork (leaf 0xf21dc39867) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1b232463889)) (.fork (leaf 0xde1a433847) (leaf 0xce595242))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xc217c2b81f) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1d639c718a3)) (.fork (leaf 0x15226444809) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21b43282d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x10ea1b)) (.fork (leaf 0x1822844f821) (leaf 0x14be9051e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1548f8)) (leaf 0x17e2dc53837)) (.fork (leaf 0x1b617c2d84b) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0xfe1ec3983b) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1da374668c5)) (.fork (leaf 0xe21a433829) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ba2744a88d) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x2023045f8a1)) (.fork (leaf 0xd619c31823) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1d239c64869)) (.fork (leaf 0x14224447889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1b635469893)) (.fork (leaf 0xee1d439833) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xea15429815) (leaf 0x15222414809)) (.fork (leaf 0x1101a7) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 52 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1656c3298)) (leaf 0x1da2b44682d)) (.fork (leaf 0xbe15c29847) (leaf 0xda19416825))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee35c4b857)) (.fork (leaf 0xf21d439865) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ae33c648c7)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xca58d240))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ae2644b893) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x63e)) (leaf 0x1822e45a839)) (.fork (leaf 0xba1542681d) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ce394718a3)) (.fork (leaf 0x12622c41803) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x19e32c4784f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x17e27c4781f) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1528f4)) (leaf 0x17e2e45b8a7)) (.fork (leaf 0x1b61742d853) (leaf 0x20238440861))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1021e42c839) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x19a32c4684d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1c619c32863) (leaf 0xba56d236))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee39c63867)) (.fork (leaf 0x19e2444788b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e234466891)) (.fork (leaf 0x108a0f) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x10e1a5) (leaf 0x155ea4290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 51 6 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(finish h)⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x14f8ee)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xba15426845))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1b634c4d85b)) (.fork (leaf 0xee1cc33857) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b6334658c3)) (.fork (leaf 0xde19c31847) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1b22e44c889) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1822f45d8b5)) (.fork (leaf 0xfe17c2b84f) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ea394718c5)) (.fork (leaf 0x15626c45883) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c2344678cd)) (.fork (leaf 0xe21bc3384f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xc214426811) (leaf 0x2023fc60881)) (.fork (leaf 0x14e29451883) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x15687c)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1b616c2581b) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1be36c6b89f)) (.fork (leaf 0x10817b) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d61bc3686b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x19a324628c3)) (.fork (leaf 0x1ca1b432863) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1d638c6586b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61ec3b873) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xea15422815) (leaf 0xde13c1780f)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(pinD h 61 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1dec6408778868b149462185268687280c421874b0dfd0d062ad8c490ab90cfe4fc8a7b14950cf65008156867705c4330433985c60b0a195c61517a90c961aa834f02a90c4629085290102159c0af430f979a06442e481da85930d7c164430d82ce20dc3e787c886132f5441b830796ea2d72182c17b05fd0c0e0b387cf0ffe1f22180c2c3186e0af217fc4470886057a17ec21b17990be65ea8b69170e0bca17bc9b3193a26da17acb7516ee1012179cb6117a90bc65588ab302ad0bb64a98b3d135d0b56313861285a7136430e42d18efe2f2a167c6410c210b2e3c18bca85930d640aa42a9813e09d2150cb8516ea186214cc3e507c6055214ac3d507a20552148c3d907ae0552146c3a7075a057a143d08f213d07960f28edc84f3079476d427383ca3b62137c1e51dad09b60f28ed4823304646f8426b823237ba134c1191bd9099e08c8dea84cb04646f4419f833e378a131c19f1bc109860cf8dde84bf067c6ee425d833e376a0d1c1a31b89096e0d18dc284b3068c6e04247834636fa122c1a31b79090e0e88d5e848307446ae423f83a2356a11ec1d11ab108de0d08d3c834f069c6964213834e34aa001c0031a3d074e0018d1c833b343c0e9819d1a01083e0e98cfc841b2f14489420997921faa102cbc50fb9080e5e486e484032f1436a41f39486329452341f1814a07be260813683d727e453d8a4083d30f7c0aa41e782ca1c1c4f786fe83cb3b440008ed283b7085c5e641d9826e009c09e41d7956a2adc0ab403397a60dfc019838683ab0f242218325087506de69a8d37034b1c4c5e741a39b72059c6dd419f9bae37640c9c1931799066e6e38c211b9106666f98df5032f071c5e641199bca05ac6f340ef8232363a005c00b1b3e363c0ca800b039e07446cf80ef1a9e357c6b8800b1b42361c6bc41959ac6305c6b240ef9b1e35146058d468017075407781d11ac2073c6a981b71a86069c6998199032e066c0cf81a3032a002c84e909b1985002e0058cd0832b065466f41a3834633a20cfc19f19ed066e0cd8d06832f065c68b4199834a3492077c1d1039e06840d380031aea35dc6b18d651abe353c6a88d451a7e34b468f81d7033a066467f8d0119f633bc0778cec83af343c0918d0883ab362c6bc41d383a633ac0b18cec83a7066467741d19aaa05a46ab41cf834206dc6a041a1839e07440d0819d033234446898d0b19fe340467d8cef01da33b20e8c0031a41073e0d38d2e836f06dc00181a51a4506de0d38d30800734640018d1a834f349c0b28d28834b065c0d08d14832f066c0cb8d048337067c0cd8cf4833f068c0cf8ce68347068c0d2909b213233020d2c00b199d068e0ca8cdc8343065c0ce8d02832f066c0cb8cf28337067c0cd8ce4833f067c0d09099212e32fa0d0c00b1999067e0ca8cda833b065c0cc8cf0832f066c0cb8ce28337066c0ce9097212a32f20cec00b1995066e0ca8cd88333065c67081990336424c8488cb88337002c6634199832a33520cbc197033242548498cba8333002c664419799ae06565e38cd280172f0c6624009801231bc0054189801231b40054171801231ac005416f801231a4005416d8012317c0054007801230f40054005800a2fc4003416b800a2fbc0034169800a2fb40034003800a2fac003400180022fa4001416780022f9c001416580022f94001416380022f8c001416197922f145ee415f978e2f0c5ed4157978a2f245ec415597862f1c5eb414d80162f04004414b9776002a0a4cbb90015051e5db800a828b2eac00541439696002a09acb49001504c649a8006825724c40034125925e001a08fc8f300150476477800a82371fdc00341118fea001a087c7f1000d04363e3800282171f1400141098f82000a083c7bf0005041639e800682071cdc00341018df6000a07fc6f5000d03f6379800681f71bbc00340f98dda001a07bc6bf000503d635e800281e71aec00140f18d72000a077c6b7000503b635a800281d7001c358800481d3001c357800481cf000c354800081cb000c353800081a7000c352800081a3000c3518000819f000c3508000819b000c34f800081971a2c00440c98cba0022063c6590011031632a8008818717ac00440c18bc6002205fc4d1001102ee264800881730d2c00240b78692001205ac347000902ce1a1800481630cfc00240af867a0012056c33b000902ae184800081530c1c00040978602000204ac2ff0001024617c8008811f0bdc004408d85ea0022044c1a7000902160d280048107068c00240818342001203fc19f000901f60ce800480f7066c00240798332001203bc197000901d60ca800480e705b4000407182d60002037c169000101b60b3800080d702ec002406981720012033c0b70009019605a800480c702cc00240618162001202fc0af00090176056800480b702ac002404d81520012024c0830001011e0408000808b01ec000404180ee000201fc075000100ee0388004807301bc002403580da0012019c06b000900c60348004805b019c002402b80ca0012014c0630009009e0308004804b017c002402380560002010c0250001007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d00560028019000d004e00080170005004600080130005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x5e40b944d196e613421bdcbd50796189c1bd8c370c3517961bd8bd48bc7058c22a408782ca028c04343f18ad20fc2185c001062a136c185438d82ce06fc0c68172871305941c4434382ca0d0a004c0090719178617488e88bbf2f545b98aa716b9177621c8c490875079e3af883103cd176e21e8c09086d172e5218c85149517165e7885b18f621620d4c16b0ad2061c112817b035116fe5ea861b186e185205ec169017916ee30c8bd48b6f18445ea45a98c362f522d1c87f17a1168642b8bce8b3b21545e7459b90b62f3a2cbc87d17a1165643c8bd08b23000447e418983121a3a2c7c77b179516363bc8bca8413064c104458780020c2a2c2c0a717921cb22c1c16702e516060b2808686ff0dfc5e9457f82c600ba10ec21d17990df61be8bd2869b00141a6421984322f3217dc1670f9109ee13d8bd084ef09dc5e84007800e0bea13ec27d17a10e1e1c38bd2870b0e145e9457d87022f4a2bdc189176915ce5b08bd48ae300245de456f96b62f522b6c853179d157e5b18bd48a4f2d7c5ea425996ba2f5211fc61317a9069e0b286fe821f002434b410782fa043c0838204832b09645e581951b5a35e46d18da51b5e1eb46c78d931afe069c6b180df1ac90656293823f1b1e35e46bf8195034d0dae52c875103e50d961b2836b02a9156e06d80d702a915665e588c30e220b422a7cbcd0382062c0ed4547979a061411282208a870bac0288136881f0f1c17f840e8a7b13940aa4537801219c434b44c98992343211fc23f1b2d0dc61b890628a6b0dc48304527847e36620dbc1b71a7112262448d488a3b2f4405282eb04e9146e5e7888910ad146659b8b0d026a26d228acb15163e0d521d7cf43075e3d12289ce7b111a39f2287cbcf17c2134c44588568a1b3e4c5128f948a1707640af4509800a057a283ceb705d23ad2282ce891d1639ec73e8e6f1872399a1c1c87717a101be1c18bd280db01bc03681da8a070c7c202450197a2192c04e827489ff2f4413e82750aba017420844fd9636117a27dc2ff09ed13e653a8a4089ef0f1c245840c89bf2f3c5ea8b5f10c2215a26ac0dd0cf20b1210fc21f1799134e5b78b6917c113465bb831f0a41133e5ea835517c22da45af42cf859e2f52266c31b0ace1492265cbd1014a108e325827484831ffc4028156846f2ebc36c41d184ae09540aa41cf900e20240ab41a38baa108a0d0c1630d81067e5e7885b1912215a0cdc9ef13d6055a0a0c13b1812050208cc44508822f7a077ca4519522902005c19b099604640cf819d1baa068c1208237001606840e781d11b6a368c6db8d631af203bc6b28da51a6e1d8c5e540ef9a7a35440778d631b46044c6a240ef9abe35346ae8d731b0e03bc6cd4237846e35b46bc8d82848335e41208d871b3a002c6db44cb833237fa0cdce111c1e132c0cd8e00899706746e8826304d6096e0cc8dfc833b096c265823f1b3a06741208d88899736cc11f8d971b1e36c46d28c1d1b4508fe0ce8d831af1069e0018d68833b000c11b8d6e800708fc26584cd034e000c264819c899b06dc69d44cb8912352a264cd0900b2342a263cec3000e3b1225ccefd000a3bfa258cf0b12b23c32256cfcf098a3f32255d03307ea40d2254d07f03124202121d08700124222120c2371ae6090c24481cf1a9d08de12084a9036e08da254c4891a9906de0db8bca894b3bc419b8eee84eb09d45e844a3867a055c4a48a40893f135c188449b979e2dcc3ed8852892f2f342e4849305fe12560c38225043d124e5e6822900960bf2247c33d16b512266a280a71a8d12066d18da50f6a1ec40b0421b9e7a3d447a98f431e8a3cdc6288f2e842f0f24189840c80ef2f3410b8077043511ee0b0816902bd11d65ea8b7310562d82238c32f06ca0c2a230c00106ae1182235c9d117c111a64d789b90dc211640b089c917c111664e3845888c30c54185445f9616329c583445d8e16217222dc859179d11664e6816088ab1d0c36386c088a32f3c5ba8854889f2f3c088810f10a910c64288bce885f0f141de815e885b02740af44299cf639f44548bce83d30f6c0f4427f84fe2f42213c61717a910965ea8b9515562d6a057c433015e10e2211c3350aa910860dd85ab03f1107e5518aa502ad10763d3816088332f4c1c380330a52148405b808102bd105e3c08bca882b063c13a4413929625440ab405980b22f32208c5670ad2057a200c62709c218721ffcb25063e0dfa1fed01915da406a1fbc4df16090fd62db8bd287e305ec1a243ef8ad205ec29243ed8ad205ec293430185c606b418043eb865a159c1f4c55f184a15621bdc3cb06f50f5653a8a8117c10f46501875f14810f0e3db87b917c10cf6501833c877f1d2c5018a428777308c10e43b9955e2ab40ab43b79c5a390a1c7c4d9071d0d565c58354876b2f341108c2505f90ece171814082df411c0b7904887630b7c0a043a39f2611247ca439f9ece3dea0b6cfdb02da3f721c9d06907250e76171813a8737315430c417182e241ca1c9c17120e10e465c78b8717c10e3e313861a871b2e3c4728bbc871718a45ef43898e821bfa1bdc6270c290de62048c4308150dde80c856b20350dc682e862d20bd05c6836817120dd0d861788b5a86ab2e4c5f04347868e2f2a1a5c24d057108861108bcc86931d1c5418a44820b041408d8160868f)) (q (ReplayFast.packedGroup 6 0x1cae76f83231dc11c362b2870c8e4f1f2c17d471f910a1c7a36ecbd1110e1b72172c2e50e47174c087472185c604da38fc88b17c11c767c58fa08e373e847da434b85be0d2a38ccb15163e2f8238bd0032022407a38ac92b167a26e2389d03d0bae40fa387c6890c2205c430a825b072609aa386c56317bd1c2644481608e03396473746ff8e0e069a37ec5630b82157237dc8890e46165a37cc703034d0afe15c8c2b057d168e44385a28def31e422d46f58e4e069a379c0dd05c604f2378cbd10c96064428e46ef81ba0b7c09b46ed93a6273c5f046eb8b6e19145e846e991821b4445e46e5966e2c4458646df8c7e19342b746dd8fce168a36cc337143a10ca359c6270d651b5e0fc8c1f03fd1b5618e844308191b4e48189190b211b4640087fd02ad1b3e26e84db02a913d655c84f517a91b360c685828d971f642ce46c9953a2a7c0ab46c591821b0e40188bc8d632a7435846c18c5a189c29346bf8c8a19442b74235845e08d417f4173849205ca35ecae915d6058235dcb7304b117ee2fd86b28d7306945e546b7863e1484294808109f51ad65e8827d181a09fa1ddcbcd07760bf2359c62d04b11ac648485ea8a7b138c29e46af8626161a356c3330b0d0e3e1c78bd480e705ec0fe407180e601c42db46ab97aa19142db86a984a609440aa46a797a600dc34c46a5862e161a351c22504520bfa350c18b0b051a7e27984f102a907d60fa8c2903ed1a76112822902bd1a6e06e84b709051a665e9831f0b6a0dfa34bc4e90d2b189c30e4693807a08a40fd44fd900613f2348cbd516e22a8412c468f92461642307c4a117a5182e1d18fa084df3fbc7e1826e8c073e647d646019ede3e0a2fccf491ebd084e1098f328beb3c7c79944c79e3e3ce2258c4c7096117ce7408e948bdf3a0474d45ed84ca39aa283ce551cd5132672a8e7084bb097472144b99c0a387a029c0531c3112b67028e18895712b4255860f1fe112b62568ffc895712ac137860b1f8912ae25286031f5d129625286011f35129625285f91f09129625285f51ee1129613685f31ec109b612f85071e95097e10984b91e69084e252821304be09b477344a5894a3c82109c4a9042617bc75644a9891217b474b448988f61324741447b84ca12ac736426584ca12a472b426584ba1224722425d83320994717419980a6097470d4053848a0664703402f801e00340b18053064a00ba1dec3c5139627541de847a8d1b2a44375468b97622ea2235cbb10fdd11a65d8873286e32ec437441d3975e1f7a001c0031b26074c2358daa848b000c12284691b2905be0b783708c27184c1b8461782de185a344c6130c2d1a1e80b90248d0b40548124683a02e408a340d015204519fe7fb90088cfb3fdc80346759f7209e2332cf911f4d198e7c88fa48cc33e3c7d2465f9ece3df232ecf691ef5196e79f8f548cb33d047aa46579e7e3d5a32acf411ead194e1348f2a83cb3a840f2464f9d460792321ce791d1918f673b8e8c8c6739e474746319c963982317ce4d1cc5002e0058e3a8c37002c71c40038c36000c6b5461b9ace3602121d077048509ae83a824284c741dc83d425ba0ea41ea0cac1951c45083e0ca8e20801706540058e24833b083c70441958c36096c1358263032a06746e9461b841e383230cc20f1c15090e83c824282e341ac0b84371a0b60dc230bd05906e114d682b85348c2b415429a416fa06205ba309d02f02dd116681684588c2340ac22c4381a0520e02256c60f1fd909e67e5827884e73f24139416d9f8e05b42568fd482db05b47f1460f8c16183c7e084ad1fa1183e0b68fde8c173eac301cf970c033e042fccf6d0beb3d742f9cf470a0f3cc425cc4a51e3909a6776826884cf3bac13342619dd20982258cee504bd129613684b109723b8c2528ef2897312e478044b189623c3a0f2ceb303c9091e7588246847b3abc11e44c79d56084a136c5ef04da131c75485071d71131e2638ec68bdf3a4c2f6ce7f099339a4255ce5309533904244ce2b04cb385c12ec1991c0509166d481d2833311ac0cc826504ba372c6d38244833306646fb446b9b2211a66b38d7c836f33ec0db428799f206da121c287048612a4842424384864232143c28708d212a484144698486422a0b7c16f208a12ac81d416f82de413a22cc459208612ac81c445982de41321c0c381208212ac81b438182de412a13cc279095a3f6213cc16d1fcd09ce13984ad1fad09ce0b68fe484df09bc2568fd284df05b47f0426984d209bc2528efa84df12e4784426989623c5a133c26704d2129477c426989723c1a133c4b11e2909861308267094a3bda133c4b91e0909862588f1284bf097c13084a51de9098625c8f0284bf12c478841e583ca097c2838ec084bf131c767424784f2091c2838ebe848f131c766423d84e608f42838ebc847b131c765421384de084c2838eba8427131c764420f841e09a40ca8dcf04c1083e0cc8dfa83a7074c133825f048e37320e9c1991bf106de11e8489036e084c0e9820f09910c1655487d3106e0bea055c8851112222c44384691242058437089b308b211aa01cc02d17a600e40ac8bcb0702296c3bf409581520254055840d060a148222ac2410826055c371845482e7059c0e0818b02e517ae0008949124a23f22f4cb7316ee0c7c2944471800211c22f3c16709ba) (q (ReplayFast.packedGroup 6 0x55247cc0e302a923de3e982fa84ff2f4416e818b04fd23d65c0857a91e7075c478476d849a1db2478cb751056216a477c6790ee523b627384e902a922665e788990ad923a625d84828f1f034c06788270f1d237e06a80d902a904fe09e8bfb027d234e33a867c919b12645ef48c79e363c8a0ccc19904ba0edc1168e12918b296452347ef9f3a05b63f78fb102d90e7602b839c882f2f2c1688c71082d22ee47088bc916b36940a98da2916725345418a408e373e2c38d8272916325343b946c98d92240c2c8441f883e24242c843c19e8a3d0c1e08bd2915f3d0c6288f448c07180c13745c397be170c11582fc915b25540e748ab87fa40347fc8ffe8b772f5411f8c590b7522a64038aaf1609229e54188a594b229320ffc1ff17f207f2451c7b1179522861eb815712aa290244ec2df0279069e3a587031052069a44dc1b50372055244ccc8f0861225e05a815e912b2f4473285131cde3a1238bc74d0e2d224e01583b4892b12545e6433f83d6320c19f47739496320c52043d793ee27ec0ab41a793f61ca40d3431387ae0c4c1a787728a0b3a2c2828e651cdd10061e586450801224619783c90d49223e36381a08ec3131454181d88b2f1d842cb8160910b27b4441ca5914851fce30787f2882b2f4432584149103035443e487f9cf61f5473e457d97a601bc61f857c8a07183c52c850317a521f6050858090f73e8480f8fb5202209cc43cc74d200521de19a85da90c730fc20445558b9215522aec5c90ab91b360e086cc90bb20fc42dcb9916c9216619b85da90af25242c88923124e176a42ac439188a10da429c31d02bd21460c58274909f029421c484d91861c442c7484b907e2e5c5b2484996ea15b2423cbd3063e1062420cbcd00960b6c110483d83d629ec4a784a2843b2f3410e8bfb043d20ee012814090630bac0ed482d82fa07ea411c8c1118e07e2295c17b0ad214aa3abc13b00b604da37acf2f1e9e3c6c2fa461b8eae1bd2127c61b049e2f4240ecb970add206e2608817814a10ca20ec7a50839205618f82f490232f4c18f85a506fd203e0fb807d03f11fee5e98319070d1fe60c185828d5f0f2419986ae8fef02e40af47f5929a1eaa3d1d00b0d021a240b89011203e184430a83930f450d865ea8b9706c11fce5e9837d189e0e12201c40318a610123d5ca830eba29023d4cbcd030e089410e472d82d60582190c32117a50a1e143872c8e1f0a1c3874613850e184a33ac7a90ce909be3d587a904dd0e06143838089571c4c3d587a9036e1cac255900e82db1ea40b646198e261862258c72b09610986395826089131c4c0db84891d35099e39582668ca71cac329420f8e26083a0cec71303390656389819484bf1c4c39581b704bd084e0db87130e56084a2f6c713036e17b223dc713036e11ea136c1b70e261cac1368f5e80a706dc389805289531c4c0db84a88fe306dc38984891d29097638981b704b9066638981b70331091638981b70489000e38981b70005099638981b704ca39c2318c00b0c6118be005862e8d130a1c344416f850e05ba30bc2870c2d116614384588c230a1c308467f8f5619fa33ec7ab0cf909ce3d4827284f31ea47dd82788fdf1eac7f9474d8f563fd23a4c7490e9a075a3f5c18f0b051f8e3ab8a0314811f7e0aa81e90fbb0ccc21941c3837e070c0aa41cd863e122c1e384048397072c0e681548fb314147278e588faf2c4458b8be08fab229c45181608fa322240cf47cb93e627d40ab47c98b9206340ed47c7843230b411047c5878e0bfc1bc43bd9e860ef47a247c386ae0d740aa47c197aa20fc5cc856e8f7f36943d68da28eb73dac1d1875a8f7b2f44325819104ed1eee0db87131c2a09721d5ca590e9e290a1d4c3a907562f7a3daca7b14991ece5e682dd0322087a3b5c28720261dac34386170c2216560b8861507261e8a1c1c595191e0e0a3a0c8e1107a1d023d7c1cf1609186e4168bce80171c4c30d800b045a384a005c20f00151eae7f484f51fd51c4e6e3817d1b910a1e3898bcc836f2f4c1438043036d1ea67df8fbd09411e8e83e82428f431d5c39281a68b8f171c2cf479f97aa18fc1c745d78bae1724584479b838a071c5834073844a01ca3cbcb9715562d923cac5d70b922c323c9c32d0886176a3c8c335096610f23c7c15707721fa418146fb8df62f423c6caa116c91e265ea89f90f0f2f545cc8526834b0694388840a8f072e64326843c8f031ea43d58be08efb069438883788d971df463c86ca8eff17242cf43898e4a0e22365cbcf110e1b2a3becbcf110e1f6422d477b92562b8a3bcc3170ee51dde46b81ad0579046e2b6811b0b411dce1988586894312845e945a3806e15fa227cbcf17a2113c2d147718aaa1574196808502bd1db6320861c8ed70ddc80f476986ba0d5c3984767878a0df23b2d00d203908ee713823b1c511d8e0c3856906811d8673d88951cf91d7e2d8862b03111d6e7b987539f0e3e723a1cbcf0b3a321c2d047418e4a0e0a001cd7900051cfe7918f368e7b389c4118e28845b389c1168e288e773ffc8064739814a04da39bc1d704b11cd6326863f0a4d1cce7288e588b2f39ec44c8e7c8223165c088838288d70ccc2aa4107820e082423587e086d3175c5e6436386d20d8c0aa47318492092c0aa472f8f9e055a396d00b06ee1a04808901f0e1d) (ReplayFast.packedGroup 6 0x1484062852484bf27f449b895f04be17e4505826c8b2b282430b8594944f0f2c49f4a259636200c583469197aa27b434845558c961552511c3690b922c12510ca83129a291250fc9fd12be014c11683b6943b18d432389349437141c2f7c5ef047928665ea8b7311fd285e02c81da942b312c1be4a13879e27b42054a11866610da044c0b90112057a01ac8e1104a1b12013c027006a0ed225fc4bf021d060e0c181750b05283e5e985b506f924065ea89ed1201282e4578f2e9413419432690668c5f27f4724862e8a0b39d4282423597aa2aac2b94231846a08c408c4a078c4e2f5431686b3196e149a147c88d051e2f42502c1b317991cbe363872e820b15b408285a093ff05e435049fd9c7a093c71f47d997a2399c73987d88f7f2f543df85b693d300f41d6857c93c321e480849499292253c0ab49df97aa19142f249dd80860dfa4edc5f30961275e18f89d693b30b3423049d78c4e14a24e9c0430b1d180e18f83868c03180430149d18876303421e49cd863e147a4e4c2df01ba0afa4e3c69d138b05ec0fd49c382ae0f5c2c849c18c8a1472122c95f048a2f2a4afcd6301be35922e5ce5b1cde257a0cdc19b0b9525160528944937f235c79d49bd82aa028c21947bf98ca109a122c24500061efc6c749bb81c212cc38b49b78d3e0e324d9c80705f51246015802500dd121e24384908b630eac2d849b196ea20ac39a49ad814e02941a18bd093530b7c4be49a582be0c7418848178c96205a429c85305fe26940af49a7888e026c2ee49a588220d324d1c17d1131267e7a1842f1e8926767a8821b1e863d144b08f23139621fc4cdc23d1d0a3a624cccf4308e23d124cbc03d03f200d4014813893270f240aa49918106057a4c7c3cb130926360bc87c293132624219498b87e226124c4cc53086925e64bc856e930f1d6c0b6498585fe1e4c21c809b02bd25fe52c897e91f3131c47c456982f615a428f49198a3624624c1c1790a4126062028065081925fe3888a0c831f063c2f3423d927208f2258c9390961091e49c82468c9f24e432741e59272079212fc93904bd084e49c821284db24e4136497d896e0f1c05285dd03b20bfa4bdc62709b214a24bccc910abd229e3a388a692ef057c17f83190815105620a824917a10d160aa8179068925d6325809d086d0d16367841106891f564ba87d5110e1ad24bac1610faa222435a49738c1e25341a48bca92e32aac4b7cb3d1619189616e82b88aff036c028857e8c4318843128934831318940c4485b814a2272023c9f910b50116022804704e915860c8856080930114024843292db10f402f843292d718fc32685728e2f122c1e384828cbb3c8c79e821b0caa3d9432e8f770cc23e2c4698fa10d0223ec38b870e92d30f1c1e781f2860f2f544f6830692cf2f544fc856e92cb1d1446188bc8e672a9447b45779d12141428987328aeb15d42bb815e92c70fd455e84f50a4125867a189d51e89257e7438e4f0a0d2576299900a92b705f4290495397a20b7c13d807904e902060408528928f22dc2b6494585be09d22aac1910aa9250e41b883902ad25063f482fa8f2f20ac3cb493f879e15ba49ec62d0c4e15ca49dc0a5096e10ca11ccbd5154208e249ccea7116e3a920cac1951c2a387249bcf5b079e3d622b5d0190ad6406a3accbcf16e615b2086cbcf10662dd4388817d118615b2080c101021a055a2f8c62d0be215ca3aac7550eb2055a49ac22b044e2f7a445cbe111162dec2d04933961a32345824931979e2dd44158742925f12dc0ec41a38346175419a8c610aad24b65e9848b063e00ca493c1d111da160a48fcfa111f621e248ece01097238c4719822d1c2612b2441c19b110515c65cf857092372e5c4158b730f19246608d8160922f037c19e8a408d8723843a286c29227073c47089118e8a22f2486c3cf098a315c3b9474d83421d322f1c0d10bc512462488bde8c87407422c423993da190a118c23104720bfa2f1c2410bc523e67a683af0de91d360218bd28cff0bfc2ee42bb85763054160464396e219f2319c6430c6639ec73e8e731cce30e4732467d97aa096464a855e8a1707a425b80af0a1519d633a867e84f309e433f426184f219f211ec23d04c1083e1078e34832b065471b467f8e9a19fa134c74d2009099e133872b04d23cb2478c2671e51235e1338f2684e73edc13940e181c223e245bcbcf11ae2f2a364c91d0d91107e072841e8643039c55a841306421642448c36502aa14f4448483593ce23c23e4c1c10f911b2e3658bce8eef230c3bb47c79186235c0dc82bc8db3193436c46eb90662f5441a88250dd51e3e4198bce8e5b136c19986a48d9b039c3c7431389e20c4a30dc35909da1aba271c9fb0c3511c64e5842f13aa1cb218bc4e307920c5c23844ef89de1b323afc7c717990f7e12580e107be021a3a0c74117a1118624e875e87b7136c1ed833308c11ca641787cf0ffa0bea358c9eb0d61065e1278197116e0ae2106c323041912e630c84b88e0b1c14394834292172424506438387062f42483c2df17a124164ab895502ad240e5ca855e8b630efc0eb45ad8b6216b45ef490196ea149a47fc83304b123f63e7856c8937234424d48fb9f6a09ca184cbd5156e0c222d7c0550afd158e2d785630a511e1e5ea89e716ea20ac3c348f393ce23ca3bcc6cf0ef2)))) (q (q (ReplayFast.packedGroup 6 0xa8631282c101be2f2c45b871114b2292426280a50de2035406c87dd0d3e1fac15089a286970fbc0af426d9b4a05646d140e9904e3cbc0848e01033a06543178a3d1c9e39743198e9103ca2f3c5e885131cca39cc7448e9d048e099c78d88d71e7619544a68bd31f52402c31f8f7f204e2f2c6bc80b5048a363c48e8a3b1cb222547378e99133a08f451c8f230cbe3cdc0748a4f1ef23e2c332860b11f609e45e68e15115e08b428385f3096217d413688f702da09a4808868706963fe41bb8fff203e4034308901d02de0e040b8853504c60e4c121434b979e2e0c52c871106961dca136c26d0bf236946d188b51e863d143d88470870f2f3c5c18a590e2223bc1a5c3ab148613143f483870695209e2ea8bcc87cb13041f2434b94b21c445c18909141a0f2c5334109869604241ee854d0c7e24ea084cbd30a6615041b4810917950d2e5e988270cf20f742a685410c7e2f3c06e8a8d036a0d2c2db82550f8628242bf8bcc81a7034c549482797a22f4c4a685330a820da45e58a590756290c3a583b9161a0fd44eb8bcf0e222e0c35887e88a4714a460f8522805f03640174109929a2f3c3888a590756209c52180df0e960ee458683f502121ac44eb410982ae04045e68109060222dc5158b830ad9222e0d589fe82bb368c0adc15b02b91ede5e787110f6e1ee44458bce95bf22dc2d04add8a26399a533cc5d0879283e05187c2928b00f450747b59cf639f4328c28b0f6908565ba8bd1179a085412686791391085612c855f049e19445e588a7096e02944a282150ddd1efe4a68bd1016a22143b980df098a02944a282150e4116160d58a6688cb2f4c2da8bd50ea2296412684650f7d040e081858495b725345534ad984d24042232cbd308fa11941bf8ad78086163a56ac0590405273e16382c491f33d0c4e78f44904f29645828a4307561d2c1dc47e981be1d2c3a78a2c8333209c3f440eb8a4a319428f40e99c0223e456a84b101d203ac2f984810332141a56acbd31c0223e47a684b11e863d142f984710a0e22d40cc46239e863d144b08622816b296405a48f99e3623e45e94ad3866e262254acbcd1c2a08b423d48af9c022f3470a822d15291bd652788af0de92b4679b8a9c959f24d436b4a8d896e2a32561c3c702321772560c3c7023210f255fcfa111a623ec55dc8790f452a9616c82c283d312dc55d41b5837206d40f48aa5113509be7d08f7311f63e1c13c87ef04dd21d674e824690d721ac43a85268aeb40642ba901a957b06e40da8828957718fc29f83e50d3d1f7631f815505321f7255cc96d156300ec44b4aa99c6228ea553cb0919622c12552c7c30d5926f60da818e905307a44de43e587ca2a32383c70710512a767a68a4e952f2f545ba883904b107c617581f0952b12b41db4a938e96220a414c8290f412a461d3834c951b02842194a8b876e396a4b1c96316112a261db8506950f0f1c540c2ff085929f61c08a798a6a0e4a53bc50713b529d67a68a4f1ee529ce52180df060102d63a380b4885b10f421c8329085929c674c823c94df10f44b687f692872f544a1830682bb05745ef4a6d814a150a1c2c38517a529ae1978586870f0cdc20f4385870e2fe41c244a9895212c206bc0d7014204da4d9c5c9179923de7ba8f8707463e723f4c7e911ed1d563aa81570dc6068232ec5a10b3a22dc32e47cd8f9a1f944d94a6784a227fa532c3710db51e5e5ba879694c3093c3628bce94bf17d42fc4a5d904e20a40ab48ff97aa2dd447f4907849e20ac48382b886972aac5ba879717a20d2c16f8307049e0ae252dc9051109295e4a28bd094ab3d0c3768f448d8720fc361445582c61152515c5290a4a18b4515489f913e2f823edc7db113128b65e78157179a209c3e98947060102d64a68a83149102b605680b494132f5431f86ad13fb07442db49dd94b2163a347c90915461a3a4afc9090d1d165634088790b291ed6147815e8c87278c3da4595a0223ffc80f900d0c86165205ac0b5086910c645b843092731944320855e926f241453f8a4c890f2f4c24389dc8e6f1d2c39b48a7929a229a395c3430e6d1c4e51682d08cbb05f40fe438990520e22311c9cb02c10b5e16382d7057902ee5e9848717be0e1c05d84828c2b18541c944a594b2278c252461f8c3e188c5ef44a58e8e29fc5244287926e282432e426f941209a4143419993fa257c0cc41b7926e257c4fe893904de1cac0db8713094a3eb23d1ca090f451dae504876a8f7727f44af87ba94a32824143470f94121c3a255c93713fa257c49c84aa8bf324dc2fc448992be27f4244465f926e197a1cfc937073d084e4af89fd042517b64af89fd0bd911ee4af89fd08f509b64af893713fa09b2029c95f00a512a64af89fd09511fc64af89fd0fe109764af89fd04b9000e4af8002876f27f41db426593fa257c132463193fa18c2005c9fd0016392c7314171941205c21c9ca090725293e49b8f62947b27f47244a3b93fa391a51cc9371ec9221e5e98887070d1ed64a687b48b8b067c2e24a358a5214b42d449d397aa16a461a823e910f12844e94709910e1c22519ca59145f1d44521402f806e00ba04cc099027128b6250837e92b705e42c140db806e036c01745c58b421714316895a8aff00dc2bf4a2b82fa15b20c0c1810b051ed652c87510f6928a63a888bc818b) (ReplayFast.packedGroup 6 0x13642898a7b129a14342e985c1035a385445783811e4a086c79b861f179635e43888a59094a291c6c780df05c60b5c1808777059a28ac07485330aca0f040ae8a9d042617ec2fc8f750e09004e0098bca8f7f1b5c41689468f63258c58247918cee27b45ea478d84ae035415f47679cb22252382cff90cc63e34382452d89b20f4c313838f0a5a148a11cc12504711c16469876680271c1452c8012870339941c08bd0848702842ee417182e2090a3b3c91f14a11d4e4618a288e87191414c861c8e1f1a047b9870f1f1a21ea39bc71117951c5612788330b6d17be1ee871482bb05746d2423d8bde2b7411e472d866e24ac49d4715896e1c52395c8f11e750f0e6d283c31b451c56322884e824b26cc092426b8992042212dc25b04d51c1e416856c8dff09146bc46db912a29c2364c54b0a8216da361c35111d11ab6017831303a115fe551857e8d23000c256468f9e761a2e7a885f288a30f74228426f9e763d4430f866104dd13560e884d48beb20944b244518c7e16da05aca9d016a25842fa887f13b504960928bcb0c860122092c04917961a2c0928bd114b2253453d868f08a22932345cbcb06960122137cf370be62a747c5826e87032f3c727851314ed079e2c581e682df400480690210c2205bc0b8824314f20e041bb901c8d0f0f2c08c84388ccb2a6c425465f814a04fa0f3c04903ce2f2a2d8cb990f19004e41a88f312ae16c2008c0130022249a32ec255002226da329c8c90d85034e06680d28c9f2abc41787cc81cb034407286c884cf193c13341e583ca099a317c64f0ca5098e0f2865282e305c4131425b82e2096a30fca390cbd17ee51c8f788be728e47bb420f841e28f20cac1951479091e74f82468bc738cc51d45cb86a226ea2e2c7430cb916ee4f688a68b0b20cc483457f93ca257a29ac9e917a514c64e08bd08a0f03342f1432181ca0c82278c4d70362169c3bf44df89ea17ea239c8d508e512c64f78706890f13a42c24199953e06621c4c703071108163e48bcc83730f24396410182fa0812044c06b011103de07b8100805f06e40174147828e12c2138c2710441094e1ae848684a3094412987c2892300f43b341af835e06ac0aa44898fe212c2243c1af0afd11ce53488f48133054c04c4471929a2c12236c8251179017613a805d04f911a6443806e88cf3a142f741098212172a11ec489047911964268bca88a32f3c3888b830fd110a653d8714883f1d2c3a7815687f703d40ab43b78c4e16ea1a5ca7b11610a6e73d8e7d0852227a101c3b70991079e53d894d11dd051e72787f0824b19e4092413194b21d1c49b4125849a272207fc2a7056209d2060c75304e502d67a78a4e80932f4c05a804917962f545e788ff154213d42da83ef10662dd42938aab156a1cd4184871111861d2408685c50ada046c2668205028a1f8434580c1117a137c0a38ba6818328140e78bcd0d261bfc0af80a710ce0a3c5e882dd0f7901265e980ff179e02d41c3834b07ba18fc5e58711118601240f3883308c901265e780b51796230c38880ff17a616d41c383ef06960f6c1ee863f17a2209451580c10a5e14c45e685d3035a0124098812483cf2f3c46187110b6a0f7431f8a2b0a5e24ea098cbd30b6a11bc537843d12da2a343498179053504962b28bd30b6a0fbc1ee863f179a2f2c3a88a590b1e12dc2438a6f044e2102024cbd30b6a2f3c5e58711118628ac1f783dd0c7e04c42368a6f00920492098cbd30b6a18fc1ee847308ce189c4b68418824b263434940ff869603fc05a4103959a2b1458640ff979e2f2c461871107ba18fc5e983690ea22964168858f008603fc08180ff17a6010c5e788c30e222e0c1ee863f104a2464487897f18ba04c40928791114e253456d89b5101201641018a650401040e5e888a7129a2b6c404893b04020cdc36d841f08d2073c08181e6872721e452840e98e1a03a21c3c4f509b223fa1a5c0b506d62f2a1a1cf2315a1085612587de82132b7474240b59796042405a821485432ae421e421597a62f3c5ea834305422f54184864b06d21a445508839120a2a9c10a8a59110a0eac5258101098a107c0528ad2854316d415088a7042a13d406e83ef13510a8652c8bd50c962dd40f982a1049e1efc5e64343979e2f541848a590e22192c5ba886b105608e433e83430e56149c15084f5120a058c1d58869149a16d41ed8451098a1cc40be85250a5e14c44148abd0bcd0a863a78736836b1f0c2d1410997962f3c05a82a1078e2f3c05a810905422f440da80b504722f420dacbd30b6a0f6c5e7871117aa2dd44158527136212dc0da852f0a4614940be817908a2219c395816302aa02841fd85dc836b037425b8bd30b6a0fbc1ed85db151a25b40da829b02f20fec29042a197a22f54415830705422f2a160c6611f162afa150cbd514b225342d8429b97a605543e180370b4601bc2488896821302d45ea8bd1179e2dd441584f504b102d605a83dd17a6042414d825504ae06d43e186ad03a215fc5e6429b816a19e406e82bf05c62f32084cbd3016a0f7431f853f09e213cc54681e911361f0c2bf8bcc81d3187c29140b581d20934084863f179e2f4c5e68c25035a0b744a682a1129a0b74126863f053602d45e5429b814a1bc41408bcb14b223bc5398387098a0a6c09f81d909b216d41f580670695)) (q (ReplayFast.packedGroup 6 0x57c1b4820b0422174c19b828900fe0a2c5e789af0d42249c0aa80bf0b0216b435c84d10b890c865e682eb014a108c41f865f136e019c46c8411032216d41ef8bcd05d6029421181910cbe26dc03388d9100e202419e8a050bce05540b281cf12460c84219885d0f8218b426c8742886710cc057850b120e14fc1f743df944610fc1a0815f0d9e01fc1458bcf0b021ae418f851f179618b446185a083d3192c5508bcd11b207a45e680a50cbe0da459e819111ea019c21f81ad11ed07a62388b0d100e202450283f5067a2f34052865f11b223d403381e9003e0cb441641e9979a0bac0528423107e057c34e88f705162f3c5b98a190b8a011c0f486b903060f7c0aa443f865a155c05c843e936f029447a49b393660d745e949b38e620d5c5e943939ff20e4a416c8d9014a0bfc41648d985d623624d8c64b07d526461ad8bd292470cdc491881691b30294497480d95422862405c80b101a163a428c21f005226423bccbd105ba21421f3c3e717a91bde46c857a891b075c0b1877887f71bdc3e4410b82160fea242c48d090a24d24d4c063009a09da4d2c31d0a45268e4198b730ae526762088a2a8d972f3c5b986ca8a37146c5e7485f90be116a249cbcd05c6124a393c4bb00ae1d5a28dc70b0a350b6e2b984750c5a2692003c2db029e001a027c3bb043e013c39349679556259a014c21f0052076a4c6c75d150603ba435c86b16110866614821892ff2a84512491d93022ac4206449b88161ae424d8bce8c071d1430186c70945180e48e894914021d52198cbd30b4a180a185c331061525b64fd834a92cf2cf44a68932928b131425b8a449087254c0af43ad97a60eb44a247a190861e824b1c24f049a0bca4b0c337125610da4afcbd510562e5c17947fd893a18ac18f840c85f71ff417d4947861e087c0148770926f057c18d8310924f131453d8438923f2f3c46088488b2f057c2088596923b25243d5491184620882487c02d004a04e2424c849179d241e5e6815f0d3a01e410e47fb97a60e9c5418a450c1e1fea47ecbcd036217243c9849311ef2f3434e815f030e087247ac19105d60a02479c69d043d23a602c89ae91ab1fd44038809067922c61788157067a17aa453c9ed06d5219e0318866906b06c441a4897844a225a44fc33d1235225e0c2821e910f169c4c14265844a08a434e832d04c90dfe5e9840506fe1ae456b487f9302106243dc2e9092d0e0e5e888e107050cae1958bd490d732d4583406580ca013421c406980d2016c21c419b920a066a434c155064a070c2d74705979a06b4382486390c6101a433c06b10c621022f2c619179a385470e85e48aef39643ec8e750aed213e00d801501360bfc21c405f809a017c20347db979e23443ed484d97961c4452c82d0909729ec4a6892b135d21060358063080d20e61e483330bb520d62d38072905b192c21f455581361774034813884cb29bc1f44109848a186470e8aa91cb609940848bce89db0ccc2768554903b2c6c583423d88f608f2244ce67091108ee5ea833d04b108ce7138e29179a08ec1194799814e1e6409b451d97a2061428e407d97aa20fc40e407580ea01f410e481197a6122c4084829972e19345e880a5015d209e41f856e884b2f544fc84248fe32f545ca89668fd710e426289ae8fcb08a402783ba8fc30bfc35189c48fbf16d45e947cd8d9e0fa23e4cbcf16e616723cfc63b08b10cae320832a88472f440c8842280f701ec03a80ea8103020429042fb95660bea26ac2e309a911b6470846c806b1d7401a477791c220fc3474765814209d2177c39f0cc1043e177810e8e4f06140af4705926a087a37fc1b10d3a088a11acbd510660c1a04cc09904691a3e46489108abb06442ae42a9838a19ec2cf42338466057a0bfc2eb055100460bb817f0021195e175830e8c77402c1bb87648bf320bc47e41c183920702042c07b010a08722f6c185050117961168aa88b2f061c2ae44bf8c7612fa296c7e50e4d07060e08154890712cc241426b9c9e39641358bce8a4f1d7451043e78a4e32dc12c42399e5e196c32b8f431e8a258479d89cb11ae165c109ce85048d004e4a6801283cf13d45824013842614b40f383690026162c1f38239056218fc2f2452d83ce27b45ea41e784262f440f38bce8427084c2da8bd28a1b235c34744a594ca2b5206bc2e301ad0f9e4f589ef039e0fda11ac15902bd084e1b48013136608d410989eb13de0f060e78ada8427084c26c8369002626cc11a894d047227c43138a34847327d44f981cf078108d64d980490026190c5e5421397a22f3c1f385c91799057634e85c4824b2f5441f8b970469004e11c801313da27c43cf401397a62f445e685c9179e0f9c09280130a5a2f342e4804914f6409c5e58a59148e037c17182bf049e0572009cbd1179a17241f38125009220ac0098bcb0e22084a1f3cbd50f0e27b402443c196b22c121c0cf510c3d0b5e4ed8513179d086e5e785ed043508e65e88bcf03ce27b45ea863f09b20dea0f3c58b03ce1e1c024421b8a26276a0cbc0dd032d084e171825301ba16d426c82bf0eee074451583e706ae14bc185419785c6065a0aecbd1179a17545e7801320a63ea411c85b51d2208b470086ff09722aa4732819d032a397c739857710ea393c72c889514e223c4005863304ce3cbc79d86550f0e) (q (ReplayFast.packedGroup 6 0xa7415b8bd308c22f3c06e89bb12b20acc15782a501be20cc0f5896702ee033c0c68bcc819f132c5cb8205019e048c0938aab0bba0f2c49f418b8b6a2cf40c5894f1799062e0aa82c9000202a43d088a91556055c5e68917067a16dc38189ad00e6131423e899705fd033e5e682ff0052012c2e682310ebd011616a8bd31376008c4ac82a501be11fc54187e3131a1eac52283cf1402183c4e482cf13ca0d64164846d00821b445e585030c061ddc5e68bcf019e2acc4228bd1127a062c326804488db2f4c2da831f13760acc14e82c90082102c4e68bcc859f2f4c4dd847f12b20b544c6831f1506037c522860f0f5628041e787e3056e0acc15782a5053a2f2c16787ab1402037c54187e30da2232441f860317a2211432588bd179a06442d68ab714450b3e2da88d5059e2f3442285b500e62adc511846d0452272a236c31f05fe2f3c20688c308da18b44b584fe859f0cf43aa86e30e9a1dd43b789470dae203c1be883f02fa24745e88bcf0c5a0b3a4f2c8d50f5d273603986a313960bfa167c2cf0ad9272e01e86d693930acc15789a485ab0adc15782d517a9271635c87c4876f0edc5ea47f9979a08a436b802507690b561e582d485a7189c169417782ee1fe24e0c3d514a629124ddc2af056606e44d288de936f16943bf49b392b606345e649a592b606345e649918462013a389c65f0e25253e0bc838c92970c7c27b4941878e1b52397c28d0661138e38184e2896315b40be872f0b6a07da0cdc3b9128103c65e58a591186119423684b101e2201c0cd45f98bf22f3a4a3c6c7008607da27fcbd1032213fa176c2ed02a924be4a6898c830305dc0c041a192ae0682186cbd3063e0eb2178c62d063e100a0c5c193031605540b286d102ae0bc418644339e6e02d654e80b51e8907065e681910b9213b404e81c1128d07265e681c900a210ca493cbcd0d4609da14cc8ed02aa0a6439bc31514d50b4e31f82d288d31cdc23441bd837a0d7c2d149238146108a489c18d068122ee5ea8a9b143109de5e6821f17fe088202dc05b00ce09da41fc83f1175241e0e8861c897f19bc25f490392aa255c4a148ff960e1f8c0eb4767849a2f3c7278766859f093c41982ce8b032a842c040cb979e2dd438885a0811b023406380cb17bd23661968443086d22e6428818702bd225e18e85671455171e2d585c6911b2f3c727888c8b8f0d4c2e3488d97a239942898a1a90d718fc1e5879290cb0f2c12c485d814224ba2c0cb730615024e04580930b01147e1f8851e909f1d445e547838d820cb43c1482786b60aa2182cbcf16e61f4c413830487370e6c5ea4843898614da416c5ab05921472414c6b9033d209e432845a873713ac33b836d06de07441cd44358c9a2e5c21a884f1085204631685f70ae502666d280991b450cae5ea862709b20caa3f2c3f50b4a21aa057c0af07791f064a786c7142e06823d7caab0f5b2cf458247a181a203343cccaab167a1eba2a4c54903b505765ca815d192215ba05aca9d016a272c7a1474385e225341e842c381be22e4161447597aa2a8423a457f929615fa396c4d90a3f057c20889a4816702cc05c851e80132d0400446ab97a60d6c4964009951e0022350cbd306b6204232fc2cb0cbb010c5e9465797a60d7c35346258c8a1afc19e8bd48beb0f1c24286d48b6f18b4313823a885b191421645b197aa1f2c47f45ad85d2238410f80290a021dc228ec1b10efd142e00d8015079e0bfc42a447d881a183c2458a2f1795021604280750a3d114625b8716841f083c7138195033a38046188e2884032f4c0218200887b2f5421e89d10c9a209c5e8404f809e2f3211ec23d179d02663d680988263278c098425d907e244a084c25d021110fe4fc85b0887327e41e7884e886b2e5441442fb908a0bea219c6571799109e3f28bcc87bf225c5e64011801e00421cdc45117a90dce47085f486432f541cd85b686172f542b98caf04b10bb61a7830a8513280c3d0428185d21e62119c00f0cb907a65e9848b0d4d05764818bd4815f007c00d82328123192c21a408985d2238413a4047808e11f423b89b317aa1914213862d17a60d741ab86ab179a11fc5e7869f0146160435c8bcb0122230c044882505ba108a048c1ad0c49011e325804681132f3c0c8815c808f11fc23e8bcd136602440238ab501122f4c4d98bcd015e059405181cf179e0b7421188e10bea2f2a023c47f08ee11f45e689b317a6024402380af0146160435c8191179e20cc5b98bcb11860572023cbcd05ba011a0bdca030df1057616e85a10846223414040af86ba1f0c367888a808f2f4c5e689b306ba011c05187c30d9e222a023cbd308fe11dc23e8bcd136602442da819108de108c140883f03d21604023883f0b021ae45e7888d017e05f40bd859a808f1ae40318bcf008e22340d680af02b907a61ae87c30d9e222a0bdc8c3179502fe31684d118c22732048c1ad0c4902264d9847d139211fc2378bcd05d6029409b80590cbe23645e9835106ae0d744d9899108fa11dc4ac81e90c9626dc0338091017e11fc2378bcd0cbe11dc4c889b317a60d444ac835d06ae07a446c82eb0c9626dc03380a5026e016459e872d1556259c4258b0505da16d421c80af140a28dc044815f0d3a05ec28e81fb00fa0dcc07540bf8322108c208883f064213d44d8834107d2) (ReplayFast.packedGroup 6 0x2f3402b82e300ed11361168aa88897111c221899083ab08a411281d4869b1a74225844d126906c618c81b1069908c65e6823104390f9631f833507c91f660ca87d8918b12b454448bf898a29ec3af41ef80ae07ba45cc231043e0bf40c3804b05fd1fde5e7871117061f6a37fc5c90dfd18c64eb80810fed000e00185e31c2a1a422d6c6310b5907963dd81950c6615ec0f2401d8f76065431987d903c9006600e8018886b2e5421a45f39ea617ca2fdcf530bf5187e7a9861e8cab23c432a48af91e23cf2452c8d70ca9091e74382468f833a1c538420f841e397a005c20f001506560ca8e5e8f77065400544c98f76132225cc7bb1cb5091612284b88c33091430c4003800612e2167c74f0f81085e41282ce8213042410b41c18146070244dc8b9179907a60f48bd2831f226c0c748a389ae26da182cc9506090a661928298908727b43cb476793f21d9a2c2c67b0b0911964fc8464907f268c5ea42f196ea0bc239bc34f0e6d0b4e1e582d285cf0b9c42142c3849e0b0a406c80d17a9179e41f8bd4835706ac2f3489592f22f5200bc0171799062624e81888def2c7c53186f6802306fc008488d94fe0f5c52648699536257a2d6c6330b59079643a81e48b5b16b40f244cd89ea2a84266450792a2141a424c0030c3113f655084fc8a0f1b8c283451d89d61472422c191034515ee5e88e650a2615ea41fcaab00f920ee5668ff88bcf06342f3447b979e1c4442442d788f60b5a38dcf2f1e6e1bd21c9cff90cc6234c38d8392815b2f4c18d80ad00dd1f8e049815e89132f4c18f83d310fd0b5e16b84888a13018409f4481916a09b4284848083e3015c0f84219979a17540c887e305d6015c10c483193fa2f52285c825117e142a07ec0fd135d1bd637a8a9c880319dc2004069813601a409f4817805a20ea407c0df0ea20ae23f1cbcd00ae17543a6448382aa00dc43441b188ae114c49a401f8046120a00bc1b1003e006c00b85c911ed1f165ea8235196e24020dcc36d0371063e398818f02a91e466d28da3116a228c4cc47858036005424587c48eef0da42e48aa683d316d418f8983091607a414a887e8eeb094c0aa47718942122c510476f8432076a205c94d12dd01ae03580630815115655a81d7156e11523b2c64d17321d9219cc1ad06710bce26982f28ecf0f3c22189d08b5b15dc43a436b8cf61e441b541f5979a06b40fa428797961d442d640cd81a2033414342d985b2273a32cca830fc5123e5cb882b15561b3424745b99252270a0c4c2cd0cce16e40c446558caa19645058f3a8ebf18fc4c747559c9e15da256c24509591d365e6819110611bae748876714e11ad64f188a48d1f3874554467f8ece091a2c3c3590b0d05de26e81768c0705844ea83308be300a43b8821e8bcb13643b64585837603742c28bce8b5b27745e5458197aa18fc26c837a8af739cc744454997aa18fc1e585be8a8309ac52389fb120914d624988f68a3720b45e9450b91b622f2258c6d10eed108631684f6807b08a401e842088ff1c443c2428991860974381828888db15042a44465813a142a091c123024e2622230c9ed1189116e59e894d161910ee29a8a8086eb1934322857283eb061411282768033001400f801917960f1c245831912ee13ec5e786b90c5a230c08d856d083a05f432f81f4810700f411481f880ff01fc04181fc82bb05745ea42a5854a2f3216ac8c905a903f607e89b885ab200c51442cf834e073c3a942b3979a015c5e6818d054b17540ed429d979e20cc22d4287839e0782137cb171196298c5b5857a84d729146568a42847f29fc27188a0847b0f5c1a542179c9e08f20ccc807033107fe2c08bd483d724d40ff41e1967a11c20eac4b3150d062e32685f0822f214435a40238046036406a86ce822b25343d7411390061a3a067c4a1148902a62da89cc812f25344f2404585fe218a011c0451b1e000c30c8195001603747d48d791796035478d8bd31376008c4ac82b705660abc15280df053a2f3c461818b1ed61184067900b06ee0784316862717aa414472788331cba18cc0f58f7f0746025c15782b312b606345e64097864a05541648f2f012e02a48138bcd1c2a17943788e590aee146c3178115000618640ca800b1c9e397431985e50aee18bc72c8e15179a409c1d18f7f10660ddc0c88187112a091c46b821712fe3fe4143888d143e368c45a826d0226045c0ea815e842f393c30c81951cba17942bb824711ae002c319862f07463dfc1bb88af0ff2223417f828710723fe4550896a822b085c5e681150226045c0ed82210876174c11842179b46287c13584c9048e08e446b8217179a192c40b8839024e130c4884217911a3c8c143826f1ff21b2c31141eb8c4e2f544ac81ea83c308fc14e80df055e0acc15b89bb12b22f4c06e8bcf0316035415282cf17aa118418f802312b2037c10b8bd5063e008c4ac80df136614ac0aa82c9015225fc0f5852103c22f341da81230096049c33f4217934a14ac0aa81eb179a1fe417f8217107212641ba86350c8e2b3a167c3cb05a508fe2da8bd283172f2c4618a59110a034c3888a4308ca27c44f58043047e18b437584b0819f2f2c06e82b7055e0edc45389bb12b2011406e82af056e0edc5e7883317a60c7c5e580d500460acc152829d03160abc15b89bb076e03545e989670592))))) (q (q (q (ReplayFast.packedGroup 6 0x16ac0a588c3009a1c4414380ed0ea229640488ad50dce08dc10088190271052e5ea8235110a13d42e48826829311cc5848149166e178401187b7028104e633b87111186247c2b6862d040d03e6076881f0765024607d80f906c9010e0218286809b1d440268091094225a2048c94d17a601341e583cf00b20ba410290271e360a3c1e683c9035e0f1c7d48c531ed61d44521877314c6294c70a800b045a1e746c788491c3a2aa4107863302961314406831f1ff241441d182e900b20ddc72785771cb218bc53d89ab132a3dfc0a6822704561d3405285d301220cb429f852f0d3a148c09c838a829b3cbc7a28bd11cca196c28988db1cde0e7c26782130cc2053446984091f163e8447d85e7157510264d58a5508110e2e315838a840b081432b827e851f01341e683c9035e0ba402c83b483c72f4c18f865703c50136026828f09162f4a147c94d009a2f4c24e8499051e12843a8826b148a13141128229143a2612204cf2f0a190b2e2748982851f016417481ad0769081e5ea863f09d616a2082c0f9059501360268bd280c32f5454d883e80b72f4404e828f00b602f2026c10501f201642528409040e01342528409040e0894114810501f20ba446180610c5a139417480590a7a238409c85d30c4114f610382e917a21914126805c89cb1a744bb80050d72168448c87d5049a2f42026c8c30d4614f43168c290cba0ba42da83790efa1ff42b685a102fa20640fb804d0d3a001414b87d48813230c08284a50d46102429e862d05d201643b780f906f21df43fe804d0d3a001448c819117a10136314862d05d20134470878909c90136031804d0f7914f618f840c88130ba402c876f094a0894114810501f2230c030862d08121a744bb80050d7224640c88bd088130ba402c876f03222f4447081390c42130c011875680c3129435182e900b2102420683190d3a219c02680610f7a238401181408273026c0a884af027114a618f8627081912961748059035a0ed21d9c4a5040104165e988c30a7a1ae42a485290c5a1d4401183b30d3a001408282ca8a9306b4174805907690ece35c8059009a0184165878b076514f629e86a306f114f61748059035a0ed2294c6a30ea20ba446180590812103435c831905961a743c5815300460502082c0fb02090dc61b88ad489cb155426184af1269101618f862708090a762cd829d0d722052263c54d0aa61dba244cbcd035a1a8c1da447f814e1c82140c28100a22f32232c36912660122230c4c5096e1182231c5b517a510964f98b71121510664f68b64880f0f4c24586c287e739bc3e043bb924a03f20bfc17f17a10d06206840717961ae425088c30b1d08460aa869f0b0608441a043a9967a212a1d3c4d907d50e764ac860f08c6290a1c0c02307390d96461847e86a718b45b98548868f19e446b417782ee0fac0af4331979e20cc23d425f895a2a244ed8f2f14be1e4412f431797a6189c2458488858b3c9426342a98c4e241a13fc3cd132509d6307848b149108be2ea807683972cec2b841818d762f52064c64905cd030e2e48560811f267c5e9406f870201bc30f40798d1617cc037ca0b1e6d013e05281d8801b008c00681f11799003e5e985a5066215f43078ad6801b00342e78bcc801b072c33b8bd5001a20cc5e7400d839619dc5ea88f117a60ac4006807913da0f3c5008aab063e0c5c007809d08ca111c0c58863179e21040458bcb02aa0a2413f8bcc801f2f4c0e58c2f0552008c3388669054e0ac433b8bd5001a01e44f683cf13f2280c00785a506a61d7402781cb0cee2f544788bd3185e008c3388669054e0ac4006807913da0f3c4fc800f155616941a9818b06ea01bc154897280df211c5b98bce809f013c0b38181120a0a343fd857d02be00942a7404f9122028c2258854801f2f4c18f85a506a613d429e80a30f1e021c5e58bcf0d72022c4618bcd0896215431b818b081a183c1a3865d001e01bc1d3804f045e0a3203ccbd306a600340e5867717aa0ac4153802311e2023c27a853d00fa028c1e6878f010e1fc435f808b04ea09ec42a807907e61cba047cbd3063e16941a9800d039619dc5ea82b1004623c455582c511e2072c33b8bd3185e179c5ea8aab063e16941a982b1054e19a43388bcf106622ec50386bf0a522f340c6827d043e017404780c90186233420c42c59122028c1e6878f010e281c21286bf179e022c42a88bb07e610620f1c1550a7a221a007cbd30b4a0d9a006c00f001a0c5c0118bcd09062f4a0e5c1cb0496092418b83ba8397008c0e5875d03e22f320e5c023039607c45e641cb83962f2c0b28023079a021c35c808b17a616945e788c306a60c7c38987a50f4e0aa44788bcd0b9e071416e81e30d3a013a0f1c0050ff60584327890483970c5c01181cb07520d940aa8bcd0b9e0b7402a85af03c60b121ddc02317a6120c5e643a989ca222c5e643a797a60ea403741e383c60eea1b3cbd3074e0c6c03742a9862e19ec15484e50b962f4a154c5a7179a0d9c2e782a891e3192c4228bcc88030934200485f849e09341838bce8e532f3c3e7885f0e51066e4ab819b1209178e2098932848b09142f18e150959235e06e82e30571232e1f689368edf1dbc5e647c19c9e1f045e748c984061f064cd87c10a26399c544482390461c1a3dfc5b50f7d112e2258bcc80ef) (ReplayFast.packedGroup 6 0x2dd4083896b01ba01a40d6825310662dd44b5810d0b6a0f6c34981c7053e27b411a8387055107ae0d680dd04a612dc33c84d506ae1c5a0e3c4b700e607f40af8265065a2a3436741138856155a083c3dd07c219f2038cf251e6e1bd2032c4670caa0ec41cf8392803f2f4c032801f17960834419804d12ca071c02c807105ba192c2a383b5098e08a41e3848912ea091a038caab041a20cc0268965038e044c02c8bd1035e01c4092848b0c5a0c7c27b801905261222032c06517a503ce1e384b713090196032801f1796230c419804d004625940e380f300b2168c0f5825909ea075c357810683d7007c5e58bd103d62ad414441eb803e2f2c2dd820d09160f1c4618833009a25940e38113100e03cc02c831f003207ac149862d0912103212ccbcb003e20cc026811300b216ec46182dd091208344b281c7100e03cc18f842103d5091e1e3879302bd07ae245883300320a7c14b82d3047501965e98bcb003e0194023820c820f05940c74065803e2f2c419804d0226259440388c301e62f440328aa103ae1c0c1c48b53169e1d0422781070ad9019600f8bcb106601340898bd1041a16ec3708965038e016462683c7118620cc18f801905260a5c1da8489035608a4112877d06f213dc3e1862d01160a3c0af4019863e16d41e38745118620cc00c80a9010601cc3be87fd06f213dc0af862d0c52062c2b6806502fa12d425381ea841b20cc02688d512c904ee401847082730cb42b3855682570f6c3ba40fb8316261200fc833003e280450181cf179601f60268752803f04ec00f8bcb096e2aac02c80dd09d22f4403e80718cf204aa00fc13b155601644a68bcb00e203ec00f82e300fa04e415786f0827720cc09d88c110062f2c0268a28827701644198bcb009a230c09d80fb01e620cc06e84b7035a1d4423c83c105c619cc335867902f61d5c1da834d03ae1a74196843c81f720cc02688c301e606b402c8751145225345e982e3056e229c5208a43023a04dc3ab89a109420ed4053869d02f6001443581d7039e203412c859105e2083435c891501f60dc209dcbcb048e12dc15183c7134e20cc0d6805901ba13a45e882e302760ed401382250d3a26141dd86470c6a1212151c833035a2dd41c3873507d62f2c123883316ea1cd406e84b7078e01a434e805905c60ed2123cd8f10921eec7008003032a18cc116900b00b2409c7d482a30ea22534828880d1e362904442811d1ff226ac7b58e15004613a41bb89951e5e0e8c3488bd11cca15ec7278f4515162a2410185130c5e091c233823906860dea1ddc3c708861e0c4a043b19e3601e2030cbd5172e01821cccf6b074618021c7c1950eaa19fa1bdc39f00f2198c469870e81e703d407988bc85470dec04f834f104a1d4c07a894d07320f2c02c8bd30b02189c169831f067a0a8c244847c86f72f4426c824d0c820f2c34a412b803e0dec0d7812a86f72f4412681910a6104ae31f84d906f501c6038824f104a1bc2038c09f129a0ec202fc33d1485007e00f8bd2805b01c4119401f813e0d3c3a8801f079618fc02c84d90c4e0e3c169831f0e2a0934530875305560a8c14b8bd101ea16d424484c70ff2227c28f805f086d007e1e9802d17a62f44412809f17461bec2758825069e1d4c0d3821701ea22b455689290b72007c59e8a7b077626e4095816087a700b41e984cf1066093c364819100b20b743b744cf87a6093416e8641013e01643a981c708da189c30e427189b2133a016c02d17a2027c10b89f7069500b6138802c8a930b8c01181408a7b2f5455580910f4216c2286c2030f81142603b87e289d72f445d186dc89d30bac39c438b9cce0e2a22ec09b0a110f16384845c8783037423f401f8cf2122c1e98351003d0ec63a980f507331d441a78882872f0cf45b98664867f110c17f86510bd909c6270862707960cfc4e9406d97a614a418682fe805b1d441e5894d167a027c1a78bd300b229ec495896d107a0d2c1e0826b114227dc250816301ea1b8c10b8627063e11cc29483f70fca1ec45e8802306f6274c040887f0c620b8c15a806d13720f141be802d006209c41d8414d951605321a7c82f100e1d4a04fc04d10662f54127882507960cac5e8406d97a60a341cc8397069e0df40368155013e243a1d6c3ad081913962a8854b0edd133e1e986270ed9117622e8160897b260428f433f929a0cfa252c53b12f50f061a5896d13ee0f02019c033133912767278e58829b399c737814d048d10fe5b9843e821f18e425e810e88e70c7c31389808813101401f8136875b2f4c2da8627063e0eb44c08630815f3c6c05740799e4601e21f9cb3d0bc50ece2a5855103b502be05784330e7a2a22057cf1b17a63cdc2198a9d015e2a221c5ca8b07e50416545820281f703ec08243658e0e197a147c005123107de2da829f056a197c0fb42378c962112107c18b09f5081e0c885d50edd081625b80a50ddd08061da82290ebd06be4f6879680f322bc03c414d9c9e2a220a5ca6314a6133a0a4cb37162a2c2209cc5e7023a1ce45e8411d898a12dc3b940f986b6122c34d40ed8c5a17e2048cb3d115101364a68091079e01341e38a328123013452c875101221e2c2ac4091929a230c026871100b20ba414380ed0ea229640488ad50dce08dc10088130d1a23ac07c884d023a0524026875117a6)) (q (ReplayFast.packedGroup 6 0x1e5e980030c96001c102804b01e60f1c05284b70bba24ec1758191035a16d418f81a90d46110410f80a90ba6170429f808d0a55020e1e380a5096e1774351864b12760bac0c881b3076a087c02585d30b8214fc07981a90506046431585b30a560c7c5e94007979603c45e9894d114e0c7c2da80831402280c0e780230006192c1e78793035a25341758191004e001c27a84db14461dbc29a80510d9e1cc404940079402280c0e780030c960f3c3c981ad0ea2253445381910dfa044425784c3128a1284003894d114e000c05282eb15420834108806b0f79001e1f884bd02be18a4315806b126a001c5ef4111879e1e4c21c81eb1315001e163800681e3000c32580a51796253408e8989065a1d4452184a117a620cc0d688a705d6064418f80f109be14fc201876f005223dc045811081e32f2c4a68bd30b6a0c7c08e8003004603c2088c0510d9d03c632580a513120ccc0d682eb004e29b4078898b079a063a078c83315422034359852b0ebd035e40187490201029e39886f0811f1374489400397a2029c0018833035a2aac5cb8a2700ae0b8c272808e814f2f2c0018bd1014e12cc4198751035a0f1c0788ab50512015c01182e301ae11fc159836302f61232078c833078e06b425985d500ae269c047853505c601dc1da82010c8e18d40c583070be9029e5e88bcb035a000c19a85d5014e13d455a87630512015c260802305c6124c3ab8853051a2f4a053cbd117961d440018335106604444708965051203c41a78809004600044aa8a0100be16dc3b986df17a6128426281a313120c7c201818d014d04460d683350baa015c26087a900460b8c249875710a60a345e9408f8baa1e4c04740a7807e120a047c4c1134e14d2005c3cf10c9000e0018bd1001600442f3408592421462005cbd100062e5c5558833127a1f7c5e583cb035a25340058011023a0b8c00940758f2212a2009c4d9134e0fb428f804b040100465558115019a201c19e400b83322aac066839680072f4400f88331796230c00188030ca613f4171800b09ea1d24362850b0046238c0808703129a05240098165004620cc5ac80cf023a1be401380a705021d7c00887dc8027041c5e983c7096e269c0b283db063e070c013841114560fd42eb876305fe26b42ee400b97a22f2c00186531b1e212470a8e1d089a0b8c27e880308be2f4c58f8b1507ea004c4a6893306d22cfc07d800b0ea2200c28588330d8a0f1c1ed8653096e008c46180750556070c43e80a10d721bcc28787b914a6105a03ac31f1186194c17188031066009c047818700ea021416780bf0e5216da005d05117a238543298d8f07463dac2898e65001618f442481950af63c6c317880308be2c5427e83771ff23cbc41990271efe3ea43a8850b093a39bc1098239137e0e7c33088d30f4621e447d8fa11f161a2c47c851505e5041e1df8a030295040655b81d70826223a07dc023063e0f2c31f8627074e13640408751019e009c45f815f08e6128427d8a44804f012c0138140819f0ad415582d2811f083c0794065863e0f2c31387510681004e388893110662dd420c886105a9000e5e588c317a220cc0328ab715422ad400188e104ba1c0c1c48725169e2d4c1c1811104121fb40e981011131000e5e98bd1179601947bf8e650a2608b427a8aa10746363c7008e150d22000c5458e6f033a06542bd82130f7618f413380cf20a2004c7b580fb096e0f1c4d383771ff23cbc81385b51c9e0fc4544808f08ce196c1d8839f1f1619847d082610f4621e4139875b153a3cdc7918f1a81f73ea407d84671c9e2a2207dc3771ff2409c0fe4013835a1d244538461021a0f1c4d38bd30b6a0c7c26680130a69033e550894d05c606b427a83cb0c7e2d64313811d134e09941da804b0a3e118a032cbd3020e2f445e5883300ca23844b28745035a1dc4403880911aa033c07d82c7059a0a7c1e38833096e269c19e823b0dbe18b43c982e5063e1034095853481f720cc5e58bd100ca23844b281070e8a1dc407d88d48257170408c40fb835a0062067cbcb00ca20cc5e888e112ca05d446a4065820e20cc03283c7096e269c4a681750422037425b83c705c606b42da831f01f60a5c0d5812b0142220442e85dd07f208d2032ce01033a363c00181950af6041c1d18f6b17a2144c73287bb0c7a08b45e590271efe3ea470a8691151639bc1098267019e414410681c7053e393c5448064838f033c8288e01033a363c00181950af62f442898e650f7618f41168e150d222a2c737821304ce3ea417181ad020e0e8c7b58bcb204e3dfc1bb85b50ff201cc123894d0ea220cc5b9880d08ea25ac1e78a0114062e2c5c98985039e251422f850b038d091e7fc8e4f1512119c0fe42358ad213ea108c1ad10662dcc406896b1402280c3c981cf03d71ddc29a4175878e12dc4d380dd04a60b8c0d6863f0cf2062443581eb08a20b9429a869d058e0a5c1ab8c250b820ed45618ac10096028429780f302aa05d4108420d929a1d4413786e5101a11d45008a0317162e4c0e7845f0a1627043eb41fd8caa0ec41cf82c0838f294c3eb40cf929a2f2c08380838ea206b4041829f052e0b4a041c6270b6a136418f852b079602a4041840d117e033a07dc31f0b6a12dc1e380a9010601cc07d84f6820f2f2c2dd8bcb17a6229c25b8bd11066) (q (ReplayFast.packedGroup 6 0x1bd204ac1ef0142120a007c0890006003c4a6858117a22e5c5e5884f0b4e01ac4198023038a2aac513893d01460b8c27880270a3e269c4a2860f0a06025404581e28147160446a8372813b02840f7401b912e057a007c003053e20d42c0867717a22e5c5e588c3109e169c0358833038a162c2cc8aab024a179c4088a27140628040e7825d09260bfc5e9831f008a13442f48341081a1ae40be865d0c1e0b44007819b016e006a044c0890005025e0e882d2811319ec278836f037217241e385a7038a0b8c25b89a70926125c1218344810b169441340838e1a023a035c0030b0225345e588c30e222f2c143865d0ea22214350403182be1a74018401b8046006c171894500d601d64e3815e80d7026c0a9813c80c7135c325832d0ace030a02fc433130d016e02c830e80931e440a3403b879e0f341e48969140e12840f1403389660d4438b4031902e1b5a010ce671e5e3dfc1c58a891e4610cc79b85fb1f16182a00fc4f30305006e02581590a9100466c780748007000c2c0400780960ed2001c0030c96004400d8097000e06b400182dd03aa064413b401b800e000c01181f08023001c11b8002800f001c4b381ad129a0042009c7a50e161c4a008c0070f5e004446a83c717961d1400480210fbe230c555801f17a60c7c3b8801b002618b45b78b6905ea13dc27d86b90fc205ac32f8781010a1072009c0071556004c3d08b3d115220cc11d401b97a60c7c3ef8b3d125a1a4c015835706ba05e44da8155124a05943cc4011800602946c78013000e1ebc0108d79179608b4700801f106600c45b98b6f16d23fe4041819d0f7609140ca8633155638542568a8b0a0a3c6c31790510f422cf445489711ed60e8c7978833204e3dfc7d48751002218942f3856f09f2006c733814d171e04d445283c305360e7c08486611e460ec44698f371f163e8447d88790ed63ffc0b6875b0dea393c25440318f422cf44548aab047500ae2488bd28027001c3d7801311aa000c014c67904e1004e0018bcb05ba189c1e587df00522dcc5a8811d002500a60038971003e2cf40018645014a006c09a8bcb05ba189c01087df118620cc5e9802b096e17bc0e686a30d72208c48785a10ada0cfc081860d005100ae18f86270796213c3d08b3d11521f7c4618aab1066017c008847d14a6298c2818b650d460e4435c8365023e1682014c251062d00864a68007155620cc5ba800b00060dd45e5810d114e1c440d787df11862cf445487a10a7a1f2c427862705ba2f4c245831f0d2611941ef840f0042230c59e8103066100860108521013a018c306827a8043121c5e9869300521a740af81fb0b8a06142a383df0042194413e8049062a1aa2014cbd3063603ac05c80b7016211a45078436804b25843f5401b85ee26d42628ad2800f2f4c00380030c96064400f88330036230440182dd1796194c4b2806b07b600ac01284471352016c0658784804b001c00f800300362f2c0c8864b100601ac3298029004a0fd44a685d6804b200c00184fd0ca6007c0c8864b00d600a41b487450ee20c7c4608833004a04ec27a845502ca1c0c0198a2b12b21044018803a804b000c0c882dd0e8a1dc427e831f118220cc10f83b506d2022427a84550e0628ac01284108113200c238402b8556070c05180888053008c16e864b032204e408b802910a21da415884110f7a044c38b4025804a00ac1be406b9066200c4b288e511ba1d143b885070ca6230429387f5129a2a0c52983cf14060cf40a488ff0e32134c08087cf14ae20cc4b18145053900ee1ed81c3063e192c2eb83ff06fa1da43e1803b02ed006e00380030c960644419806b019e01ac001864b003608a411280f28037006c003800305ba06cc09483b4819f033c2238bcb11860dcc16e89a900b6032c3c240cf8006192c0678229044a03ca067c00317960b740d687b30b6a17042e983b51186122c1e38833063e044406782c7059a046407f40cf8b6a07e200dc00300d6192c0678015003603ca067c5b510662f2c00188c305ba06cc035864b0322033c08383b501ae04462e085d3063e122c1e38025006e1044088877d02820cb429f815f145606a4145819e8283192c21b80a30f99044618f844101520bfc0d4828b011a032c2b488290399035e00181b310662f2c16e831f00d6122c1e3837d01ae03fe3be80fe820f0f1c325869d041626c446c84dd014606d436740ff83f61efc086862d0819035e3f086a31125033e09c88f280d7000c003892f11aa25cc3fa83cf00d501fe099898480d716d418f82dd0c9606440528793179620cc4b28373035a02243de829700fe01ac3fc815e800f2f4c00f8003000e033c25b80a5078e17745e58803014a192c0c8883300462534023875105aa114407f86730cd60ad4438823102f6035c51140cf97a6001c401894d0292000c1758191003e20cc0888bcb0ea20b5406782ab0996142c43988e310de041c06b856f06060cf4095c6c70341044600384fd063e253440188c100060294325801f10662f2c3a880f106d2288c2eb83f702020fd41e88703098a28ac297898881e3008c1758027014a192c0c8813903b6014407884db09ba1b3c398827f11ea024c44d40f185d606440ed805110060b3c41982d50ea20294325846b0be21cc426588f510de21c4033817b027e035c26283030945) (ReplayFast.packedGroup 6 0x23a06bc06102e1033e35c80448193239c54281ca818722243e440bfa04e184205dc94d0f5901be03788c6816f02dc54840b989861c8a05bc45308ae2f7a047c8d3011d02c62da88ca81131a04044408780d2021a051c22d0d1d023e38e808e812f0ddc03e40759ffe01d204acf1b1149023e34088fb011301a44f0808782e2407c3088060810b09a4341408384d2404a03ec8790d0501d643c901280d71eec3194069a0a21a22032d0510c2d0186828861480b70354284404f8b862f32012c2770049003e0078bcc805b00b45ea404d905610fa023c66d021d00f61038bcc807708bc5e6403596e602fa018c4c9048a12e2013c4d70b920212012c21d04420da4474401989b61b3c398876480272f4c2da836700e9004612a81aa801f17540d68426800b22d4136872c8007000c26b8004801301440de40058006003c16e85a7000a071432580110012000c008800f08020b7400281c500c2004c12582490a3500262ae877f0a2e00240b9801304960b245e940118006003c16e81c505620044009c5c90322018c2808116801f2f4400185a7038a00443bf8009800a0d4c41285810022000c0e2800f17961d44550896b001625344618bd3063e0d641af82a908ea20340048a03140213140e78a45117a183c430887b034a067a008c82500062f2c3a888c3004600140e28677053e0a9c158806117aa2dcc2e4876317a6186c0098aa108ea20340058a031402073c14488bd002221b40aa873302c608ea009c08f0a2e0e32008c09311021ae43ed875900622b144b583ea801f003c001867b09e1003e02380030cf613c4002835317a2000c1b6836f0cf6025c1e3839b12b22f2c2378008801b124c0794009904a008c4068aa1140225ac14480690421001642780111796001401a800f000600340088bcb004a253400c806515060bdc2c08009118620cc2008bd3063e2cf44d78925004e000c007800d00222a0c5e58025129a160417b801900ca10045e985a5167a26bc490831f10661f1446180470d56122c35b8aab0026200c2db852d0c05009e1a487ab0cb21d0c5298a63004e1ba436882f90f9e23745f086ed028604d43f9865d104100d6001800f0c960b7427880470146070420a842317a6092c1644019800600144a6800f001a00445418bcb004a0bdc2c088c31066008c2d38b3d17a600ec4d7831f006a2f4c4ec831f0006169c2c08833001e10043e28bcb0046071402381e9104e122c55586290b7a173400c82c7017500d619b83490b0e183c32b802b0e62222c0aa80870d72022c2088a2a804b0b7400181c500b500165e58003001e004416e867b053e0ac45e980350006003c0068bcb0022160416e8005129a009201ac64b007a070401a8422807b003c001864b0b9200442c082dd007a13fc46a8372804b000c33d800906d62f4c18f82b10cee2a0c41981c506921eac32c860f14c6280401386e909621f3c55982fb016e237402682f90326110c22382f7022e1bb42c48384800b0044001800f17a61604158829f038a20d4054803d111625345e58bd306d620cc01d831f0cf6169c46183490c1e195c3be8379081a28ac3168511023607dc20e800502be022c0aa83330b0d00465e5800f0b02000c16e88330046071401280111795009627689b10b92192c0c887630dfa15744be85a7004a200c03e80f0804b159401185c90192071402785c90192192c05282dd0046071414f82b10cd200c401288f4809f253402784af128a183c5e9865713b21cc416c8bde809f192c16e8a6d009e262c1e6818e804b019c142885b095e1c32008c003001e018c0c8864b0802160441987c5014a003416e80230b4e0fc44be894d167a00441e78a031402073c03e8025088e0bfc025c04b0dfd009e5018949012900465038a410ec22f4c01d82ff063e11f2007c00f0ea22f2a007c00f17a200d400181c5004600442c0883305c6009c2e4806b179602245e58003038a008c008858110660b8c013806b0cee19ec33886690b4e2f4c18f861b0106253405c408383e6183c041894d023902264a680890b4e000a044c59f17a60c7c30d80fb017204741ce80b1010618ac04440b98b0220cc501800f14021ba402686d1079e000c008806b063e17243b181c500462f44171802705fe025405b860f128a26144d3864d02020b6a05bc3cf11821df4076840c810717243b180890d8219341f589850b2e0f3404d8757027e01440a8814f01060552044c089093d02c63238536812b1d444198a0314020cf4374804d00c9022622e840280cb2004447401197a22f2c007858100d6253459e8bd30006213c41981c510060b545558011161e207c43d8064802320cc401848f00fa04aa007c0891f5239945e885131c0206743dd863d0006169c116806b07463dac7fc81c51efe2f2c6bc8245032a15ec007900b06ee02c40078003201638040ce8d79048a06542bd8bcb0b0202247d48e6517a2144c3dd863d00d60e8c7b58ff91efe19dc15382b120a206ac5e98f1b0c5e393c72c8e6f042622941cf866111a6004446a83728023000c30d8377045a144c01180951e5e385400840b1929a028c70a84ad05c62a2c737821304ce2f4c78d85c7114a3cbc72780fb073e414433088d30023091472c8e6f07463dac7bf84ad1512119c03c8f231f163cdc7d088fb0b2a05b43ad8a9d0022)))) (q (q (ReplayFast.packedGroup 6 0x6b407888df0905002e5e68bd50016093c41586f080172f545e5800b00a6009c0068bd500a62a840b54053860e002a006cbcd00160c1c5ea800d179623444a6847b01962f5455b8ab5179623443888a5913da240406a841f101629340a2884d0292047c1ea402782722534069401b814e2f42006cbd31796009c060400b9af218645e68e15014606540358e911e36098c5ea8143001a3ea44a6801b1c0208b42568a8b0a0a21d403983a31efe3dac6bc8619179a3854051819500d63a4478d8263003608b470084ad1516141443a88a5073e19840068fa902863cbc8058bd506ee018c73286db1e4601e40a888fb04f21a0402f8aa11e363a446bc8619179a38540518195003608b470084ad1516141443a8f6b00c61b6c03c815107463dfc0358263114a0e7c330800d1f5223ec13c8e650112144c0a18f2f05c6402c5ea8bd316e625ac00588fd00a622d46c7821b1c9e01c412f806480bf3a447bf900b1af23fe44f08e4f01f6053c02f4073a04e01fc550902707463dfc7b58d790c322f3470a80a3032a01ac7488f1b04c608b470084ad1516141443a88a5073e19847d48f2f17a6402c5ea8b730dca15cc0398f2300f23cdc0a88087130e2a7405a879101162f3447c8e151af23804256822d17960d245318e4f1512399c1aa86cb119e0594311408b9b1e393c54a407fa0163fe41bb817280e708b47488e4f0a1901964c3814d00c9014e00b8bcd000e261425782e311fa026c2e482e7035a125c057807f025a04840c682fd001208ac086808b10c602f4063808d126a19a415e401b801a25347d481431d223c6c5ea8bcb00a62a840bb8d8f00e62f540298aa1003501ce813808e80a700347d481431d223c6c0398053204e03e4006894d00a624cc1b48bcb17aa1d1c28388b3067a0f3c1818193015d03e66c7808f9ff20ddc7978f6b17a62f346bc86191c2a028c0ca806b04c6402c1168e4f1cb215dc43a88a5137e04241cf808f0f220562057cbcd05c606b400384950ede0bfc099812f0bb9014e039801b979a172400684d70ec62f4c2d2861b038a3fe41bb8bd5063e2f2c4688fa902863cbc1d18f6b05c635e430c8e15014606540358e911e36098c7bf900b000e125c00d8e4f1cb215dc43a88a5073e1984469868100c6399436d8f2300f23cdc0a888fb13c203ec4c38a9d015e1e444cc80531b1e2f2c3a3850712e622cc19e86571426059c0794063826e018a079c08b02a901ce5ea8bd3063e25345b981810202043c2b98a03048201cc044cbcd17a204dc3784073979a07145b9800b12d62f2c46882e3000e125c00b816f130a12844a28305083d00360a18bcd05c62f4c7488f1b17aa2f2c24583c7096e03e44d3894d204e01cc5e98bcb01f2253418f810111a212dc1e389a7001a13d408d400d97a603e44a68bd5063e24cc1b48bcd05c606b40068007092a083a039ce01045a06b4003816b16e62a842ba857312d61e4c079800d0d3a061c2e985c10f2a0fd4044883b063e01cc45b82c7059a15b408c81a4811338546bc84ad179a18640518a8b04420e8c7bf8f6b032a01ac131850510ea22941cf8661201602246c78a83025e1b64012411b89162f342da800702da0fc44e240899af212b47278f2f17a6080c3e08f2300f23cdc0a8811b0111050e5e682e317a6015c26081ad005e1224078827f02860bb20bbc65908a905d645c8bcc82e7042472788c882df2dcc005849a82db2f342da8007133905ae5e68bd30b6a06b41e383db04a612dc00389a7068a02840a18443015223dc16682c70ba6170456141698fce2e8c5758b3d15321dea0b2c70b0fa105764ed814f979a38540a7415980a614320a9c54d0a96176a09bcbcd0492092c0e484ed02a9006e0b4870b0035039e1e5825703a223b419786a481a3069c09b80e7034e1d4409b80d11119052e0a5900a82a33dfc1d1871c829f08b4462414d9efe0e62043c37711f609e456c8086826b0cb43c9890d1311018e5e681bb014a0b7c32589bd000e072400b8063092e20e413f815f021a237c04940c197aa04d418340899ee60984060808882972f3402b82e3098206b401d800707662612047cf6b0d16402c1bb808e80cb400456c806482870f34121414197aa2dcc434413f8e161672003c1ad000d04f646f82e3057d03067bf83a3018104ee06f874703e104de0e7837281630f2c31f8bcd00ae0b8c2448876809709b40584015802a012a071cbd103220b74320805c80ab06b41a8805501c6168a06acb6d0ded01061948766807f00fc0208136816702cc18e840c813b0a6417180d5013904e655b81d70e9e296a08bc74f022d04d64f68aff01a60eac0eb412b81ba101a094c0711ee5046e797811a824b0f6c0c7411b80e22a743c882d6822f1d2c1b040fb9ff20ddc07d40f9878e19ec07c4065a0161a14806902100ca05c43cf8060810740040414087810a021a089c9f906950446342816e82133dac04a8108821f2f5450085de821b055413f8a1082130ec41cf808e820f0b8c39340078452001a006c1ad05c61254006400785c6001a047cf7f0746023a080cbd515420402081cb7510562e5c20c4101903a20145ea8b73103a1ffc11d40ff849e20ac21140fb9ffe407c31d806508b201840b840ed97aa2e640768bd481e30b8c15940ed93f22252075cbd513f22aac0ae408f8cc2) (ReplayFast.packedGroup 6 0x1a5c070401d97a2002c4a68b3d018e24ca007cf1b179a2f44748800b1af218645e58e01045a09143ec887500ca3ea4010813b001e2f5455580691ed6007447d815100f20e2c70a84ac803b003c5e6802100162f545558bd3003a0f3c44a864d07922f44052802f016a09fa00ecd791c0209147488bcd045a3854256838b00422f4416e81f50c32007478d87d910ea22941d18f7f1796003c09d806500162f5455580691ed60bbc7d4867517a60ebc733894d12e20fd42608057029601843f78f8714ea0b1401e864d112a010404c81471b1e25cc18687b51c9e057201ec4c110360e5421d400f97a600845e68bd103120b740fa83cb035a175401e800f00ee112c1d0842c804301947d48e911af2186470082450fb221d45e6822d1e363cbc4df802117a209343788bcc80433854256804911f6393c01040499d2235e430c8e01048a1f6443a8f2f137e0e8c7bf801d114a2f34116800b17aa2aac70a84ad07161cfc031840b022a25347d48bd105ba399c5e58675014a01245e880a500162f3416e8bcb0e8e22cc1e781910c9602bc2a68153131204cc24440499b1e01245e880a517aa002c555894d05ba2f2c52c830713da217c03480f71496225408e80df00021d843268543086a1de41e6815480933dac0248f870fde01d47fc883b000e192c07f81350f7a2dcc32883fa80cb2f340328bd280eb01d404b8377016d023e245808e818f13d45558bd5049a277a047c60f0a8101a65ea89031109018656c868500d205c403080871156023a038c07117a902fe1f9800a817b139c1f1873680fb278403e80b680932f4c6bc80b9009229d205ccf2f025102de034808701ad02d6398877880ef174417084be80df1a14047807700de05c2050c06f00ee096a04dcbcd037e03c204ac1b7200212aa047d021017d021e80f80be80ef409c53e4069a04e01a2037d0270c25018e30f866080bb2a2c2824053947e045a028c21700b9011e33c812a804f174c023401f84ce0252008c67901dd002e008800b179a2f4412686f08023002c5e98011003e16040138bcb0256044a013cbcf003e00440058bd307ca009c03b808e803f2f2c2c0801f0226002c5e9801105a6095c12a8050800f001c5e6405181ba026a00fcbcf003e2f4c18f800b00220f2c4a6818900a2002c5e98011031216040138bcb079625345508b7316362f3400380530f361e5417185fd092a1f6c3fb80ce80a3189c26c85b5004a148a00fc00b00220f2c4a68bd30312018c5e9800b0b0200445e7802700a23ea46bc8e01048a3a441d1863f1efe144c4158bcb129a3cbc30c80870c1a17f412b82550dd609341c78e4f0d96007c39581e5012a3dac03783b10cc2054447d82791cca16045508fa91efe00448058bd31af22f340a782e3035a20b44ed90271e4a1c6c4c38ad90222053405084950f2a0fd418f852a81433cbc5e983bd14be3c6a043cbd3001600445e780270312014a031c627063e13642da8523004b159426c862707da18fc5e6800705c606b44c588bf05fe02e425785db10b224d429c8024803f2dcc55083cb129a1c4452c888500c61fa200ac1bb057621ac17185c9027a007c277818d03ba088c00a805900fd014e31f8bcd000e0b8c0d680b9057e0aec04588df003e08cc0c6875f03ba049c110405181ba11441ab835d03a20afc1718bcc80232f2c0058581002219e4089401180162f3c2c08609179a1bc40288bd3063e002c5e680030cde199c2c086090bfe181430385f700a606b400380110ac6261404588df095e021c07440518b022dcc0058bd3179a000c4a682e30cde199c43586090bfe181c2fb8bcb035a001c04580510466063400f815f130a0bfc45f84af023a176c42c89ed004a219c0ee893506760ce429781270edd01465e6800717a6002c171866f0cce160430485ff0c0e17dc5e588df010e01444358bcd0142024c34e88f7184a17043438119098a2164012405182aa058c02883b5091208944c2811d13da280c50080a710c5022e5e682e3066620e40ba84890b82048c04540a78d7228b2051c3d714f62524520409b8f86114203bc3cb0c7e095412b8bcd05c60c4c2ea805709820cd419281c300ee0ed415083a4811f2f34171831303860ae407888de801b0c4c006408d863e189c2da82cb005e0a42045c0870231022618f85230aca16d45e6800705c612f424c8704810f0b1c552407f8c7e22fc3af82ff098221644d740738e9e223a02ec0031799009e0018bcc80330c6405b400b9796002c5ea8113179e009c0058bd513ce0c245e58019156a01fa00cc02700161e1c5e88bd513ce01cc5ba8bd3112a0c2c49c824f17a20b7c2da8bcd000e0644129817f00ba00640c78411062a0fa41f7832702bd01fe52c8a7b129a107c52640739796009c0058a7b17aa279c18480730afe107c35a407397aa2a84481402797aa2f2c00580270225012e45a804a804f2f4c5e6807304a6009a039c073179e002c5e68bd3063e122c07684f50b6a001c5ea882b173227e436081e908ee12f2039cbcf17aa002c0ff882b049e1bc45e6402787b62f4416e802680e327d454b406597a20b7c05284150c9612dc37882530429009e013812480c727b448484250892215a004c0d90011017e46f82ad0355014e2da83f0804f1cc4491400b80162f340018bce8017002c5e7400d979a)) (q (ReplayFast.packedGroup 6 0x140088019104a069c5e6894d0002200c36682d5013e01cc1dc80be80030014008801d003225345e58bcd034e002c075875117a616d40d68029063e189c165800d100e20240e7800100260f5c5e58bcd104a002c075875117a6009411f804900aa0d44073800f0041004e1718057002600045e980db052a122c2ad84bb02aa009c204401384d6228430784c5003e00dc1488155007e140a006c011001603ac00e862717a60c7c0148bcb000a00644128bcd035a16d44a68751118628a400982e9005e015c023808d04d6003430784e703ce23b4186801f03a20da417e805b03be02ca009cbd3005200140088019129a2f2c3a88a5904d60d4406886b5098a230c3888043179a06b42da8023020e0e0401c8012805300745e985b5000a00444a68bcb001603ac3a8842914f60f2c321809109b20c7c313808f005612f2012c4e3026100665e88011003200945e840279796230c5e987110086007a012c00b005203aa00fc31f0b6a007a00cc0111796044c00c401f942a1a6200cc00b01d60f2c00c401d9796001400587510022007c0d38199003a009440480a2804b002c54c81e0803b0074008800b01d6011c5e9401f97a2086400ecbcd00162a6400280111796230c1d48b3d129a29ec495845b019a027c04880fd07ae0074412805102d217ac3698ac715960f1200ec011001603ac5e58a99000a03344a68091047a2f341d480270852016400e4019849a0caa008c00500062f32007c09d083629fc13a8528801b09ac52c860f07590016007800b000a03ac26c862717a60c7c5e682e3001606b42da800d0a4612941d48533142d003e002800b01d6003c006cbcd00ae2f4c01781ad03120b8c00586ad0626026c006803b000e131c15283b5027a237c148809302be14ec113822b0cde0062007c00b167a2534002892b14f603f41d48059001e05a45e681ad009a0b8c0758bcb08da0ecc008800113ee0394477870902c20f2c190870b005a20c4127819f11be1f1a008c00b179a06b400283a900b20b8c1d9846d00162cf44a68005125629ec07e83a9001e013454c80eb1796069c5d18aa7079603d408585bf02ae29743bd862d0fa62ba435e8709027d0016005800512ce1602002c0111b1e003c2898e91001635e47008245000a2f54555882b172e15bc00f84c11c9e00944cd80310e0222d41368e6505be01040fa815e804b007c0028bd50016003c415814110863fe4748856b1c0235e45e681ad00162f545558b97144e052c1d18f7f1ed6186412281950b5a15dc43a865505de24f42b78bcb07620544130807d11f63ea40298032803f003c6bc8e01048a144c7488bcd1c2a08b42568e4f020a266c007800b000a2f544218e0115563a440a08115140a25345cb882b127a289c0088d8f0a260e8c7bf8f6b1af21864122819500d62f341168e15095a017443a801f05de3fe41d8815104c22f4c2da831f00162f2c003856905fe13ec0a98fa911f601d43f78f870172276c16b814f116a012c73285350a8a029409a40058b0202c45e9800b022a28145e680631f520e8c7bf800f10863dac6bc86191c0209140ca806b045a3854256805d1d2221d400f82ef006a3fe44698627063e25344b883f5079600446c78513004a19bc30280811c9e04144cd83b102a223ec02789e1007a3e1c05c800505ad00965e9800b006a0c7c4a6897107ea0624012404f97a6275c0c4800b12ba1294044403d87461fbc39d806f0ad64072012c3cb004a25ea01ac00f0016210c5e98115129a25c41fa8b3d16e6246c5008a03006a18142ff8c370cde189c18f8a05179a25340c483cb000e14ac045807f008a017c07a80a6806b002c78d894d12e22b345e98115140a2f340318fa91c0235e470a84ad045a0fd4007882b108609140088d8f0a263a445e580611c9e1b2c4cd80350e16030a01acd791c02091430c8195095a017443a8f6b076205441d18f7f00d6007c17788fb04f23cbc39f800b07fa189c5e9831f07962f2c3118a751f0e1fbc042803517a635e412f85e51cc900d60a68083010e028480e84d90bca14ac732848101290046008800b12ce1602008cbd30b6a0c7c005800f01922f2c3a38b3d129a2a0c3b8803517961d1c5e98771150625340088bcd035a018c077858107962f4c29481ad00c60b8c2da831f007a249c03d806c806b2f54555884310562e5c08a8bcd12be289c49e8a0505c60bc44c086d5081a1ae434e8445088202a445b82cd058e00d402b804f0bb20bf201acb6f001620ac5e980ab0b3605f401a4011979a2f4c007800b028206b403183cb153203245e58747129a1dc4372840b00220d242948405162e2b245668a5301521ae438f843080c70b8c33c80dd08a20d1c3c682550f8500465c1800f17962964388800b02822a64064874717a62cf454180bb081628840088b1701ba011c5e680ab0602065c56f4061845a393c082404994fe2f2c3a38bd307b20f3c148832504ea1a9a019cbd30b6a0c7c2458351129628c4019837e807b2a0c4a6800b167a0f2c00780c917961d1c5e98843069220ac08a8973080a14a4459897114c6281435c86a316a20fd405585c4806722dc054400f8016003c0758bd1049a1bc45e6401d97a20b740d6854717a60624126800b0322038c26383b50ede10bc34e85330361003e00e800e804302f41e586790066) (q (ReplayFast.packedGroup 3 0x2001c00317aa2f3c006882b00162e5c0028141155624f449f8bd3063e00045e680090b56005c30d800709ae0c44022898301e500360008bcd17a600240008bd30c36006a002cbcf0016000c5ea8aab02062f44052807116ea2f2c388800117a616ac0dd82df000a01a40608a5913da16ec4a6885f101e1d3c06f82c3106e157c08e85930ce219a42cc894303b2227445b88b10c9a1ac4191895304f6019c0af80ad0cba07b42c680c50a4a15e40ad400597aa0004005858513da0f9a001c001179e2f34001867717a600141ac835f03a2002c59e83cb12b20052002cbcd00022f4c2d586770a3900065e7800b1796) (ReplayFast.packedGroup 1 0x1800100162f3c002867701d500160058005179e03ac001400580062f4c00084e1179a07145e5800506b60d7c1ac811303a20eda002cbd31146))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800080090000000400000000000000000a000a000000810200090000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800080090000000400000000000000000a000a000000810200090000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800080090000000400000000000000000a000a000000810200090000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [28, 31, 45, 52, 59, 85, 87, 101, 103, 174, 204, 207, 219, 235, 250] 0x4000800080090000000400000000000000000a000a000000810200090000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j11.mp hpred)
