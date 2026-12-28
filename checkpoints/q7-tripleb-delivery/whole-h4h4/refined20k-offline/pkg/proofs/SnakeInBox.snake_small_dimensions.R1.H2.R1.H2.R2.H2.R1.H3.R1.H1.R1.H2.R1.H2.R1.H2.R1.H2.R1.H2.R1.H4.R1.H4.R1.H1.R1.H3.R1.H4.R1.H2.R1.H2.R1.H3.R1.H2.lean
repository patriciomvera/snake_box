import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1c234467891)) (.fork (leaf 0x1b617c2d84b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0xee19c1b827)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1e61ec39853) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xd2d9e33a)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1c237c6789f)) (.fork (leaf 0x1ce19c23827) (leaf 0x11f637270))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xb2d5e2ba)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x14624c41803) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe615429843) (leaf 0x12a8a4)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x10915f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ee1dc33837) (leaf 0x146685286))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xe05b924c)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d239c63867)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xc357f2fc)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1a228448889) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xfbdf025c)) (leaf 0x1a23346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(prev h 0 6 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1742d84d) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0xee19c2b847)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1121ef)) (.fork (leaf 0x1ea1d439835) (leaf 0x14167b284))) (.fork (.fork (leaf 0xb212423809) (leaf 0x12589a)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1da3a4728a5)) (.fork (leaf 0xf61bc3686b) (leaf 0x126e46274))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xbbd702de)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19a2b44688b) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xf3de0258)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1c23746d8cd)) (.fork (leaf 0xee1a433863) (leaf 0x11762744c))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1be35c678c7)) (leaf 0x1c22844e899))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1fa3d4728b5)) (.fork (leaf 0xf61cc3585b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe65c5250)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1d239464869)) (.fork (leaf 0x108a0f) (leaf 0x13f84e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xcad8e240)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x13a2540e815)) (.fork (leaf 0x16e2644b893) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1308b0)) (leaf 0x1de37c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(prev h 3 3 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 15 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 7 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 103 [99, 111, 119] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ae35469893)) (.fork (leaf 0x1b616c2581b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x7a0ec1a833)) (.fork (leaf 0x17a2744681d) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1e23bc758cf)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13d673282))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xd65a5348)) (leaf 0x17e2f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xe21a433849) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0xb6d66234)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x10ea1b)) (.fork (leaf 0x1922a444809) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x12b8a6)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xe61ac33863) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x17a2ec568ab)) (leaf 0x1822844f899))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fa3d4798e5)) (.fork (leaf 0xfa1ec3583b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xe35bf24e)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xfa1b42682d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xc758723e)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x19222424809)) (.fork (leaf 0x16a2744a893) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xfedf625e)) (leaf 0x1da3746684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(inc h 1 7 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ea35469855)) (.fork (leaf 0x1ba1742a81d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0xee1cc33863)) (.fork (leaf 0x1be2fc4f897) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee3d479873)) (.fork (leaf 0xee1cc33857) (leaf 0x1438d6))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xdd5b324a)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1d61ec3786b) (leaf 0x13c848))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xbfd782ee)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x6704e)) (.fork (leaf 0x19e27c4788b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xf7de825a)) (leaf 0x1d636c678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1ce1bc33863) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ba36c6a8d3)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x129822)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1d632c5586b)) (.fork (leaf 0x1e61ec3a873) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xced96242)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1422644b889) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x103e00260)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 4 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 8 6 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 23 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1a233c48851)) (.fork (leaf 0x1b616c2984b) (leaf 0x10960b264))) (.fork (.fork (leaf 0x760d419823) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ba2844e81d) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13be70280))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xd4da2246)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1be36c6789f)) (.fork (leaf 0x398370680ce18823026) (leaf 0x12163b272))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xb4d62234)) (leaf 0x10d1a7))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1141f7)) (.fork (leaf 0x15224444809) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xee5d5254)) (leaf 0x1ce33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1021842e859) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1be35c4f897)) (leaf 0x14227c4e891))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xfa1ec3986b) (leaf 0x147e88288))) (.fork (.fork (leaf 0xda14426845) (leaf 0x12781e)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfa1b43582d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x11f80e)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x18620c21803)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xfcdf23e2)) (leaf 0x1a23344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 1 3 (by decide))⟩,(bitC h 18 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 17 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e636c698c3)) (.fork (leaf 0xfa1742a84d) (leaf 0x10e615266))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xee1cc2b853)) (.fork (leaf 0x14227c4781f) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x2023c4778d1)) (.fork (leaf 0xf21dc39837) (leaf 0x14267d284))) (.fork (.fork (leaf 0xd212422809) (leaf 0xdc5b124a)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1da394628a5)) (.fork (leaf 0x1d61b43582b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xbdd742e6)) (leaf 0x15a2ac4682d))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x87)) (.fork (leaf 0x10f18d) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf5de4258)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xde1a433847) (leaf 0x13783e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ba36c668cb)) (leaf 0x15629c51883))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f23dc798b7)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xe75c7250)) (leaf 0x1ca31461845)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1da3ac658ab)) (.fork (leaf 0xee1d439863) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x121892)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ae27c4b893) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x102dfe260)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 3 7 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(forced h 2 1 (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 15 6 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 23 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e6354698c3)) (.fork (leaf 0xc21742d81d) (leaf 0x1338b6))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1722d41c835)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1de3ac7386f)) (.fork (leaf 0xf21d439835) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xd85a9248)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x2023846e8d1)) (.fork (leaf 0x1d21e434867) (leaf 0x125643274))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xb8d6a236)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x2023f46e8bd)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xf1ddc256)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xe619c31823) (leaf 0x13683c))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x17e2ec5b8b3)) (leaf 0x1c22844f891))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3cc72875)) (.fork (leaf 0xfe1ec3983b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xe45c1380)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x1d239c728a9)) (.fork (leaf 0xde1ac3382f) (leaf 0x13466127c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x120810)) (leaf 0x17a2d452835))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xda1341680d)) (.fork (leaf 0x16a2744c895) (leaf 0x14e86c))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xffdf825e)) (leaf 0x1a233c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 11 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 2 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 18 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 14 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 22 6 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1be35c698c7)) (.fork (leaf 0xbe16c2b81f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x720d412815) (leaf 0x2023f44087d)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ee3cc698b3)) (.fork (leaf 0xfe1dc33837) (leaf 0x145683286))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xdf5b724c)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1de3a473867)) (.fork (leaf 0x1d61ac3182b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x11e80c)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x610a212422843084)) (.fork (leaf 0x12223c46889) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x12e8ac)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ce19c31847) (leaf 0x1388c0))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xb0d5a2b2)) (leaf 0x3482d0560a814a28842024))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x20220438841) (leaf 0x14785e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xea5cd252)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xd0d9a244)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x7a0d416825)) (.fork (leaf 0x1b22844c889) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x105603262)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 0 2 (by decide))⟩,(low h 82 [81, 84, 86, 90, 66, 18] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e234467891)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x1328b4))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1e61cc31853) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x123896)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x139842))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x11a804)) (leaf 0x34c3985b0ae15029c43026))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x18628c41803) (leaf 0x148860))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xed5d3254)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1b235c4c859)) (.fork (leaf 0x10c15f) (leaf 0x1358ba))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1ba3544e895)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1021e43a869) (leaf 0x144858))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xe0dba24c)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ee39c63867)) (.fork (leaf 0xe21b43582d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xc4581300)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x12620c09803)) (.fork (leaf 0x1a625449883) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xfc5f13e0)) (leaf 0x1ba3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 83 [84, 87, 91, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e635c698c3)) (.fork (leaf 0xc21742a84d) (leaf 0x10de14266))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0xb215c2a853)) (.fork (leaf 0x17e2844f88f) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x114a27)) (.fork (leaf 0xfa1d42a835) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xa212422809) (leaf 0xdbdb024a)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1d61b435863) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xbcd722e2)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x85)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xf4de2258)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xd219c31827) (leaf 0x11862926c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee39c6b8c7)) (leaf 0x1c22844e891))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23dc798e7)) (.fork (leaf 0xf61cc2d83b) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe6dc6250)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1de3b4758ab)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13666527e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xcbd9031e)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1025fd260)) (leaf 0x1de33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 12 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(prev h 3 5 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 7 7 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 23 4 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xce12423843) (leaf 0x124898)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1be33c4f85f)) (.fork (leaf 0xf21a433849) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xb7d68236)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x2023f47a8dd)) (.fork (leaf 0x15623445883) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xf0dda256)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xd619c31823) (leaf 0x11562326a))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x17a2ec5a8b3)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ea3cc728d5)) (.fork (leaf 0xfe1ec3986b) (leaf 0x14968b514))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xe3dc037e)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1f23a4738e5)) (.fork (leaf 0xe21bc3582f) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xc7d8830e)) (leaf 0x3642e85b0b416628849032))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0xba1340e80d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xff5f725e)) (leaf 0x1a233c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(inc h 2 2 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 18 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 14 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 6 6 (by decide))⟩,(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 22 5 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ea3544a855)) (.fork (leaf 0xc217c2b81f) (leaf 0x110619430))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x2023c440871)) (.fork (leaf 0x17e27c4781f) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ea3cc69873)) (.fork (leaf 0xee1cc2b837) (leaf 0x144e82286))) (.fork (.fork (leaf 0xd613425843) (leaf 0x12689c)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1d61ec35863) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xc0d7a2f2)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x79072)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xf8dea25a)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ce1dc33863) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1be36c6b8d3)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1021fc3d83f) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xe95cb252)) (leaf 0x10f1c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1e61d439863) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x122814)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1422741081d)) (.fork (leaf 0x1422644a889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x131832)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 16 3 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ae354698c3)) (.fork (leaf 0x1b616c2981b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1622b41882d)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x141852))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xd5da4246)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12263d272))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xb5d64234)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2023e47a8e9)) (.fork (leaf 0x15226444809) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xeedd63aa)) (leaf 0x1111c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1be36c6985b)) (.fork (leaf 0x10218428821) (leaf 0x11462126a))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ea3945a8a5)) (leaf 0x1c22844f89d))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1f23d4798e5)) (.fork (leaf 0xfa1ec3983b) (leaf 0x148689510))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xe2dbe24e)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1da1b43584d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xc658523e)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1322240c809)) (.fork (leaf 0x16a2644a893) (leaf 0x14d86a))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x12f8ae)) (leaf 0x1ba3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 1 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 17 7 (by decide))⟩,(bitC h 34 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1b235469855)) (.fork (leaf 0x1ba1742a84d) (leaf 0x134838))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x20238440861)) (.fork (leaf 0x17e27c4b88f) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023c4748b1)) (.fork (leaf 0xfe1dc39867) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xd214424809) (leaf 0xdcdb224a)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xf61bc3584b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x11d88a)) (leaf 0x17a2b45288d))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x5702e)) (.fork (leaf 0x19e2444788b) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12d8aa)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ba36c6689d)) (.fork (leaf 0xee1bc33863) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1be36c678cb)) (leaf 0x1ca2a4528a3))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23dc738b7)) (.fork (leaf 0x10a17b) (leaf 0x14685c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xe7dc8250)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1da3ac5586b)) (.fork (leaf 0xf61d439863) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xcdd94242)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x150870))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1035ff260)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 15 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 8 4 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 23 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b635c698c3)) (.fork (leaf 0xfa1742d855) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x20230440841)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0xfa1d439835) (leaf 0x1428d4))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xd95ab248)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1d21a433829) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xb9d6c236)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x15a2744688b) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xb215422815) (leaf 0x12c828)) (leaf 0x1b633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xe61ac31823) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1da394668c5)) (leaf 0x1822844f821))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23d4728b5)) (.fork (leaf 0xfe1ec3583b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1288a0)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x2342681d01e03806c0900a) (leaf 0x1e23a472869)) (.fork (leaf 0xfe1bc3382f) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xc9d8c240)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x7a0d40e815)) (.fork (leaf 0x1aa2d44e895) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1005f93f0)) (leaf 0x1de3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 11 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 2 6 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 29, 77] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 7 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 22 7 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ae34c63857)) (.fork (leaf 0xfe17c2b81f) (leaf 0x11161b434))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e634c59873)) (.fork (leaf 0xee19c2b837) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xdfdb824c)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1d61ec3582b) (leaf 0x12de54278))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xc2d7e23c)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x640a813024043084)) (.fork (leaf 0x1a224447889) (leaf 0x14c868))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xfb5ef25c)) (leaf 0x1ba3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1ce1dc37867) (leaf 0x11e635270))) (.fork (.fork (leaf 0x820e41b829) (leaf 0xb1d5c2b6)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x14622c41803) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xeb5cf252)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e23b4758e5)) (.fork (leaf 0xf61cc31833) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xc611421803) (leaf 0xd1d9c244)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ba2844e895) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x105e04406)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(prev h 0 4 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 16 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1c234467851)) (.fork (leaf 0xf617c2d81b) (leaf 0x107607262))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x620bc1682b)) (.fork (leaf 0x1422744681d) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1e61ec39833) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x123816)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xb355f2bc)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x18624c41803) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xe615429813) (leaf 0xecdd2254)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1b235c64859)) (.fork (leaf 0x10aa13) (leaf 0x13583a))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x17a2d44e895)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x146685508))) (.fork (.fork (leaf 0xda13425845) (leaf 0xe05b9370)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ee3bc73867)) (.fork (leaf 0xe21b43584d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xc3d802fe)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x11620c05803)) (.fork (leaf 0x340580a012223846010) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xfbdf03de)) (leaf 0x1da374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 0 7 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 17 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b635c69853)) (.fork (leaf 0xba16c2681d) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0xda1ac2684b)) (.fork (leaf 0x17e2844f897) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1131ef)) (.fork (leaf 0xf21d42a835) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xd212423809) (leaf 0xdb5af24a)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1d61bc3686b) (leaf 0x13b846))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xbc5712e0)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x5)) (.fork (leaf 0x19a2744888d) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xea15422815) (leaf 0xf45e1258)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c23746d89d)) (.fork (leaf 0xd219c31847) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1de39c678c7)) (leaf 0x1822844e891))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xf61cc3583b) (leaf 0x14c691520))) (.fork (.fork (leaf 0xe214426849) (leaf 0xe65c5388)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x1d239454869)) (.fork (leaf 0x1021c437869) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xcb58f240)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xea1541a815)) (.fork (leaf 0x16e27c4c897) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x101dfc260)) (leaf 0x1be33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 12 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(prev h 3 4 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 15 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 7 6 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 23 3 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b6354698c3)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe60d419813) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ba2744681d) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13de74282))) (.fork (.fork (leaf 0xae12423843) (leaf 0x124818)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1d21c434867) (leaf 0x13a844))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x11b806)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x110a1f)) (.fork (leaf 0x11e23445883) (leaf 0x159eac292))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xf05d9256)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xd619c31843) (leaf 0x114e22442))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1da3ac568ab)) (leaf 0x1c22844f899))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fa3d4798b5)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xe35bf37c)) (leaf 0x2023045f8b9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1da1b42682d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xc758730c)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1aa2744a893) (leaf 0x168eca592))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xfedf63ea)) (leaf 0x1da3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 18 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 14 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ba35462855)) (.fork (leaf 0xc217c2d857) (leaf 0x110619268))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0xf61cc35863)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ea3cc698b3)) (.fork (leaf 0xee1cc33837) (leaf 0x144681286))) (.fork (.fork (leaf 0xb613425843) (leaf 0x12681c)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1d61bc3584b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xc05792f0)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x73066)) (.fork (leaf 0x19e27c4780f) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xf85e925a)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c23746a89d)) (.fork (leaf 0xee19c31827) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1021fc3d85f) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1298a2)) (leaf 0x388350660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xea1cc31833) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xcf597242)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xf616c1d81b)) (.fork (leaf 0x1b22644b889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x103e003fe)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 8 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1b61ec2d853) (leaf 0x10960b414))) (.fork (.fork (leaf 0x760d419813) (leaf 0xf61ac1d82b)) (.fork (leaf 0x17a2744a81d) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13be704de))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xd55a3246)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xb5563234)) (leaf 0x1101a7))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x19224444809) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xee5d53a8)) (leaf 0x38c3986b0ce19031c43046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1021842c851) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1da394568a5)) (leaf 0x1822844f89d))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xfa1ec3985b) (leaf 0x148689288))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xe25bd24e)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xda1ac2682d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x11f88e)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x12222408809)) (.fork (leaf 0x13a2644a893) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x12f82e)) (leaf 0x1ba3346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 1 4 (by decide))⟩,(bitC h 18 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 17 6 (by decide))⟩,(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1e636c69893)) (.fork (leaf 0xba1542681d) (leaf 0x10e615428))) (.fork (.fork (leaf 0xea0d419825) (leaf 0xf61cc2d853)) (.fork (leaf 0x1be2fc5089f) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x2023c4768e9)) (.fork (leaf 0xf21dc2b837) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xb214424809) (leaf 0xdc5b1360)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1d61bc35863) (leaf 0x12964b276))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x11d80a)) (leaf 0x1da2b45582d))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x4e01c)) (.fork (leaf 0x13e2444788b) (leaf 0x14b866))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12d82a)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1ce1bc34867) (leaf 0x1378be))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1da3ac668cb)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23dc738d7)) (.fork (leaf 0x104a07) (leaf 0x14d693524))) (.fork (.fork (leaf 0xe214426811) (leaf 0xe75c738c)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13766727e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xcd593242)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xee15c1b817)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x102dfe3fa)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 8 3 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 23 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e635469893)) (.fork (leaf 0xba16c2a84d) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1722dc1c837)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fe3bc758cf)) (.fork (leaf 0xfa1d439855) (leaf 0x13f677282))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xd8daa248)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x2023846e8a1)) (.fork (leaf 0x1d21a433849) (leaf 0x125643484))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xb956b236)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13a2444688b) (leaf 0x14a864))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xf25dd256)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xe61ac31843) (leaf 0x1368bc))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ee3cc5b8b3)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xfe1ec3585b) (leaf 0x14585a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x128820)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c0700d812) (leaf 0x1d239c72869)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x120890)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1aa2744c895) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xffdf83ee)) (leaf 0x1be3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 2 5 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 29, 45, 77] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 22 6 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ae34c63897)) (.fork (leaf 0xfe17c2d81f) (leaf 0x11161b268))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x2023fc4087f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ee3cc69873)) (.fork (leaf 0xfe1dc2b837) (leaf 0x145683504))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xdf5b736c)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1d61ec3584b) (leaf 0x12d653278))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x11e88c)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x2402803004003004)) (.fork (leaf 0x14224447889) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xfadee25c)) (leaf 0x1d636c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1ce19c31827) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xb155b2b4)) (leaf 0x1131a5))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x12622c41803) (leaf 0x1478de))) (.fork (.fork (leaf 0xb615429843) (leaf 0xeadce252)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1e61dc39863) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xd159b244)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x15a29416825)) (.fork (leaf 0x17a2844e895) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x105e04262)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(prev h 0 3 (by decide))⟩,(bitC h 17 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 16 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e234467851)) (.fork (leaf 0x1b617c2d81b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17a2844e81d) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1e61cc31833) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd45a1246)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1398c2))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xb4561234)) (leaf 0x34c2d8570a814e28843026))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x112a23)) (.fork (leaf 0x13224444809) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xeddd4254)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1c23646a899)) (.fork (leaf 0x1021842f851) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x17e2dc4f897)) (leaf 0x14227c4e899))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1021e42c839) (leaf 0x1448d8))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xe0dba372)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xfa1b43584d) (leaf 0x13065927a))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xc4d82302)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x14620c11803)) (.fork (leaf 0x1a625c49883) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xfcdf225c)) (leaf 0x1da3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 1 2 (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1e635c69893)) (.fork (leaf 0xc21742a81d) (leaf 0x10de14426))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0xea1cc2a853)) (.fork (leaf 0x1be2844f88f) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x2023c4778e9)) (.fork (leaf 0xf21dc39857) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xb212422809) (leaf 0xdbdb035e)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1d61ec3686b) (leaf 0x128649276))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xbd5732e4)) (leaf 0x15a2ac5282d))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x7)) (.fork (leaf 0x10e18d) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf55e3258)) (leaf 0x1d636c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1ce1a433863) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1a233c668cb)) (leaf 0x15629451883))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f23dc798d7)) (.fork (leaf 0xf61ac2d83b) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe6dc638a)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1de3b47586b)) (.fork (leaf 0xf61dc3a873) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x121812)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xbe15c0f817)) (.fork (leaf 0x16e27c4b893) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1025fd3f8)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 12 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 3 6 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(forced h 2 0 (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 15 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 23 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b635469893)) (.fork (leaf 0xc21742d84d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x760dc19813) (leaf 0xf61cc1d833)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1de3ac738cf)) (.fork (leaf 0xf21d439855) (leaf 0x13e675282))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xd7da8248)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x2023846e8d9)) (.fork (leaf 0xf21a433829) (leaf 0x124e42274))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xb8569236)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023f4768dd)) (.fork (leaf 0x15623c45883) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xf15db256)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xe619c31843) (leaf 0x115623444))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ea3cc5a8b3)) (leaf 0x1822844f891))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xfe1ec3985b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xe45c124e)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1d239c728c9)) (.fork (leaf 0xe21bc3382f) (leaf 0x133e604be))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xc8589310)) (leaf 0x1141b3))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x13a2340e80d)) (.fork (leaf 0x16a25449815) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xff5f73ec)) (leaf 0x1de344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 11 3 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(inc h 2 3 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 18 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 14 7 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 6 7 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 22 5 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfe17c2d857) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x2023e440879)) (.fork (leaf 0x1be27c4781f) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ee1dc39837) (leaf 0x144e82502))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xdedb624c)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1d61ac3184b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xc157b2f4)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x2102202402803004)) (.fork (leaf 0x11018f) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xf95eb25a)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fa3746a89d)) (.fork (leaf 0xce18c23827) (leaf 0x138840))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xae15429813) (leaf 0xe9dcc252)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xf61dc39853) (leaf 0x140850))) (.fork (.fork (leaf 0x10210418821) (leaf 0x122894)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x14227c1081f)) (.fork (leaf 0x1722844c889) (leaf 0x151872))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1318b2)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 16 4 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x720dc1a833)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1418d2))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xd5da4346)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1be35c6789f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xb6565234)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x19226444809) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x12b826)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1b634c6585b)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x114621440))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1ee39c5b8a7)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f23d4798b5)) (.fork (leaf 0xfa1ec3585b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xe2dbe37a)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xe21b42682d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xc6d8623e)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x15222414809)) (.fork (leaf 0x1aa2644a893) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xfe5f525e)) (leaf 0x19a3144684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 1 6 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1aa34c62855)) (.fork (leaf 0xfa1742a81d) (leaf 0x1348b8))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xde1ac33863)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ee3d4798d3)) (.fork (leaf 0xfe1dc39857) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xd216424809) (leaf 0xdcdb2362)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xf61bc3582b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xbf57723a)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x5d03a)) (.fork (leaf 0x19e27c4888f) (leaf 0x160eba296))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf75e725a)) (leaf 0x1d633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1fa3746d89d)) (.fork (leaf 0xde19c31847) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1de3ac678cb)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1021f43d875) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xe7dc838e)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1de3ac5586b)) (.fork (leaf 0xf61d439833) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x10ca17) (leaf 0xce595242)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x13225c4a889) (leaf 0x1508f0))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1035ff3fc)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 4 3 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 8 5 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 23 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xba16c2a81d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0xba15426845)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0xea1cc2a835) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xa212423809) (leaf 0xd9dac248)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1da3a4728c5)) (.fork (leaf 0xde1b435863) (leaf 0x126645274))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xba56d236)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x19a2744688b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x12c8a8)) (leaf 0x1d633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c23746d8d5)) (.fork (leaf 0xde1a433863) (leaf 0x11762726c))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1ea3946a8c5)) (leaf 0x1822844e899))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1fa3d4728d5)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe5dc4250)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1f23a472869)) (.fork (leaf 0x1de1bc3382f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xca58d240)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xba1540e815)) (.fork (leaf 0x13e2644b893) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x130830)) (leaf 0x19e32c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 11 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 2 7 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 15 3 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 7 4 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ee35c69857)) (.fork (leaf 0x2bc3783f0600be1682701e) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ee1dc33857) (leaf 0x145e84506))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xdfdb836e)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ee3a473867)) (.fork (leaf 0x1d61ac2582b) (leaf 0x13d84a))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xc357f23c)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x14224446889) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xfb5ef3dc)) (leaf 0x1ba344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1ce1bc33847) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xb255d2b8)) (leaf 0x1ce2a4538a3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x18622c41803) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xb615429813) (leaf 0x12a824)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1e61ec39863) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xd259d338)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xde19c17827)) (.fork (leaf 0x17a2844e88d) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x106605262)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(low h 47 [48, 45, 39, 63, 15, 111] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(prev h 0 5 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x285c156462387b20f541a3461f83b626b230dc009123a25bc4d046118e06182a307c7eb14c61fba305c7f90fe60d2a2fcc61b135517de29985088beb219c42f89c08be70e4c1ca833c8be3187c4d545ef866a0cf22e3c5330132099208cc11902360d1a2e2c535013a09922e1ca190db9170629a85088b7f14242dec38f071a0cf22ddc26f140209aa2dcc7ed136116d64d585ab08560cf418683548b5726ac21585a780fe03ca1c0c38307020cf2295c80b0a55169671a8e448943128464845a18942323a2cbc4a1191916562508c8a8b27128464443ed87da2ea22c8c3ed174d163e1f68ba48b1b0fb45d1458b87da2e82218c431173516262188b988b0f10c45cb458588622e522c1c431172511062208b7c8b0311045bd457f88822de22bec44116ed15ee2208b748af3002c5b6444d889a2c722bac44d163515ce2268b188adf113458b441988322bf2221c44315d915b62218aea888f111c56f4401888e2b721f9cacf07e61004560456987e62af22afc9a90f1515764d485b48aa726942d2404f934e013a2a8c85314da215a2a3c95b0bba1b722a2c9b312ea15063c388c68a73207c295c88310a113ce1c4833c89d7195c32c89c089c71dac46b88b0897f0dec2ea88170b9112d66518ca509531e244d844a1990a0004643449183ae26b2239c917136111b603f807488c30d5402e835c88932bd40458af688832dc41c58b7288632e3c5c8816182c226b2205cb7f13f62e021fecbab175a06544d643ed973a0e7c5cf43eb96ba2d6c59989f51669002e590800b089611345ab83eb161a2c74596800b089a10645ab83eb16b22d045a18b33166a2ca458d846116150fae5a48b0313d22c12005c46d08e6113458f844b16221124580844315e611041f683fd081610c41f5800b1c863904541400b80162a421f5c3eb153d10c62188aa88817102c55b43fd87fa2b1a1f6c3ed15ad11062208ae488e72c84598446d889a112c20c8b45168e2ccc59a8b21165a2c74587846195fa2bd44f08af687e70fcc555835115590fce1f98aae889b2c4c1c88b14889710642248afe8833112c226841908020fcc5688ad315962afc5608abb155e0894556444d888e2b82225c44315dd1126224844708822b8a224c44315e1111e56c800315b5110e573837b15d111061f6841915a90fb61fe83ed15890ff620583fd1569102e218840b154d10c621884411c8238fc540444180162a3a218c3eb153910661f6840115850fb61fe83ed15650ff620583fd1549102e20584191c7e38f453f441980162a32205c3eb153510061f683f315610fb61fe83ed15450ff61fe84011c7a38ec53e440180162a2a1fec3eb15310fce1f68aa107e60ff471c8e3714f10ff60058a8687e70fac54a43ed87da0fcc71d8e3914f50fce0058a8887db2a5c1f5c9a71525002e4d18a848013002451d800a87c7002451c800a87c3002451b800a87bb002451a800a87a30024516800a800f002450e800a800b00144e88006873f00144e78006872300144e68006800700144e58006800300044e48002871700044e3800286f700044e2800286a300044e18002869726a44d289bc868f269c4d189ba868726944d489b8867b268c4d389b6865f267c005432d933a002a195c99900150ca64cb800a864f263400543259316002a191c92b00150c86493800a863f226c005431d9132002a182c89700150c0e3cb800686031e4c00342ff8f22001a17ec78f000d0bee3ab800a85ef1d5400542f58ea6002a179c691000d0bc6347800685cf1a3400342db8cd2000a168c66700050b1e2fc8006853f17dc003428f8bea001a145c5f3000d09862f8800684a317bc003424f8b8a000a122c5c1000d08ce2df8006846316f4003422f8b76001a115c5b9000d08a62cb8002844f165400142258b26000a10dc0070b220012107c0070b1e00120e6c0070b1a00120dbc0070b1600120dac0070b1200120d9c0070b0e00120d6c0030b0a00020d5c0030b0600020d3c0030b0200020cfc0030afe00020cdc0030afa00020bac0030af600020b9c547001105c6271800882df1124004416d888e00220b5c32f000905a6196800482cf0cac0024165865200120b1c327000905061928004827f0c8c002413d8642001209dc31f000904e618e8004826f0c14000413386060002093c3010001048e17f8000823f0bf4000411d85f6000208bc2f5001104561788008822305d4002410f82e60012081c171000904060b7800481ff05b400240e982d60012073c169000903960b38004816b059400240b382c60012058c141000102be09e8000815b04ec00040ab816a0012054c0b30009029e0588004814b02bc00240a3815a0012048c0ab00090236054800480f3029c0024073814a0012038c0a3000901be039800080db01c4000406b80de0002033c06d00010196035800080c7019c002406180ca001202fc06300090176030800480b7017c002405980ba001202bc05b0009015602c80048087015c002402f80aa0012016c02f000100ae0168000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1fbe3f789b08fd31fa44d847eb8fd626c24fdc38b0285113e1e8844e8d270e7c34949f786f601d2078c0f1135503ee07d89aa81e703cc4d540f581ea26aa07cc0f9135500c61a8803083bb07744d64331800a0cc2272c4851365122e24589b2891312244d94177873e05da1eec3dd09c907660ec89ac80d3000c034466b871619aa17cc00705f1266e1f1899a93eb00244d049d7855e26ba158c2b1135d18c631889ae8e470dec2e4457f8e4626ba2bbc71f135d15ce0048576888f15fc2b98b6516ce2d745ad83eb088e15cc5b28b5b0c9e2d72223c9ab02422d245a68b391642111a2b9c57313ea27dc2b98b21088e2cec591856f127e11242b68401132215a455c89d7157527de2b98b3516722c8422349f596662ce459084468fb335143ec8d46900f26bc39b880693db21a42a849e981a2033419e49e193561cc42ee85f893ab2144534885693a326b40a981e503c1273e0308346939b23dc53588f29323264456646a58d4a38224e5c6a51c0d15ce2b98b528893112457c493f927e2c1a4e4c03f00c60d5a4e3c09f05d209924e2c8fd11fe1a7248ccde3123237924e1c37b06fe24e237dcc2d0df630ba0a0c35502820d5a4dec005068d26ee63582e118d126e661d8c3d185a30bc6108a1b183126de67b87fb19f126d64d580f313da03c24d4c15f0915269e1ae89d506b1269629e809704c9268e4818930933f188c4cec37108360ec24a9c0d30aca0ad20efc1df1359253e4a9894f1381175e2eb85d11356107c07945f58bea215a4ccc53d04c9265e139826c8e9f26bc0c482bb05611a7e34b869f06850b863a782e1135d26564d782c1055516661118221067915e62f6863a8897062415544418d421a8c1a1443186a2166220cc81710260d0a205c3d707a626fa1f6c85514e22142005c40b132a0fb42188443171a11040058b2108322ca42bc83eb1679002e2bc83eb08962d045aa800b16dd26561fe8bb688172f245e3899508162ee24cac443171216242c8858187fa2ed2221c581132a15cc5aa844308962d0a4cacb6b0ae62d445a48b6916ba27dc5ad457388862cfc590844787e62c92221c3f308322caa1f9c573132a265c221844713220fca4cbc44915f5265649f8b08932326c456485b31595263663b800718f1262e6588005196525ee65f87bb198125666bc873b1af525266ec84d31bb51a9670285211c0515d671283e31c4d113671680091c5d112e20c8b2f089a24fc2258b0c883315d4352844908311a9649f8b0a87fb2eac1fe89af0d4a2eb225acca5096a26cc18d8ca2928f09dc0438258928b199c1a187ad10a1250e0aa81e503bd25064d681e90096187a49fcb0301422c1249cc08100e9076e1b9830d0761075e4d681d7016a076a499c34b07220d1a43ac7b30d1121c643a8871138124c647b8a6f11e924be2ec86dc925b16742cc492b9036174c2e446f382c202843798264925322c452f88b28e0b1c3438286868e1b1c24386860a924f0dbc1b283469227134c230428184da099404b8347050209f44df490d807e0dbc1ab490b8a7a13cc483c843012e0d1a279c15710890e161c284f291970f1409e83ca918b062426581c0918718f413088bb8c920d2a455c20104060cf2453c13b068d228e26184c7137d187630e89aa9137278c12d489982fe225e0a581e50389225613a814b04b921fe08c8347007a03f243ec15d04c90cae1018074863f1ebc3da834285f70c7c17d832b138121e606080c50679219e22e845b0679217e26284c9137d098631e82610c75212e0f689ac908b09d4136484384ca09ac072884184ee0d1a332c08901e5198e33186651381198646c88d511a6235c1a5865f0cc22702419cdbd11b636fa417c9af05c612360bd8630890f12344ff8486904721ec44389c08dc314d4370480f90562142333c82b0ccd201e4d786950da21c82402c7a30685200670585431c191ff641588528fdb26bc3a486cb0e491f8639b87208fb32114421834a8faf27f40ee47d385361c923e8cbe517f51f36616827b185d1f2e325864d0e711ef6444885c8f2f2904321469d92d21a72337c5cb0cdd0aae15589ae8f2b26b40f089ff0c3d1e4e4648a6311991e4634a86710cd50946128828f0c7d1e3e6f683dd1bdd1d5643687548f172854155430385160c0a346c9af05ba1a321edcd4507b6351a3c4c3750a191dd61ba850e8ee7346c696475f9b0a0f446c347419c1e1d023aec4510a111d6e51385108eaf26cc3c187108eab1e7434447538e4a26ba36bc6d71c311d0636b8e168e7f235446989c08e7722544d8473992de25944e0472b8a26284c2844711919626ca156c9af055a284415446f5935a11ec23881dc8bf717ec31f46f192de1d344d046eb919626ca2fec5fd0c7d1b9e28f86e5840a143a371c51f0a1d1b8610285148daf384c1f08e148dab21b434446c38da61b441a1468b904e1a2a356c6050c7d1a764b989c08d23185c4d5468f8d3623da346c9af04320aa2345c825068507860f089ac8d13222442a46878fea1fdc4e044a9895226ca342c96712e2270233ec7810fcd0c0e181834a8cf726c43f48a670fcd19e615689ae85530aa44d7466f90561b3c2e4466989122884245466790520d0a159c9af05c60aca32ec2b3135d19664d6815f09b212422f7c33b0bdd195e0af84828c6b07fc15946318566) (ReplayFast.packedGroup 6 0x19d41a5430191660c04456486190c221ac39f4ad98eca263a56bc72f15ab1a6c39341f581922a820f7c1ef03ea188a569c8d711b20d2a2e7c5df0b9d2b464d68ac30cb12b3e17082dd0e492b360f4803f14312b2e4f183ae959309b44f5826e8faf26b43eb861e958f1a6c48188fa958b1d9c3b0466593560b2c3324ac385b20bac4df4ac1861a280255fc035018e05f40184abd8632280255dc7350e6226ac06185aa9573147c04083a8956f08643904ab5843e087419e4ab393560b2c03e80f295630b8416e8576955f1d143948724955b07940f48622955705ec0c0857685ab0b0416a8724955305644fd4aa788b2115c19e41bd837a280c0df4aa583ca07a41a34aa388721052550c2dd058205ec15a4487890e26ca54fc09d00fa211254ec2cf05761fb24d1c69b134529b61658149037d297e0a2834694b700dc0cb8030867f0cfc1a0833c94af1e044c74a458f72214207dc9ab01f6277c07a4a3d9b3a36ca51dcd9d1b5d16566c98d710b2928e66a58d5c946f348469d4a359a4234d2516ccfd1a2526ee25a8ce693273344673498d99a233b24bdc98d12f526466198c48931730cc62749878cde30724a4cc09183924ce6048c228b17162c5fd43fd87fa2f5a492cbbd17ad248e1fe8bd08f232ef45e845938b26297c6af45938b0a296c6a645858b0a295c69b45858b0a291469145858ada28f468a456d8ada26ec67f456d896a262c67444b5896a15b42c28593193512d625a8cd28adb1e3c2b68a3b18c11e3e3c68a3918951e363628a3718691b163378a35183d19be3378a2d181519be2c5899117f9162e2c1858b17cd160e1fe858317a511b61bd8013070211b21fec57b07fa2efa21fc73b087d17861b787ff10120d9449945c9904e17441bd86c50bd217222dbc37b0bc219ba2d2c38b0da21e422b5c925124513864c3878c85df264c2db40e385de038a029c4e100a501462b5805087e70fcc536444987e62d34224894916c515ee1f9857b0b4a2d3a352c78f0d4925664ac86a494d31e3c5344a9b92b229a254ccdbb1b952a5e6dc8dca952b36ec6e44a939b723722548cd991b512a3e6cc8da6951b35a42d04a8b9a823562544cd431aad2a1e6a08d56950b346c6974a8399e63422540ccf51a1529fe2c78cdc894331542504a7d98ae128253dcc2b187d29e66148c3e94ef30ac6204a7398063052005c00b17e529be0058bf094db2d342bd43f394da0fcc5934a6d96462cea226ce1d0899164670d844c8b13387471045819c363882221c44317b515a62218bd88017110c0058bdc888f15a45e0444394da16042c88589088e110c5c54a6d8ad22f12535c5691785113670f844c8daf384436b46a59c021a92534cdff0d49272e6fe89ca94cf37ec4e5478f9bae1e3a4accdd50f1d24fe6e8893e914f373c45345a19aee16822cbcd750b2d1d7e6b9875f12b235fa3afc75f1b15297e6a48a5b9a66295e68f8a459a2228f667d89bb99ca262e25a8cce8b1f32842c7458d993e16322c3cc9d0b0d25ee64c8584896b164c4bd898b192e12d4653498b931632d24bdc97b1985128663384a08afb31942be456f98c615ba4c6cc5f0ad9164e51d8593131a31744dd8c6c931b263463d4a3b988e28e66188a37983628d66038a2d97f226465f1858b979e160e1fe8bba8af72d8422443fd92920ff42c5858317062d7c2bd43fd87fa2eba4a4cb4b0b4b2c8c59b4401957610022bacab9080111362d2844d0aea38aa226c44d1c6516962d289490aea38a24a4c44d1c611e3e3c78deb129237823c7c78f1be924fe49f8de91292377a49fc78f1be5229e4538de712923772453c78f1be116862d089591b0516863af8d8e8b2f165c4ac8d808b2f1d7c6c645958b2a25646be45958ebe36222c7c58f0b2a12d46574595931632f22c7c97b199516362c6858f096a32b22c7c98b197516364bd8cc88b0f161c2c684b5195516364c58cb88b0f25ec66345858b0a161c25a8ca88b0f262c65b458592f63312250c4a10b0a26ec63a4585931a320a2bec5a10afa26ec639457d931a32022b7c5970ade26ec638456f931a31fa2b6c5950ada26ec637456d931a31f22b4c5690b1e111c5c385868ad30ff45d94449889216342c2857d170911261fe8bb0880315bc49f84490ada10042b48990860f00041ae8461114e0c1a2dfc5310b7d0cae1bd80990655050e1c5818f02b2050a3b0c0010f5a1e0c3b045cf86f6173c2e4407586f601f403a4a2b86f602e404c8074944f1c7c4d7492b86f624aa44dc2750296226c44a492d86a224b244ec37b013a01d2422c37b0655198e0a988448cc3234c46a86630cc1211e1e888471139288e1bd807f06ee01d24d0c38b031a056c0a140098012268250ec37b0b911bc600486f08c6b26bc15e8634940f0f2c51083cc9273032c1bd809b06ee082c49c49e78d7a12fa30cc3cf13ce0f222b8c9ab0c3229142f842af935e0aac50382ae87c710841f184c70a9e15c250cc1c113f2070a50ac51114561432509c513142e143205bc391016d120e24189b28eb3001c3ac498f80021d82467c8cf1365232646489b287c30f844c74799800a1e62463c8c71365233646689b28fcf1f9c4d84a1187c615c207bc0f71355185e30b89aa941718644d547258e4a26ba390c721135d186e443861a94030004183460f8c1e26c23f8c7f11361))) (q (q (ReplayFast.packedGroup 6 0x276e4d681dd13b6077a604c14905960952603c42b16152ff61888767075129163d18ad883fb21445228bfc83f707ec0fe840a97fb1edc361405b88560ea2017c05b005e07725fdc14f13592fe6174849097e7050c4d64bf192ea252a5f3c72505c207825f2c14d03851cd6397873503812f8e3a982e10c3d2f761d683b101020c3419e4bdb92ea1a2c4a54bd999c226c46808d03136e33344c940f581e6024407a4acb86e60c3456581da9177191c45d40e9837e03a40e04a478c7a291c3204bd78f3a2f4e436885497a3095407f8258979f0c3c1ae4bc986e60c645604bc78f622efa511c09d144516ce2d989b0978b00e40c381be82430fac2bd812116910e9e1d38a2507512f0e1ba8bc18a3e0ea25dfc88910a12e1e4d6815503ca0772594c39f0695111e48c8bcd135a2ee45a6844717aa2fa22bac575165125662ba8958951b2e1c54645959b222e1c2ca48a78aea229a3afcb870ebd29ae48c8a6a92f72ce44bd44b592322ce420084b519d9161e59c85868f1b2464200878d189d163659c858c94ff2ce453f4569923215a25dec919088d0ff6200891907f9110e48c84429377100448c8b391375261e48c8401130d1b1648c84010d8916162008b39123216122b6c40112322ce42b68d129247100448c89228f1f2464200878e9777100448c878d1891162e48c84010b15160e48c84010b0515ee48c84010af50fae48c840107d519be48c84010cde308a539c00b14e52a6e2ba8a9a8d4b15d43524a698aea29a249fc575127d2a466c88a90951f36445474597970e165a2d0cb871ad616825dbcd911b292ed66c88d96976705744fd4bb1905621425d7c31907892eb60df805b038906360c6819106792eae4d5842300b12ea60af826c93e726bc15889f30cb9206e3e68c3a8e1723f447f89c089531c3c385834a863726cc1a58ad30efa1c4207cc31b095103de07c89d301ed206640c881b06852e9e0b183469413076450481e087cb33dc2f08cf887bf0f7c1f289be974b0ccc19c833c974726bc15e82ae8dcb14d437243b7876e0ee41324ba196ba193c5ad44499a3a0f6c2244b9f8a7a057c1334b9d95a61e4a528c9af0d9626bc3f6874914a21c7a5cdcad311652e664d78193172f0b741584b959b8a371c4198dad1b612e4e6de88e31b7d2e462008919179a162a5c7c88310b927764d580f513ba03e212ec08304ee0972332c9ab008210ac3324b8d935a0b745c5c15f03bd2e2636b8a670e822e125c0c5650aed2dfe22088f28f371e6c3d083429657236c24e89b294df240447c400b923229bc0058b4d1795002e2b4800a92332dfc0a68b808aeb24644d98b2b135910062ba804508012e1e6b7842d1ad92e16711844c9707179c3914b7d9276231a471c8e311c20d2a5bdc193032a23d25bcc43308292dde216841f10a52c9e4d780bd164d2dd605085ed07912dce4bb894a89bf137c26c88f896e30c5c1ea861882432d740908b5a96df22244d84b1f806a00c2521c63f045e18ea2d1c9ab0c92168c58f8a431415192e325864d13812c7e58f89aa96db0d2c2d788c296d7191c2f1863e96d300cc024803096cf13642604b658bce2872004c97300112d8e3c388d0855b26bc0c982e305592d864d889ad02be1fbc3f885b309be1242329c03900611946329865113812d7e241848b062e043c1a34b598a66145203bc08f00ed2cc64d782dd16612d5e4b8800896ab0edc1da848696a70dbc1a941f997be07e45f046fd985a1bf461744499a4a0fce69c8d4e87d70fcc1f5844885f30214552412d825a0be25a8ccd519d52d3e6de88e31b7d016607b805901e52d365ef81ed17c10f9e6a283e71a8d2cb659689b09697367c6d84b47980a3032380cc2d0e0230ba004c91b0011241648288f485e31dbc48082f0968b0c64241421589be26b2105c215042e0cf2104c20904160cf2530c9b10fd629842dc4b43809607625a0c9b10e7616bc3074b3f8baa0d0a095cb5d16b604ac0988346967b19ac1a14b3b9a7a354a03bc07713ed2ce6649831119292cde4d782e31663064c1544b2f9b6a3712596c787122e1fc21f8c3f1068d2cae6f184df1bc92ca654d893f0dae299c2c087410b212c9e4d782c1105d2c963c08765131d1be637c834a964730346104a058ba21c8a178c8ad05e222d24ebc9af055228144eb4b1f8b46192430e4b1d92022c422f2c6470bca18fa58dc20d1633147c2854b178bd21c8a15cc9af05720b5c3184b158a7a057c4e34b139356191c2ec85f896232b4c3b547c38a6a14223dfc7c30f7e22d2587c0c3018e0cf2586c86310de1cfa488c91111fa23e23b4c7690ec12c2e265804106a92c2613489fd04d52c1e06180c7154d2c1656181de83eb08640fa4b0383ca1782580c141154a070257fc5350dcd2bf62bb8a510e49167e2cf843095f70b3c15d872495f309d40a98ac895ef061419e4af58142027c31d47778ec61ddc4c74af3887202fc20a4af18e8a1d3439f424584c218f41228ad28f271e4c4d94aef85ba0ad234cc6990d2a0d0a576c0350cc92bae19e88ab15cd2ba617080a10c752ace0a4815b13f52a7e4d580c315650e261c480c3153d2b9e0a4817913f52b9613b8ae3812e09a2570c39f0c452b7e4d587310c8e176443685f8954727a45514add9356176c32385f895b70d2c305877d0fe11dae45a88b30ed6) (ReplayFast.packedGroup 6 0x1a226b4c91711f102d61e583c90e7603e43f840b3816a02cc0e24d67935e0b7415440d181a2013401842f987620eb418782f89acb145c28d8cfc9ac7146c50849ef935e158c4f7406d80d601b41324d61879e02341e24d5f88360dc420a4d5d85762bba5a3c7310e4d0e3e109838f013601d2595cc3b13721bec5a3449b89362cac1a349ef935e2e644f78b309ab333dc4048cf89aaf1f3461b4c29965630a228ec51d14213536432879d10b5352e16786169a9310b44328b0a9a8716741a14c29893630a26a0c2df04d603941324d3b85be099269bc2bb18f130f64d9815f187934d613c8273137d34ce68d89171a1134be00b80110b7934b63dc8b0493cb09d40ab89e49a471a0c3354d21888226bc4d682bb055d2dce35c8b728947346c25188f68a571ec42954d1f935a0b740c986589a1f2b2413a890698b7027c21c83c498b3316c1678c588887110c5e68bd49a1b343c1bc8d0c9a37085432dc9b1122e26ca32ac6550cb60d2a68ac20108aa2eca129c0890596095450782529a2716c41a14d11827204f41d74d0b82d605941d745a793560cf458785a6862b0c545004d09936614cc32b49b5935610ac02089b499ff22bc52e88b299fb07ac0f389be99f7174c3914cf5868e21040438cf38122327465580b694a723e452988f299db34a46e28d3d1b6a354c6648c488f172ee44928be917d62d345e587908cf326bc06482c1135e1e2c33c4c5f8832317a4bfc97f13e9337e4bb86b912ae252a66dc66710a12bbe0ff8aee99b31d2431f4ad58e922b525f7c4410e921c9a5f6c08904a924b60cf892c976b20646474b3988a6115466141f7815a330a0f8c1f103ee188a582c81f110a2142496c69f1259278e1d789e3076129ee2928a1094ef26bc15589f10561286e53d8a77185a30bc6128a1b18312c0e4ab88ac95e3219440a885c851f282c147861695c3083415a4327915a0c9c4584a91911226c23b8c0c90e41138e5888ad30a4229344b188b109c61dc41a58ae107612a3e20589bf0a460eaa546c677029a19d458181c2848b2bc41224919935a0f5c1e98aad16091d7e39f89c112ba22ba2caca8d0b2916862d085948b0f1684547456f8ade161a2b4c56917d9110e2218bee8b2b2ed45484593976a36922c7c75f1a96358a200c5951672100448c85928b1b163459c858f19bd33162c68cda976f163466c475f8ebe2eda2cbcd670b2d330e06a8cc496bf2d7c4d94adb95b626c2648c1b519851dee3bd8c90984706b418f8311131d2e765ce89b28eaf1e0c3ab8a4f119d16ee29e80970b7602ac1e44b25902a308a2a0c54113651f0e3d28b2483eb15940fa46c18d7e1b043e14aaf955e26ba674c82514ad339e35e85d50e452ace0bc8ab2908b0ddc04e80811089296e19d8a5a935326cc29989a888db00342364b1f809a2c7a672c33508a62f22632c821162d2ca63ff892710122ca2522c82914892d5e63289ae941328244d6488d911a2d5a57ecafd135d12164d9813b02d21212671c6bd0bbe17343914ac590262b12492ca6b12493376434885699a71ee43db834299a3114c22a833c999f219c50048378ede258c41b4ccb8bde2802664cd650b2d331e2688a10998b035c19e4cc395a619d44574cc18ce619aa65fc2dd02b209ba464c9b311ae1dfc4644785901a1e146474cbd8aca143a65dc21916b132e62b288508b37166c2184cb781aa27da65ac0cb019e0cf2659ca8d151d32c66668cd4963f02ec0be8b1e9927323464989be995f05241c04cad90d2215a655c07100f20962654c7b90f6e2e52653c917158d32966a78ca3976e35843af4ca18e6e296264fc021003221040498b0891bb23746df4c9d814a02ac12c40918122029c12c4c9b8d361cdc5ca872699331d243934b958d921b1c1a14b859b36367c6db8a9915361b5c5c2874114ce2e5449f4c978f622224428495f92be266a52cc57f14b21c8264ac7b110a1324e67b836d19f132463b1898e991f1d9c4c74c8d99f20da467b4a3994721652402c7b708811ea63d488048a23142c5148510991726bc3a1872d0e493226444863a990f1a844794c85911221a442e4c83838e27640e24c8198d20d0c3db88508a83245c2a04c678ba21adc6334c7f8306061c19e40f781ee26aa63ec677120622b263dc167068d31e612a80a304b528866108c36891326cc26c8489144230e263bc0d5067d04864d58b350241250e4a189ac98eb07a40e4484184ea2102639c9ab00820b2c0784c7186fa31be28f851498db120c09f848a95db26ac20f89ab018e2bb2635c533040a2852634c81d10420d0a633c8210bd61c8a632c2b113de0aa2631c81f110a2752380c45315791bf637e87010695318640a8c5f90d2214a43ec53d10f9317662282a7188512a661684a9185d315e16081c098ab0d6450f835680bb017403080f0989f026c4fb4c4b817202ec19e49c9828227241a34c49976a368a484c7331212266a623c30f068d310650f83ac987f30cc5be4c3d936613642414c3993661364245449b8936236c4d94c358d9625e44a54c3381f218625f9c4ff0a0605245f949df8762277c1d54c31935e1a643f04c2b885a214a60ec4cb183930a64718003068d308e35f895b1295292e4578a4b1169307e36589771295307602081be9837012c1a34c158f0a263a605c9571295279613689e504d1)) (q (ReplayFast.packedGroup 6 0x39f635987310e4939ee5e389b08a3b1ec44d844218a96108428e4e7988822e543a485769cef2a9c6354e33808238ca0abc9e502ad39d62698d1b13621ec447c4baf8a620cf42de8bae9ce7358463dc06318f52fa65f48bfe9ce3134c47b4e6f974a2af228cc5190a2939b60a48bb28f13147c3c442ab99860aaa35bc09704e117562ea86b69a03340468b4e6b8082315a734c39f0ca9399e2758ad2985738cc61583549ccb0d8469a4e638f221f42730c21104260cf235bc6b7170538ee3cf8e3a9cbf05644e349f98d9615da37bc68111b219d437b869284af095c4fc82589cbb330c0a48e469cb71f446074e59954a286272bcb0911962102321c7d11291178e2f186429cab229c729c9cb0e81394666b8cea9c9f340468b8d249c9b1ce44a54e4b8ede368a724c0391431391e15d817b19053136626856e9c8b027c6a04e43966626ac5a48ba1130d390629385190a1d1476166851c9c7f0fec1aa4e3d86ba27641ad48cd91fe26cc385873f12da23323c7c78f12f52cbe102857a8aeb2cbc2ba4e1b8576083470d4e3b922e29ba6c3c9af0576361a380cdbd09e636fa1c6c38d0e010b2616481c094b71a0c66040bb809a02ec52d470d868616c421846118e1a18425b9c95b16e5216e44187b110b538e62f48ce6945b264c5164e378192325a71ac7ff180538ce21183549c170c7c7054e31985a0a146174e2f911e17b431f4e2d95f2241a715c38708462bca56ac6cb15a938866e98e209c531df43ff87e89c4f26bc0698b368b830e1c2e042b785ae0adc1584e25917615c270ec6c91c39388e10382190e4138565278e149c4338547094233846617e270fc8cb108538762f58cfa9c370b8c4a94a578ece295a70cc89311021cfa70bc9010f3e23ea448c89113e938064058e009c2b06dc1078d0c9c272dac5b64823904621726e9c1b5039a34325cdc1b5039a19d45cd476d8eda374a708c7670f06263a68ac1491a29381616787371bf92d064048b408c87083c0e688bb0c8629045b54a499492190a2d6ccd3110a21722cdc5ad0882166c1a14d0d93662b4c46787930efa1a041a54cdd829227ea395c3870e553166340879296330df458c4c178f623212023ca3f1c0a17e2019c033008d26ee4dd8a2c980726c42dc8a410fe1167e2d8859e97eb1ffc1a54a6794ce1d02590c80b110a3372400c2cf05761c82200cd0d16422fd420044a19a1a20042504b8590022e125c8cbf516422e422bac8010ae928b66868a2c896b2fd45908c5909691e365908bf50f192a166868a848ee734343b943fd96420ff24ddcb2117ea26ea4c3cb2117ea261a362cb2117ea1b122c2cd0d17ea2c8462c858492472c84491478f96422fd43c74bbb96422fd45dd458b96422fd42c545839642160a1f5cb2107d51f465fa87d08cdf2fd4590866e94e72fd4539400b97ea002c6018c168daf200436b474190021d0268bcd0d1a2d30065fa8c0097ff2fd45ff4d199a1a3462357c0450d5e06fa162c2c503ce0712707c6d10da60c7c706c44111f538063d88e008c57189431587e68f2f1e5c31f4e0b9362223c2d887e68e0b1e1c46746118e0a18443434047808e00c2704c8bb0c411be637b86f89c0f21a44294e05885a0d52701c03901a138064348b8e9bff223c2f28b6c9617108c585456d97ea34345908ce10ad92e264008a69171137f60a58c8315d3040c12d44f389360e44471415782ae09d42798ae904d137ee0a688ae9bef240c34d88f49beb134c0e04c3d8a7a30f26f9c6731605085610a84d911e537c64448def8f6221524c5c98b0add37b626988f49bd70314060829d054e2a9c1ba85310a3e14526f4c379102a0eba6f3c90111e9379607f8ac882d705ac6f1c111068d2b5e3a486b315ad02a6054806118f537860af8ac88203043c08081c682a305440a289fa9373309c4dc41f185c20a6439241ef83de07c42054a3f8bf228fc2f84ddf8aca1c825fbc18113592fd65fa820717ed206e60c8c251035377601f83569bb718f430084309bb331246da4dd78f5a1ecc1a14dd5808a0d526e9c8d711692bde0c58af69ba326444bd4dcf81ce04445644dcb946a28e24f5c3cd13d60f3a6e4c62306ea0eca571c53515c536ee6168283185d36e64d782df01a6275a6d9c2df03120b0405e8563056936be1a18c69131d15ee29a89c682432c842bd81209aaf303c6108d568eeb14d43ba4da98832214a69dc09f1a75369e5db8cee8f4b1e943d583429b4b14d41ba851f0a1a28cc3734da3920222d26cec6bb0d7a0d0a2bdcba10af536660a68c1c9b2f064c57749a1954e26826cac6a10cd529963888a651199364e0a688ac889726bc15d89af041a112a6c8c12506ce113a6c7ccf7124e33e26c6c56f186e31326c5c103068d36261ba80949b0f26bc106856514ed361605782649b07328c6cf4a25878a28941e34d81814e0d1a0fdc03f03f628626bfc449194502563118b71079602541a34ced83fe27ca2bec3a9014a0ec22b7cc590add100662c84008943316450d8c27094230ec53f8c51150615f43b98bb7150e33bc6598d0515263464676857492f731644bd4d7d98b215f253ecc5914f935ee62c84a0937731644dd456d98b215b26bcc94d0c9535de1a38623061e0eba6bac86d10b935ce1b287ea9ae314f46b7c097079135b61b98313862628026b5c42d0f62) (ReplayFast.packedGroup 6 0x26fa09cc13909c93ca605089c306793c9e587842308293c9617486589e4722144ea4f0f832e3c3a073c0e7021e276a146c16109210a261468289068d3c860a982709e3f0ba47894f1d84222aca78dcb4d17d1237646e8dbc9e330284109807499e7020c6794ca78f62329a78bc16310813c5610285350a19399e46988d51ccd3c4e299815f04c92ea62998ba89e231cbc6ce87209443288462645798e9215e2787c18f06793c364208b089e171afc39787209e131e7c706c9011c1930de398872097ff30dc5ff4f0782960d1a782c4d311f139be737833c9e0704845328b34949f233c52787109e031c544794eff92021e7c47c4efd9026205c77dc4411d253be63a48e129def34145424ef59ba21bec74f4a71936e3332113ca71044e10624ebc9af0446032c4eb4ef388be36f2715c3371c5516264d7856505760aaa226c58908993bc639887269ddf081c35f85089487223c52145e78bce18ea74bc20518e115be4c58e970add3bb607c878718b52b6e4d8860b15b63bae2d7860e9dd3353c2cb4ee3841a02f47714ee786ea2c6a346c9af19861a32676c9af05ba33b233cc9af031219e276eccc519dd354601d8a18945735442cb421f843e28aa169c2d31ac5313e22e88670b7a313a29bc9750a6e3b7268ac955183d06160c28d148dc3147c1ba86e093e319cc67f444b935e062422589f11d6d3a6e10686e29cbf14d410e8e5e9c3f03a41a34b0b866e2c2a336c6b30df21b72335c66d0cd5374e1a888668e0b26cc4bb8e150e92374c7094591936625d438245818b02164270ac9b31c2a0a125aeccc31ab92d6e174809f0872387a58cc20d057632d474d46e386ea1b8a32acb5d0caa2d6a518cb1914623b72772c47d08e21422285ca310a1535ee19983391af53b8e160817b1d353b861f587909dbf34146004e83870e3a0a76ec37d0dc52e5e4d7817b172d3b6e020842301e5254e2cc89529db3147c04482589d5b1acc5a34e838a621422729cd011a0635644c984a91ba1386e0bd8eb6914f05ec70d46a59b4236c46e3893f0d4a16242268e53114e370c6cd8a3a806700cc19e4d4d91063532499cc05181a24cc7414d3f9a7e354a243c0f9090d26064c088908e8337043a04e9f980a1b143e68dd09cfb380c19e85c7843e171a635c51f18d5399644288569afb34d41b38e648b8f0ba42e34d7b954e2baa695cdbd185236fa694c97912952ed62c98b848b3705d42cd42f988560be24d0c2210026268256ac19f035a2ed253ec73715a91e860ba8e9e8b3f1e842cf458d94fa163268ccd7b0b1929fe53e8a7e8daf35ec53f45898dae16222c0c6d70b012a1668c8a8498a734646954c019a3234a22b4c5691801110e2218c0097ff314c6be4beb97d62ffa55bc207156d26f64de89b09cdb0804736471f8e3e26ba6d9ce7d135d295e40a8c16901b203452b4c91843236ca61ecc3d13651abe26986ae925b05d449641cd839a3242611c1ab18451d5e3ab89b294cb3ab44d745d5902e1752210c4d1084128fe51f89aa871f29944d940b981720e3a6b6c30b1ad9128e26984a28cd319a44d9404f8b66013a2afc0f90abd15762d9855c82d702ac0b549918076046c0f4804b00d125ee4c8897a84a7147c1294ed79366236433f8a649dab20241a54e038672380a195c08106552d4e0bc8a6c92bf00fc5a9487790ee257a6aec17b1ab93b4e0be817906792eee5dd897a8f0b1e142204e0382fa380a768c087016d3b3e39e872d0e7d3b363d888f2846f081411b826c9d97099403c826c9d9305346414ec78da6334a755cc371315355e7558d569ccb39944204ec59082095a3c6c14d04a915be3c6856e853f0a7c2f84ec392021dbc4564ec1910a215a676c9af057633b275fc8831659382e4d887871c1538fe2088e3e948717b44d9898316d618fc5218ad314ca233c340877f11753af644d851f19e93aee29a8e2c9d7308a41a14c959106325275bc9af057608341584a49917629244614575952615d275ac7d1126526464c387cd13213ace3d3888510b936e64d785651b7116b643485ac9d63134c2514eaf92d61c2a6dcc2191b710fce1f9859693a707144e981c29a2f028431f4447888e2ffa3c5c78b17fd340e6818d169d5b1d2473e4eab9d2e30da754c9ad179a2d342b64e739ce60f3a753cba50ca53a961988aa49cd32ca471e4b758c320f3c5ba873b0c75272e5ae8b5b1cd204aa3a0c6a5114e1b5c4e585890e821132751c433137d3a8663f8a769d3f069c62f4e9d8e8a1c9274dc2e30569377e3988dde9d33179c6734e978df6306252dca5b12f53a564b18e35838e053445649bd8efa38d218dc9b311ae1df44674285843606dc107831a850730b461784a9050a0a0c4de4e938f6223ca38fc7490e3d0b260f382c89d23164c6da4e8f808a185a52dc64313211ad635a8a5a97eb33dc67c8d5917e93a362d78a46844f089c30b42338466185a745c0f914493a264d68bcd169a1b12743cbb91cc726b45e68b4d1cc526564d7887913292f665ec8d169d0b1d2406485769d071f3461b4e819a3629bc3cf89b08e5714c43954e7f86e2102c1e742ab935e083422c84570555147628e87a71a3629ba73dc03b038d265e16c899698a331446be4e759b7a126c6df451d9cea346c28e88f317ee39ec73f8c17136139fe4d58041084638cc5368a9f1749)))) (q (q (q (ReplayFast.packedGroup 6 0x3544265838d09e2140c2168ec502820d5c04186990ac2132c4d884af0ac6140427885031cb226b44d7834d0755020e4d58d810596020c49983469d8b26c42b0850109e2010401c89ab1cb2311c400c38d027a13c4281802317e60cf40408ec48d33158c2b0850109e2140c34c87b113611a6634c893d177e26c234cc9af099626c44448bbf07da21544078829085a26b40bf83ab03d22b3401f8c310d3226ac400808901e2010c3eb43ab935e311c01183ab05c21d2475d4c47885a188c62083b1010e311a6c9ca9d1d7935463d385611aa22efc4d84d518ac220546a883111b2615843aa89b09b2726ac0448bc3085a215444489b09aa324042b08935071a13c42818d9317ca26ac3aa89b0999735441a34be585962fb2581c9ad154a0d1c0aa89da8beb057c1748270871b17d44d8838d0ac6140427885030ac22f1c40a89ad09b205fc4d786bf061e2c0c39287ed05c23784789815f00f22a940ef4b038e62332c4d545f593620e342b1850109e215842fa85610ac626bc4d886bf1f0230da2fac9ab111226bc35f8aaf135a26cc18889570bea3e1402084cb111205fc5f28aad05f21ec41f645f5960622bc19188d50bea23b46658720964b16cc3f3496f8e9a186a2fac815164a25bc2fa4f85935e3c2c3558f838cee2c0a7c0cbc70d421a8c3334f7f8166188a7bec3430cce1d827bdcacd1e0e0b12747cacd068d396640a89ec9a97028c78d4d4987b202941d64ccb82fe132c0208735183f2ab417c4c07899a3d6a5f8c66719bd28062208c36871b0e344d843bd92ae252a1c6c561071a20544f689ab077a35242a844bb954a1cd21dec561071a20543dd8bbe871b12ec2b18561071a0ef44d546ef87520d540458e8e877b26bc35f8c37178e26bc414882b08810e3628084f10ac2301c3ce888910aa10b404483a8827b0c3409e89b3066a0e3209ec335146615842b189af09e214047bd813d061a15542a4850309f226c437789df135a07bc0bf83bd1276280418c80f90d7e2fc451985610ac626bc27885011ef604f4186850309f226c400083bd105611025f8c57705c212c40ef8161122e231a547c14d0cee0712377c9b1077a26bc35f89ab000220ac2208c36877b26bc50086bf0dde15f41d883bd151e1bbc04483a8951f26ac3988551135a1c9443682e109960c1c4ab8c1f02a60992377c42d0aa10f764ab83dc8dd3010c07843dd903e2fc2127c9af0e521d0c392416b8e96186a09ec30d136215847bd8501146605ac09e83130f761a220b5c563135e15840b580891356021c04580010a0213e42818a3307ba048c127842d10da132c18389ad02fe0d34547882b0e460eac170866319161bbc18c89b30dd21d2c5868792951f05fc4d584cb135e30c444b84411001093e4d580010aa220ac49e8c31049d0f762808a33066a280209ec017002a10b44f1813d19950eae57e8afb112d0d3649e86d30da2375c5df424f935a05be552817f09962b3450c8347008a352c44c416b9ef6140427885030ac61584519825702de140c27882571ef614042b185610a921554519816a82df0c341d48f6d075626c421680170002005426585ef085628044d5813d0aa220ac49e8c31135a05fc5528acd14320d1c0228d4b17a105ae00b8001002a132c2f7830d18823c6c50083a9027a05bc216842b135605ac1a689b10aa2093c49e8c31135a05fc72c416b861a005c00a85ef140204f426580011efa093c49e8c31135a05fc5668aa5068e05ac1438a8f09aa0f727bec55113613dee1868f7a9b0326ac1658bd104ae31cc02e8d809ef7158400b80150bde20544d889ed135635242a84dc9861e37227bcc79d15e1109e2988aa7142504a64d58085084e04a40784f77859e0b0430b4f75935610ac07a43b3810e32741d940a5814a01c41e54da999a636a2246c9af05821232620cc4107553c6e0558c411ed9309e53589ad179a2f5478d4b2b981a206c6138b2a97a71e9c5e94f7380e202341d54f719356177443485f89edf26c444187b10f0e1f9a7b6c0ab01460eaa7b5c2cf040e0a44390437386e60c6430c4f69863e1c3208ac5b302293d9e4d5804101ea2c026abc2c9137d19be0908a6b17aa2fa4607866f1aae1f427b2c9b30632114c61e4f639b8a2e2649f8b889ec3110452c4f5f935a077c6368aa49ebb240c47a4f5b83d200ec71a4e6795a6399c2d7863c967f19cc59f4f598b9e0d2a2b7c6c50add2eee60c8bba9eaf11445374f55879226c407c89170e213d4e3c18ad89ea31acc55541f9810227da0b2cbdf17c226b40fc81649e9f054c4e34f4d86e22a8a759c86d103e3aca7a5c62313bd3d2634f88fa9e8f0f2c39d87e69e8b26c43c3888f0fcd2ba62b18b1a936b26ac04482cb136924ce0a58ae903911f460908a6b17aa2fa43c887d11266301436287cd13153d0e103820d15f91e963d28c8f06853d0657b84cb098127964f283469e7f14cc2864f3d8f5235d24ccc15f133135364058d4c92a70b8c4a94115822a124279dc7370e410a36170828c9e7326ac1658eda9e6f02747894d15902a345279ac773150d3cce4208f208dff1bfc1f04f3185da15ca797c2e916913cb64be88909e572a940f14e2590163c8a08ac11503b933ce4d587371c4930e64208cf3068d126639b872683e726cc0af8c3882cb07cc1a3413982ca04e2249c4990926) (ReplayFast.packedGroup 6 0x202c2d64047808e26aa5f7c6cb17dd19be2208f688b17162c33741fb8b1607ea6bdcf61135d34a640f8d288b37067c2cd4d4584063612626c1751899337e79289ac991f3c2c4d74c37986e26ba217c4cb1e090b4e21782d296a73b6c4d54a6d9c5226c252cc7491d59247e2658e708eb7346c48f45098eb6142252aca55135d01fe1c1807e887f20ac21f49f794b226ba4c0c751130120464088e1c938f204471c49a1801e26821f3c3e71a8925be7518e7e929f021c62048ab803a00640b244098046007c0b243f7935e1afc3988720874301045364329935a05ec5c642c58d4611043508419191d070e170874904c9004e009840f08122bfa0b8c09d074227da009c5351362222419b8333067222ac4d683f7081e102420887bb0026245c3678d6911e6134c5fb8b5314ae05c44d8891711e62fdc6b381c30d7e1cc45678917190e23cc35186670f7a218c6b4832912de22240ac891119be04f44a787cb138e09943a28d1683870cf404e89c282e32b3475c88411b0a2e940ac8149058a364c5648b0915ca0b841758aa5068e2bd40e18c8302ee16cc1a282cd03ba278c0b8840a96a70cdc4d887bb135a004c3678d6909a60ccc19c83f7135601044d58b53153e0cf2009c333067222ac2088ec5135a26cc0af80131af53b1619e809d13853ae618783d513c53abe4158a049d1f222c48a86f08907048c099848291570ce419988aa8caf346c48b89b30a7a195a70bc9171c2d393648b8f089c17188c4f543a187420f2a6c2c09d1385253e4a78e4c96272c4c58e4b1192ae2c425b2cb650e46028416e854304c902c60588d849c0b26bc34d8f108fb30e7c3ec4d7992a235e26c5c1df00aa362a3c6c31107361e3445643138f6226c2184c309062536064d987b11be21e1c48b8b0d10c623ec75788ce8cf3147c102808907520eb45e881631871159e4d785670cf129ee2648a7a9afb0b6c75c40a3814601c41334d51815602341334d4786220ea241dc27503ca05da1f8c5ff0c790f9e6a383e707e120e641c883b0c81333e39b8e051d1d28461878bcf02ce278a4fcc30d0751153e4fc89ae862b153c508430b86160c52626c9b1122e382a618c4cb18a9302e28f837d07512fce102899697db26bc3988d9d0e41294e48b8a5280ab077c02a8490970722241f64a558afe29542bb4b379406076250ec08712830f641d6493382c21242482c4cb1cd51c362be8c7b076116764d78599196a2cda10fcccf067901fe03f821e82df05bc2ce894482df05bc6eb88290e1921d6043825690031a6c48246df90423252367c9170f62294a34cc1ff0576226a33ec017002216f429a83c48cc320244d845c38ae217c4505808b085a0ea22d1c73b087221522aac2bd0a3e08345f644af841a147c5e844458eca305221fc6cf17050e664d5886d0b450e3607c878707910d3632c81df00aa2d7a143c309062907ee3378c4c83a702842e186dd0dbe2c220e8c8830cf905be6eb8bbe827b1afc60540e584ea3c82071cc410752058c1a38019011a210a06dc0590c45020e18883a68063036c07280830ac2036c3dd8c61095a12f4018838d0a0213c4281825718823c6c1ea89ad01c60ba44a040e581022fcc2f740db8ac2020c06d8e591361036e09e84f101ca036c2b185610a020ea4216816f135e20a4415893d08821c820b7c551136104f628184f1071a039425e8563135e158404184cb0a0215242aa87371c0a04f472c89b0827b31040fd862281cb036c2b18561010600c46a884cb027a140427c85030a9215540408bf3067a00e462a8355085a0e64072813b1362186440f855081cb039405d816e81b712f404180311aa2132c09e84f90a0615842a485550ac6036c1878081143e2fcc19e803906ae07442658039010e022404580e510de26c44d786cb135a01345528a190e6e3cec57e82e917ce1aa43a5879502c217c44d9866112ee1e4a0e8c0bb02dd036e1c684f10a0615242aa82570176036c4d8803f0a0613c41c68257097a158404180310a0215242aa8e5918823c6c1878347050e26b407184d5081505be4d6809f161103964d786cb010e022404589b10aa220a44158c3102de26b205dc2750175038e4d68347154a03944ed40db9aa2132c62a40bb84ee35f41b1836b068d020e5f989ab006204f404189ab006202ec4d6408381720cf2018cd5109960e3427885030d3212b4018801d007e020c018801917e6354401f801b0d3212b42578563135e1584265838d027a13c427c85030a92155406d842d06ae27241b58a19136229444038889135a35f412b8b0901160204050833d06a2251433386d31439036e01f84cb18aa26c403188750aa228644038666810726ac62a842b01123602018c699095a12bc6a884cb071a13c42818083069a00c401c89b10ac204f428084f110ea154472c8667071620043118932806315842b1850309e20e346a884cb0d3212bc2568083069a074425684af0ac61584265813d0a0213c427c855502822fcc2158c5502760d840b389b10d1215443d68e59103e20ac49e8c41079e30c4040843f143226b419e844503a6038c06d803083a326c468d89af11121a242a887ad105624f46188a19135a074426c87051d7524ce19e808118810eae0438f1b04ad0d364d58041069a10ac0a0434d9356010416589331871020e34c84ad095e)) (q (ReplayFast.packedGroup 6 0x251e50583bf0a1d17a64428c8119a634b42aa87a88b33023405689ad054e0a8c14e8293026616641a8802706ea147c44285e9062226c43d886df160a3e2428586a11366245c65389471e162c022f4c355094a134c4d886df12621a846404599815a147c1538381067a219c5538001023e27e44d989e30116166463286d3077e1b9a2ccc4411f5e26c22aac599136622445868ad30e8a179209bc4d312062b32076c8850e361c743508c8118d217a463285fd1cc9031602d808d018a032406080ed01d62c8428f8555015a0cf42de89f880b702344d5805b015a155202dc9ab018a030419e8137023e266c40580890a3e016a4cdc9ab1c6e26c24c5c4d300820d524aec0890a3e27e24a8c8ff0e7a21bc4a8899a811b02344d642f78b66346c248408d85ee023438e86bb0d7a2574359829d0532221464080d71f6226cc7d789b0930f22d452688b092bb0bdc04686bd0d761c744ae8299053a023435983511f6226cc48b89b092bb334c47947a990aa29d442942f7811a1af435d871d0e32117422d8cc3196a21e44d5888505ee334c4288c691bb616c44d842f799a621520fbc86d0f51023604689ab019203140608867154e26cc0fb82f690731e9c48088f485ef3ebc4d841f78d421a8c6348bc71361023641c895d011a07dc4d98ef105ee22446c089b092bb0a8c14e829908a229644d68fb102be00a424889b11a363b3241cc1f70d421a8c4428fa319011ad66348c9484df261c3e6898a82cf1a8435a408d83ee22147d1808d04de2962046c88503ee02347d4867712061d143a681670f6226c20b3cdf7158e2154228886310de26cc39f890f02cd09be3508a1e82cf22cc4ae89c0811b07dc44289ad1f460a7414c808d019e032c7d889b310ce11cc41c8c87143e23ca046c1f702ce07dc44289ad1f460a8c14e829906220c3c1ba808d02c2057c4d9826f0ce63134640426f936622447d188851b2a334c64088550d46218c4378ef10e8a1cfc137875e82cf059c2168df11361059e1ba8fb303ee0a8c1498b21135a22145e98e3d0a3e059a50fc6a3190120e63d889b084df243c1c7408d910a26b40468aa503be07844d88d1b0b6632543d888390fcd0236590826f011a01e4274826c811b02340388b211ee6287c1d6426f84ca09bc2748d4a8ef7099413680791549059e1d483b10afa059c552824d190507de7d9873105460a6414980c901a60fec20688851f4607dc06a80d7154d07de4d981f71366035406b88670ef63ebc4d841f7814e3dc47db871b0d421a8c34d8805088218f431f8c691aea000460a85b30142330c18889d1016202b471e84e903ed3ede06a80d710ce3ebc4d8477b9f4610341fd8fb305460a4c35086a30d36201422085ad18d21dec0008c15088a22ec6618311073e02b471e851f03ef1c3464141bf81920a8c1498e1d008e06fc08f81f69f6b0c3c71e489192fa1d3448a8890926724cc6604fb3854e0a743dd8411160a147c3ba4fb1954e01ac78947d1969a1f427d7c9171d993eb66c58ac89f571ec47824fa98d361262099c133005a0cf2760c7b11d813e9e3118c409f4b26b431180550096136c0f78a089d833e04782433f81aa1eec661833f00023b122cfc6a30b3d209e4138b169bcb054c6f24a0b903e3b024d3c35d085a269a023ce1d008d269e1ac8045134e282a7d1c5d118c93e863ce868898eb00fc63a4f9f8e8a1c9a7cec7b117053e6e17082dd144d3e663dc84309f2f33246518bb58b422ed23f0c9af0d361f824a0c0851281315e1a38aa50076315a7cac7a71bcd3e4e60f81c0833b07640ce8490968b2d144d94f9182b215ea781cf911361394e6758d011ca633e2743cf031d0d3e463dd8337177d3e3e6da8da3952a3d8a1a6c9ad1366057c26c8f65012e3c3c1a649f1935a065c0268cde8f531ea442a486190c227c224dc49b1b453e3644785788caf245c4d989ad0632195a225c9af0ac6112a3aec5310eb9062e0c5833b0ca53e2e3db88f8814f17b444287490c7d01ce03980a704cd32663658c98949f293c4d941d183a226c27c4c3430f0236ba7c3c2070d7e17da735c17b1cd53e164d9891706353de618b83d5079105566c58155068d3da6444879d1ae93d864d68aad0c4607740a58025038d3d463458c349e7702242574b718a620dd45b84b1f86822c7a2ccc5990a1531c62288c708397072c5af4f2589aa136c4df4f218ff2183a06dc0db07593c6e265804102813c466d588b91b5909a605085ed04d13c2e26988fa8b2326cc48b85909e1310241f247b38f661e1c44189170b621f9a782c91711e53b6e1b88a1c9da3067c0ba8ec5922e2dfa75dc47b0921394e6808e530ffe33da756cca307b6353a687c0971da1241e48380b31a1d20363d7880c8a17142c2874ea38a42252a73fc91713612cbe0b08683165e26b2570c2bb15c139c61028eba9cdf1afc3988ace912724744494e3991123de2714c5b3170d156e2ad8be09127224c3784b8b935a13645c54e1d808a17c25f0c4370ae52f7e7c089b08b9b17342ef872296cf05fc5b342c7804200640ff890a85170b1c1458640941b0ec4216841b10a5261621c8d5e8ad315a45ef8443177a2ee45068be08a7f26cc29f89848aa701142a94ccf8e62333a3c6c39d0f190b1640282c49b271d247a8456f8ade1f426c2c3851cdd2c660bd8b188b5b) (ReplayFast.packedGroup 6 0x1694062871d0d421a6c38c40c582c22b242d289b1135a23dc47d84ab0f5e12446c58e0f0b66001439488bb018a1aba43ec9551c95211e43b810f0efe0584151829d05320a4c481887d0e3a1a8435188e919b6211a43ec10f0efe21f406b80d5116a293c55348b581a6035c43b8843021e11d43bf8161135a0a8c14e829905261bcc37888cf1f6121f638a89ac908f26b43f385b3092211c452785a50e331abc23e46f1920616944d689b108fa001437888fd11fe25943e586410c7e16cc2d787190e8a1244357867f0e1612ac0628c8710e60d2c3ea884690ef26b40648714908726ac0648715135920d618885988eff245c4d847298c7a190405081c288eb043c2a18475119e245c4d8410f821e26b21a6c53118dd0c262988508850b1ca47cf410f854e0a7414c89b1021e035406489ab0b820a144d18a7d0612329c1a643099362043c14289a31986329c7b24285853a26c408782a3050a0c2466e865719850c26087829d061226cc14282a319ba0cfe06a80d702de330a184c299053a043c142833f0b4a0a8c149847d19ba0c22357c6af1356069c0ba867f12aa20642e98b6512951abe357867e8613035406b8cc3174a0e1418446af93620c7c3f38ad51a2519fe1b8841b1d71169613b8ac888fb2b245528c8301fe0d1c01f81c1123e1c6c0f085b315ea14d4132433f850a0a7415389b1021e034c06489ab0b820a8c382833f0f762f2466e8cc2867f043c06980c913561d245b589b1053a0a9c02d85c10b4a1a0419f8e13000a0e1c382828501aa035c15182990fce10bc4de85b30f2a1244552847f08fa35841ff83f506ae06a44fd8cc3002e05ba19fc9b10f3e2b6a142c10f054e0a742e08161021e034c06489ab13620a8c14e8299052619fc48b85a502be056437588c7050a330c46c8543067e1c6c70b8333123e0c3420d84611ada241a19fccc3000203244d580d31176035c1c2891705460a7414c829311862db431f85b10142177c361833f08822cf448f814d175a0c24421467f821e035406b89b302b605bc66145a592ee1d2433f88d082df0c346c2410f93620a9c15182990f620fb4428885506f21abc407882908821c544d98215021e06dc0af8055188e147a087c7b110aa21441bc83ed1366203c4148441042a0a8c14c810f1bd626ac0b085a502dd043e33481df00aa043c623851e8e2b26c43d8880f10a220a4220837907da215415189b1122e329c48f81b7159a311c28f46af86f22c6a33fc8d70cfd0d364d9853d069a21f233fc8d91c2519ae2d78f2080b7016c15386e082ab057c02a8ba91e2601e40aa45e9807e07a40e0410381fe040c0e245999bf6292c45a84d3037915c626984cb11ed155643189c08a6f08c43f844e98d361c9a13ac73117dd096e63384411de10956299850883fb149466340ed82b22b9a046c08d19a5031633f866a811b36747d1406f9362223c5964067894a37b202dc51f03fa019c046805b018a0a4c12a8aa708a20d4406780ed00de2f1426989311361095628f81fd00ce0234149825510422074220806f04b612945e2886684b726cc7d789b084ab031464a89b083fb016c0628b20811b07f43d889b080cf023414e829300ce01bc12a41fd8d36240c47a84511366329c4d841b78046007c0a58aa51c8d031604682a3053a0a4c0fe851f1bfa023414e851f052607f4011801b04b6016c39b8293054602344d681fd03ae035406b8aa71366034c43380c5053a0a640db82750bd22b4c3a6874509d22b7212dc06f1082096a274c8730a6d09d60eb8023003626cc494814d04ea24a4338839f0a4213a43b688b50cc633cc3b388111a8509d6420825a83af134c4818896836f0e7c0db864903ae1d24331814b04ea13a412d41d7949216cc11581d719e615c468d88970e2a134c47b45379d9e21dc39f43b383d2391a0fec08d053a0a4c28f837d03fa31e40568cc3023e106c1d941fd81aa035c55389b3054e0a7429b82a30532155400288c903fa0d1a2aac0d501ae2a9c4d98555122e26c20fec16103f915562aa80d501ae2a9c4d982a7053a14dc1be851f10ce166446c88cf0f0e26c22ccc0d301aa031402d82a3052622ec35780c5011a0a741498599147e022c12a814d00de20d476146af861e1dfc3dd813311f23c0405686af0b851dfe187841b117626c46ff871b0e2624c42e184d31ba9166638a89cc8aab035406b8aa713660a9c14e8537068e15540b085411361155614c829d05460a9c4d680d501ae2a9c43389b30a6e000c2aa877f0b3217a606a80d7154e26cc069805b0bd22b4a3bfc71b026e23da2f4c8850bc916664d98555119e1e1c4d845559a3601520fec9b30efe235c4678d1b00a901be05681fd00de034c06780cb196a00045538867136626c436f84af88823eba05bcc9d010e352c05b41fd910a016c5e987a701ae03546618d7510ce00044108441107101be02d82a7053a01bc06b80d5154e219c4d9853713623e1448b8faf0f0e150438d88cf05ce37fa037c06f085a282c28f82a7053a1dd2037c08d0a3e053402d89ad054e0a8c14e82930b32003400a837b00de019c55c84af04b23104188830f1a960d1c0018137116217a4350806f054e0a744a3800300de0054006888500b60a9c14e829903fa207c2aa41fd877e01ac03788850a1e07f46ca816100da070c2f686ad1931))) (q (q (ReplayFast.packedGroup 6 0x3d9c0bc817d0b6916ee1e783c90e762bd2282c79d0f7906160c2833c899b26bc3a4872485e719d417987090e061c2c45944778ef21d8c6d7445590de1ea2229c9a508ee16ea1acc359013e05745d74427984a30ea1fdc53106ea284a19fc7a910ae208466943098f4e1ea2153c375084d0a8e10c82548157011c44489b080f301e405583ca80d71df477c404780d626c46538046853b127c30f429990ce1b82149c3711c15035e1ba851f188102ce77d87b1101d011e059806b135a011c07c805b05460a64149853506ea186408283d5155a0f644d889d1068e00fc46280d7038102ce05989b0819330143e6878e816726b415380c91356011c035878314c60c2407c805b05460a7414c8293081a101c4f5833f155a2e2c38280b2867f3a4c77d87b10e361c7441585350f7a0f1405085fd0e4502ce4d68aad09962314059803f0c450a9e023806b135a0c24151829d05320a4c19f89ab054e1ec476084cb14c6114438280b309ea39641ba8855159a311a153c2a70dc10e163a2863e867f01ac1848ec1008e298c4d682a31f3a1ec46f78f8111f610b42668905155a0a8c1d08acb10f10c2629a829d054e0dd428f850e85ef053c0f0410f8bba1882081c51f036e04dc62340d789a6047a06ac6231ade35da035c299053a0a8c02d804701f2035403589b301ae26c43d8885106f21d24081406b936626b40358c3c820726b426c853d171a196455685b316e901ae4d6899900d6115206bc9ad01aa26cc59c82a701ae26b406a89b316720a8c14e8c7702b6337206bc4cb16cd035606a89ad01ae26cc14e8ab3067d035e14e82a7136603541848deb05460a644d586af0f6226c206ac2a7053a040c4d98deb13560a8c14c810f1366035406b8aa6821f26cc35787b11361011e08785e10a0a178414c82a3021e011c4d98453135a0a744cc806b08aa37ac58a89ab0142025c0af8de1070a26c417b87b113610bde5b0861d08220fec52b82f70e36085433f8d8a85ef028404b89ad02be2bd431f85b305ee191c3ca88f916522a942698bce870b0a6415180471366114c4d6829d133237ac6f085e113560e143d889b08c3b29bc6f382f70e3618ea22accd1005219621c2c097101e2144414844110aa10b41c289ad02be085475c8d8a88a7011c4d9810f08a6035c06a8aa688a7178402389b31bd626ac15182990de2178402d8047136637ac4d5861d0e9226b408782a3053228bc22a8453094a250c65a868f101e2154428837910522fbc3568605014218f456685b30c46124429e847707911bc635787b113611bae2e8843e8d5f0e144d6880f10aa21441bc88290882085447a8943026e147c623468f8f6226c230ec5e1008e26cc6f589ab0e921b2c7d445e1808e0a9c14e81028bbf37dc6548fa8820726cc29886e28167040c0598ac88bb72f344d68bb90fa1172e2388eba89471ce44e0847d929a252a1fac34702130c3c1984105820a04245124385902a32b21aec3ed10d21ee420c885686b314d469d42518a6a099469d8d16808f011c15385351d3508c65698a4e837f245c77e8c16823f245c3d888f8818b1e9c53740b1812e2a92057c9030d1d011e4d6804701921c52023c2310f7626ac23e80c5116e150c46b88d9135a043c151829d05320a4c4d886af0f3e034c45d80af1986047c02385b311861ca43f4871b0e26054c2f0891f134d011e08789ab0d5e0a4c14c829d0546016c23e80c5116e034c11889b10f3e236446b88bb015e330c093811f01ae0e143da87af0d861eec45e85430162043c4d586af05260a6414e82a308fa031445b80d3046226c43cf88d911ae22ec0578cc3023e035c1c287b50f5e1eec45e89ad0e361c4c0df8153008e2b4c2d7891f0fd220244d341bf935625dc2a182650922028412840b18c7e3ea45b680a10bbe0e441e283c908822cf44e8891f07ea05341ae8c7b1905011e38989ab0722106c05884a5008e118404585db1aed02c6389871b0d86268c47b84d3114206fc2e58b3c815f26ac4bb8543015e02c439480a10b6618fc248871b04a312ac3784231935611f44bb80c5116e150c46b88d9021e0a8c14c89b10fce1fc42d9823113a22b4c35780d31176094405780b10922028425584a30c7d094606980d5198604cc000811f04a2383470b85df0dd5094621785e106b2269c1ae80450e2610b4128861c8dd71c6c31f46af8e2a26b2251c71b11e511f608782a305321abc23e84a308e211ec24885b30fcd128e4d684a3021e031435788c702c211f437588d711b20a8c14e82990de626b406987148de722ec39485b3092212ac479871b0de618fa251c9ab01921c5223ec9ad0e2a043c06286eb0f761abc46b88d905460a7414c80c901a626ac45d89b10e32231c0b0847d0e52268c2d984ab092111f646b80c9135623640698ef9117626b4151829d05320a4c0b086f30e52169431f85b30b5e11f438d871309222b4c25181bf0bb619fa38cc47108f612442d987288dd7043c27d40a58c460d1c0528c408d5f245c4d840c5818a1abc468891713611abe4bb86af019226ac06980c5135a043c151829d05320a4c4d889170dd62ce4238847b1332124405085b30c761c6c378c6f111ed1abe38a89ac88eb3ae471640c5935a1c5442388771086043c23a877f05460a7414c829301ae035406980c5149e2a9a062c161135a) (ReplayFast.packedGroup 6 0x175655287d689d32dbc02340bd979a15a42238a751886346462880bd1d0e2a02068ca1b01a1126668c80bd18a1046e6288d1881a322dc68c40bd9826206a01bc03717722ef42218499006e2ee45de8443017a29fc27489b1006e02f436b8a7f01a2310c08d44e9980a30442238b2a893329e453f881b17722ef422184471825046e5dc8bbd088626b42238ee315022d241f58e6281a3310c6228c5d0aca03443d882c117722ef42218041135a111c0db8a811cc61754344842d06ea022428f80fd02363e9a068cbb9177a110c5a483eb0f16398c54040bd806e2ee45de8443088e29d201bc037179a15a201bc9b1001600dc4d8887f017a29e436b8c451522268a01bcc1114361b5c53f8c4518862cac274803681731ed4496403781a21854213869b0e92126436386c9063e24b464d89ad00020af401b895301720632068cb4907d6309a01bc03703220ce40684615966a048461344e9988a109c62187b11566309c1f581210d122d2459a861509d12a4654889ac95730fac5354ab38d36309c0908a5916692a460c982bd0ac62bbc44480469503304c54040bd980a02f436b8ad718892a0660789b8817b21fc15e8c0514ea07fc56b8a81017a0acc4d64a8196920fac613492d8b6224b243fcc05135e310c36b8a7514f2309c0908b350e9236ca31bc45116cd109e60c87cd084d13a61068749057a13a436386c919a618dc13b8ed88c6f048459a82bd0c6e0dd4215808910fe147c18783a88bab1d240908b350d663bc435086a30ba929e660c800b0f9a29e231bc3ed18be18dc4964a758016304c50d4a63910a320208cc11901f929764d78a4b8e9236ca524c569180a002c6088a1a871726cc1c5815b02f2116418f82df1ebd28be242813906a5289616782c10e41273619c89cc943f2a9c55e4a13922e29ba505c2c116a5277e0b08683135a0b742e245279e6e26ca28cc5270a31264e3628992939b107c19980410b4d0dfe43687a886570dfc19549a78112147c4cdc2111811264e77a8bba8ae710ac4ab83a9062231f2176c2ed0a5e155c2b9494f89b615ca32dc41f0cb5251e493835285430b8416e8afc842f0dc475c408f82f633b402d82a080f701ec047837f042e32da48ecd331359241e34d8c8e920b26b41748b42828f051c0a7845d13f523de1ba8f4a91d334c422448d7861e132c70f48d192ae2c441a58a5d039914de29b87e6919b2d344d648cb84ee0f6468748c98f3a20a47a9418593663d940c2489b935a33f40bf89da912b0e1c65e485b8a3e20fa42bc80b10b520fe450803108a21452417cd0319c2264a3f4c8c51cc114a621589f88a4b24c44d842a78a3e0a9a20ec9af0d3614a21f7c9570a150fa61f783e919f90c5629282cd083a0c5233ec3370ac213022fec4510ac6139a2dec17f0046007c00d84d9160514a665089ae89ef0b2c44a44e7841a0c8a1acc54312ea14221a6c623068e17f41e7432386ea0d3216fcd1b09b223ca150c5651ab90996216841b1be1060e59b84908247114447a410788a20952019c9b1020e1cf43968033111e027c10287b11b4a26b478f857b1366058448b811f024615041c7883f12d60c8c2aa885c806714d404f81070e6208141678033020e08140c181bf13662c544d6403386ea147c44d88571b4a1b8c3c489ad1f223c7c4d98faf023e2fdc269826518b6103c2098b5b024e351401942659be210b475c8cce830708146d24123923a1d34796410d98923e3a083c2cf135e086408381890ac629da083cdb9135e0b3c0868183024626cc4d78219020e3c7c4d64123859e20bc4d6410d84ca086429a8e45013e0b7c08680cf01960d644d989ad1f2232d42de867d1522232c3f489b101f204740918bd3068e1ec46f889170fe210b41b78e3c84cb20bc4d641838306134c4d881878f6235a20c1c9af059e0a844d78219059e099408381830a6a35020c1cdb9110a2324216886d0306061c2738461007e1eec1a9836f1659139e59086231a5e10b44f142a18bc226b2132c82f1359061e46481831b7210b459089af05860b3c4d7855905be08644d6817b105e042c0838cb502b20784132852909ee139c67e83b10afa0fa455241839b722c844d782df04320b3c187830d119a234416789af04320b7c46682a10306061c63f85bd06552346318810b020e32d44d68cbf02b207841328aa509ee139c6a548cd935e275c75048c99b7237c44d848c58856257203ac20900e90ace0bd82b2918701042658423066e050245ec01d1b9121fe0908b33085602241f58b49017a3cec43f48b796563142326c64d1102190245ac18d1acd08c611889b29143143c519850c895f067c0ba84ae90ef22245d845cd9056173242bc019004233d2423c623129e0d1a421c52112ae1442404c8cd11f51fa604b807904d51f6622088f28fa31cb439e89c0851f0a3c56945bf802e004422b85be87cf1f641f3413f935a26cc4d48d09027e0552161c2c30a9a13446b1479187062ae23bfc4591e3917562ea88691b511de65408ce119dd1d8e2988d888e3b145c28d89be8e3304843c84715840e285c39247138a96155c4df4709870e316a382c88317ad1c0e4d6815f17f11bce10c87248de303e452746af97aa2fa22f3c5e706851a3e20589de814b0dd4052465b80262bca30ec05516be077a2fec3170cb5178610c8b968b6b)) (q (ReplayFast.packedGroup 6 0x53c2698187136108b6350818105c20d0c7c581370e9239c20a7cacd1432188c01c814f0679087e240818105c216cc265821f14663ae428f8549143a2a9430f84db09aa0eec18886dd08160eb4040822c8dbb06047bd86ab1f061b92353ceb9143a2a940c08a8f0d4e09241d643bb89962f0c3c8822d849a09244fa8866843f16cc1708481099606043988eb90a3e28745528a090c3e136c26a821f061a152436683ad01160224040822d049a092430b8c750392311c01c81470679087e75c851f143a2a94265873113c62f0c3c88363011608b412682490c2e31d40e48a8f188e2fec01c86dd0bde087c4ab83bb0f111b3638d818108161f847bd45498a921b32353caa503021a9c5478f7b059a102a4fac039039112062d982e1186e05ec24089b30f2a26344f1830f154a296416349c39466212e0bd82e115c218cc023448189023eac4d846b185c202bc33b89031a361ac4425861e8903120461b817b0996263a4cecb7503fe11d24c7cacd1d7206dc28f88468903329c4d8447f88fe12040c1498d935a05ec556879492fb1eec73f88f2929f110438b8cfa8a0b21b433385049193245c4644915903e06b225ccbf7097223ca252c4a509a624c2464cb11136521164848dd1199a28b4784856c8f5b20544a5471d98321f3452d468d984219a63e68d8c8ad330144c7448f88923e5a20aca351aaa353c2c7859717690d8e0448bc083ab26cc19e8aa713f607543344361922e3dba0b4c023003a3bfc47c84d300820c3c21582c906a60d841b181690276123c26e871d11ed0f8e35088f4879b3b4c4d643c799aa15a2087c731021d0aa61e38a2907990a861a184411a450a7648a897d13e907de290895707f507664d7856503b1026e04d89c2835b21b40fb419f99ae2632015c2e10e920aa2013c027172e0df44d680310002067c0d68207053a1b0c3db86670d86106c01588c9136100ae10385350a3e1b8400980010d9600ac20389b1108a38443b489ad10ce3ae44ce8f0f16d20ee4786429d966226bc661845d0dc1009e3468001135a26c40d6819f0cce1da45628b970f06291420d80310f5a2e7c29a837d0a3e081474b82170f22278c43383d707a6009c102837d08360cdc0d6819f0cce00c416787ed159e39c4015840716d1009e1f1802713fa2b0c15084d509862b347b040278836278c19b8027082a2da41dc80e5133d009e2038029004e253c71f81ef05391a3600089ad13622e5c018868d1112011c6ae468d935e064c346845d0dc12e7e3c88f0e972f2e5c4d842438486035a5cbc1ad033e199c3d6888910a12e4640a8e10971f106c7a648659a4a349c5168d1d10ca333242cc42d083621624bfc91512fd282e50589aa87df14841f747658eca33a20ccc19913592dd60bf84cb15992dae6de88df1b7d19f6265867c96cf2fd44d84b65967a262a5b0c72d1d3921d613b88749687287c59ecce119d50dde7558b508313062415d82b483f302741bb81f8967316845494b378a6a0e1c1e54b119a3626b4174815f0096060a581c7311c45283e04f8b15141e2e7a090c12117d62f3438c41d9935e034c17182a880c7018c02b83671586076257ec2cf0e6a134c74a4183830626b2579cd0b1a221392577c9ad09221f5c17583e915492b9e07980fd0c9e1e5a287c52112ae143a56ec5430a66233a4c7ceb50f9a3632321cb491742248a263cb4d0c85127e0bd8cec805714d4370851f082a00ac3c189b08057263c1888767133a1e442be83d307ae219c014802b004e0d6c1aa849f0986131c4d687d71586198c63d4331861e0fa41984adb956a3c7a56bcab515c52b260458f76957b0dd4540485b86ea14c4730885a956714c43c44a91925a206a542c56305452a06299820510b529ee38c864294f310644f64a758e76220c3b14a73910620844284a6b98321f346108bfe9443333476f8a1f07ca33ac2048dbb19aa396c51043eb87d62fac5e68ee0919b233472d40d194e6034208dc925125a286c40d811a82070dd408143fd95720ff250fcd071801277e6838c529317341c54249619a0a314a3bcccc50ef1254e6628cf092932edc3bc4569976e33c2005c5690015110e2218c10925b110c60949258886002a484cb91129104860908924920f048453543eb87d6249245bcf55136511de23b834282df00540b7425b8d66096a0aac1551359162e0bd8c5684df162c13748b5802a287a43fc8b5135d15be2b08c70887b375c7c442ed8b1615ba111c22313bd063e21e82ec828f063c0a3484f902a2dca159c2b3135d17862f089ae8cb70dc432d48019202262a3d1c96112111b361668a7a8c7b1b34691459b8336166a195c0cd065516f648389ae822716cc17081130c790b0e2de89ac840310a416140ed840203b20d5c19b189905d60d5878b02ea19923c5c61513611b5e4428c6910b918e620c87bc835705d459a8121184e310c0ba8b35024229ac22181ab0d6602f4397869b0e4118564448046893331a479144458f46207422241f78f3a2e3a0bac037199a07dc0ba89ad03e907de5e98889136105d601b8ccd02ea310c53281ab179a15a20d5ca75093105d62238731184e0fac5a4861502ea1f8436b86bb0c7207dc42781ab10011b5e34d857e8c2b309c1f58b490fc21af439886150d7618e479e46158d3615fa0d5c5611c5505d60ba81ab1c09) (ReplayFast.packedGroup 6 0xa0e71d8e17004e1102140c17b030229520ccc21906b905c660c832e821f26cc3c38917119e0b9c2a040ef969a396a075cab915222d3434640c58df2154a005c2070de5001e30f80eb01de001c6d9856506fa2bfa003c0c50d3606044d887b11366245c217844701de0dd430f8633179a08a40758dab0e6216cc20d810f0e2a15842098405081e152c2ab85651b9a194c621872510661af46ce811f00021e0c562800b1366158408f88ff158a1e0c3d88911081e106c48b842f06ea220c634829d0c4221743b488cf10c638f4719835512d601144e08007165a0da41b687130a2e15f42e1865f1651002e29a83db19c2366c140884d109214dc3f8890d05060b44187800b09da05c41cd833d166e2aa404b8a5e801733345dc8bbd125a206c6288da71a62002c50d8a7f129234743b98a870a6a2d3460c8df91a920294552839f1e9e2d247708e5b1442308469e8d8d1aa633542c38a93171237146da8c490b2e23a472981991c850b4629a841b1c7a38cc1b2836906da1bbc28b817115860562140c53513662b143c1842f0ec21da444f8e3d08c21c440b08c0306ca0da41b6828105b22b0c2058517141906660a589d2821f03bc1ba8afe818b26c407780eb1366187c39885b314aa388c2b282dd0b8214d444a84e91f5e05ec20d8387095603143eb40ef8d7e187c398875301d613a435f87310ea615943938195159e2b82075c10f01d603bc018848081d703bc07586bf090103ae4d885af0e62187c07582190e4903ae0cc83dd01de0dbc4d8848104521cc430f847506ea14d428786670ea639bc49d82d105b60c6c5ce80eb0bb210b4336899c88eb1a543338480833303bc1b789b10d36132c0cc83750c3e1cc43a98551085a263a1eec36f11de03ba1b7c36f01de1afc1038da486df187c778435d85ba016c15a42258d7e0f72077c9b31362245c0778efd13d903be30f89b313622f341ba8dcd1ab633346d587311a3a089469883db19c20d746218db30e4a295460c82070d7e1a6c29a8df91772111c05e8b4d177a2a4462889491b4e1dcc5438d9b106632cc5498b891b8a36d46248cc91aa634f476f8b4319ee33e46ac8cd50ffe0dbc07784a9085a36346108e5b1dc23cbc23a435d936626c4653817b023e040c6f84225922e12b2087c61f0c660d7443486270c5e043c4f382251b511a3672d8a6a8cef0b745678a550d7a08a453146698d7a3e8a319c6bb0d423bc2312cb0f1446219a30fc0710c2e1afc1038da48c2f01c430f815f05c21c5c35e86bb0b66185c4d8461f936601c438b8faf1361185e18f82df0305056619e8ed302b21dec0f045a98e62245c29b87f10fe61f1c3e487c1130e236456985d91c1115763cf8de68aa724bc1a545499a02277a296c9870a42351a289c86d0f4e1b5a1bfc7a706fd12fe19b897c86670ccc56043b1861e0fa41d844ad992a1b7c40e8efa8877028456d43bb92ae34a21c7c52d08763cc2117ccd5045d0d2640e8440865f396c34642f79cb63ad217ac18102f61c82177ca19053f010470e4263830205fc7824249902a2dca117c953168508ae621866881bb01b406e421f83ca0bda0edc73b087221420d6cc690359074e48b8c8680e301c443486250c6618b44f084bf03a61ec44d841d390d2215442e81f510262802038c07106e903be3ea87db10a901c64d88071085a106c3d8868881d7154407587df16f903ae42a88530fc62df206bc53108a2144a062c5350ac22f840098b791ac902be0c080ea80e3147c03880af061e07a40f28846815f01c455689e280e301c41158045044a0b842d980d701de1e5430f89b31a36031405785530b520bbc2ae818709a62862077cbf701d705ec61b40d782fe132c038804501ae1aa450c40d781ae30dc4e18ae881af0b842d9817f0f2a26cc5048161099601c40228225004e035c3548a1881af132c0bf89570e6233043338343027a174450285431432388c33b81d280e301c428f81da80e3147c17085b3049206040f081610c3e346c3ca89b301d61a6c10f873101ae01c42d982e10f2a26cc07784d3030e26c2077c2630c4600fc50c407187620c4418780ef011626cc3988391128201c42f8822f15a614d41c788b681df0bd426989d90692261c197808b000601a456980ef053d0cbe4e8834685eb098c566834681af16cc1708249030203ac11480d703c1098e17085b313a1092607582e10b6630dc0bd81e102c2187c7588d1b0e6223cc66086b119a639ac2e886250be103ae075851f03b508b60638b6883b72ab439883ad05f2022c31285f081d7212c131873102fe132c2d982e11362282428f821f045a0ec4187831103b6187c26a84db1a361e5417a86a70e92092429a803101d62282124c4cb02fe0b8429a80eb0a1e22b41248e710d5617a2131c51f109605fc17085b30c3e135426d83a9075a058c1ec84cb0a921b32075c08b1366058455a826303160e3407588c70e22185c1978b0c845b0e74398817f099616cc170822d0c3e0eec256846113a2188a1ddc39d07761b82425cc370ac6212a372c5e91efd1b760c087948c43201422088f9113e3052240c2051b4908b6436808b0c4a188210fc5b3090208a438d821f0d3606043988eb90a3e28745528be701ae053e124824d1905035e17081811d72147c50e8aa50f2a26cc30f8d1b0d36035c4fc822d06f6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23e426f832f18da077417082eb154a0b540948d64816b13641514079936229042d88ce11b3626cc4d58035199a16cc1788d310a620dd41ed824f09a6069c0ba89ab136626c43d8811509a60dd429880410856004c55f86371002050405a830d02b20b8403c8f870506288c553407986ea14c44d5804108560a0416a8f671602169c2038079001e057456b417582ea11440bf88ed0cb23bbc7cd41759b9a05d435f86e682eb34744d58175166a241c4d987b1022a111c4968bcd17721c645a68e5b1372310c62889490ee62a1c6ad8cb302be36b40e58d5b188626cc0af89ab0f6204541698447166a2f345dc8719169a396c483892d008236b468e89250df61d246c9871f099a0b541648f810e6a17a46fc850b03d61c042508517191a324c5618168839705c41178d3d1aa6332462481cb1b5a26cc16f8f811bf2095477985748397060c0e581811561072e0c187d7156207a47c087010395093e4d98375136216cc3d889ab09be057c0c182e105021f5c556851f05f1072e6fc857482d313740c141598a623cdc0ac40b59356364c26980410e921acc16a81c106ea03a42f4862305f226cc29889b10f6210ac1b480b51a3613744ff8d6502d20ad205ac749136614c4284800913561acc16a8d9311fa0dd41f787b103961c7c266824f0d42239433387bd129625a44e282fb07a20c746b280b5031e345a15ac1291549072e4d989ab1bd60ad407a81ca85e326cc4d887b10b620bc40af82ff00ee2f1c539881d1df636742208ab1065d0bc64d887b1148216c44d989ab0b6614cc0af81a709be060c170828114aa1f5c3508c6910a20df4151891111f2246c17886e680ef00d43d885b3022a0bfc4d58a41034e057c29984d305a623f447f80410b620df41f7830306fa057c26989ab008210ac22b845900262c1c55f8801028216d419e8311059e0dec03b843d154a1aec17a8be6860714247778515103e252c55785170d0a0f44190881f06fa0fbc4a5897100820b8456782f106050c8619781831d26137426b81811aad0c0e140873485ff136408382a31609045608a8df685e30df41f782e105020bac02086bf12962b3c55789670e662aec4e083d11aca2d6422c8b0706b10a8e228836e85070df45838eee822b347c2de8106806b045401a89b31c7626c2077c0ef184104564d58035136604544d8879d0a6a0dd428785b11482069c24086bf10ee224c5578fa110c225120d3c047154104e60508796822b26c41be8035136604e425588430b5e14d408a8b1c827300d44d989b11356385c0c085b306da240420f837d0b5e1f5c29a81e909c6045422d845d0c49045636085090b9a0a0a06dcd9d08820d0c5588932806b00d406d87a7120214cc47a89b11f021b8a06dc4510dc102c67c08f9a806b057c05889ab1362036c228845708b22c1c77f832f05c216c401a86a10ab900d64d889ab14621afc2ae868b0069036e4d8879f0a660df41f7815f12023bbc284876509be16bc2d880db034e19cc1f18283022a33fa06dc34317b61a2c671848b11c61daa01ac7c308820dec58b82d5006902c629883870a1e0a8c48089ab14621afc058876f102a21f417887ad1d8637cc45f8325027228c4058876f10fa1afc29883870a1e1eb445f89011be62054151897301b614c42b740db9bce23e411480db1d321e9209cc1f5022a379c47c822906420cb406d853f15aa1e944c48b3f19ce15ac557875b10e216bc1818836822b057c151890109be16cc22889b102fe12242d787d703d213ca06dc32105fe1f943ad855f09c22482058ca310546240426f83870a6226ac2d9841f016228c4151890109be1afc29883870b66147c28a883f1bce0f8c0c08b870e9208a41518f5713562c1c20f83870cce0b5406d808b087e110456c87e5136102c60af813902be0a8c48084df070e14c42d9883f02fe045428d85170fae12440f58aad05d62b444b78433062e02c41e541399bce06040c18b870fae0bac0f489b11c7604e40f4838709ea35945af843300f22b8a09cc941154a04e447b436f82fe19f21b6c341157d0da64d580410e921acc58384591b260b542d58358806b0cf401a85d686b33a9c553432f8b66346c0c142e78c3e16c4173431b9d963caa173c6330832305a16dcc691929094670185f283df07bc16d8375000e14c430f8251040e1afc777850b1dca146c28b847908f616cc14081830dea045417581eb12dd0a8e3cf89b084a31cc430f87251de2065400385b31362094456785cb054509463d8861f1de208a439887250c66001c2d9895117e2199c30d813d02be002c5678d1f14822594488864b04a10b46333885283df187c16d8375000e14c439885b302be002c17386bf1f0e0b44772846708f2146c28b8281170e060c3eb82eb03d207bc67e83cf1ae205b41fa42e78e62187c0058633000e16cc7788725159e08a40ca85cb04aa26c43338bc685b70b6c1be80070a660b9c35f86e685cf0df430f873100161c9416e800702be14cc30f85b30c663bc41148195030631a42e58ee506b23a8c28a42db86ea0894003815f0c3e1cc42d9800b0c6619dc7728182800f26c416d80070d7a16c44d98d9d0f061aec3cd8a4110da16a216dc2e705b6187c2b087310e4a2b3c10c84e903110b9e00389b110da37c216dc007136238ec4d942d180161dd214ec82f1a49) (ReplayFast.packedGroup 6 0x2cc68d8e81017e00740118317061e0a4c3d883530e7635ca05fc041154a2862059c41b06e226cc0ef8055155a2a9418b830f145e139424d876f13c5014e012837113661994029809707b2101c5034053935626c4332802512ae26cc03886bf00a6134c26784d101661ec426f40b3817e060420d89b302be24645838041136614f40af848b18da187455282e105b20bac3eb82d519060404178814d068e0984459804300ae1cec227849280db125421b896e80a719944d580410302009420d89b30d7e014c740806d06e20c5c1ea814107fe27aa036c9ab030201045528a1880a7106c1b889b30a7a057c0298aad154a0c5c187848513d60ffc1af405383be1cd40f84025936614f40af89b10d7e3e747c08df1178e35ac3d888891f3620a441580b30aba24c416f891b09a6060c02989b302be1afc7cd818312ae0de4142853d14b230dc0578863171a1c2c556802505fa3b2c283402586f226cc29e815f0c3a122c051820b1d96237c6f48025052220d2029c9ab05f6010430a810b00520b14390806d01b20384029804f0032015402b82d302f204cc62a42fd955a2a9418789e285f726ac0208a251eea16d451785ab09062a941e681de85a726cc29e815f05be0b4c6368ed309750bc66148aa51d9222ca169c0010cae2dfa164c09f0a7a2b6c18c870882b726ac020842b13662c043dd89cd06a60b7c0ad8484858b3e0438f42b59bea38d20ceccd719d62f6206acc490892165a04aca71137501ee1b88439012901c615a89b101aa1afc0388b470e621c940ca85b31482011c32986bf01aa01c47378b470e621c940ca85b3000e057c2488a57131a1e540ce83710cfe2a9403d8d71063211bc575420b8b4a35c418c820a856b0354009819d8d7e01c45a38f811361035606a869b191e26ac16286bf0e5e1dc44d58089141503564d582cb01aa06744d887b11e0906764d882c50302067401a80d506e226ac27881eb09a6047a0f5c0411f2506764d886a10d46035416280350a96155c4d583870a6a20640c08041084616bc71d819d002607040f589ab05922c047b3809707be100c1e5419d922e256c35f84d3085e2e6c3b68f59063d035606a869b056903564d585b30d7e0354512852509a601040de89b1033a346c766419d9366057c35f8f9b033904a64d58423061a169a06ac0d5058a26cc0ae40d58d461a8435f89b3006a0b144d588190a060bc44d8812905f6110418f8ad50fca29bc06a4129858a00d44d984ff0302255c29889ab0b660b4c1bd8e6d02510b4e0c086a105a6110217dcce70c5a0b52178c0350d461a8427f881912ae06044d9853113563a6422082cb05a71d9c020859913620b4c2f484d31eb50b4e2d7831f09e6121c56a42c5858a0b4c7d589b0850b1afc14242d39f0226c2162c6bf13660b14414882b08822ac40af832f1d9a26c2162cbc713610ad64818524850711246c1427b82f606042bb421b985e09ec61641b5804600846c741b3836606d45b3420f841e086c5b3424f8032006c6c741a78d7e2c2c19b8311034d078e76f8a71045d077610883810fd1073e68e83db1b9500d61028034839721ac3d141a782fe01044d8891700f223c44758a251b3222b206dcf9d0b5e245c3d8842f158a38ec77d80db1c65059e6de8dbf11ba2e4c46f865082b307a43ca41299356273455f8bc9067904563ea87dd11e500d601a85af1361041e0bf84cb008220542158f031e360d5418881cd020d036e188804112c6205c4f385cf0c5a2b4c16a859881ab02d44d189ab0b66004c55f815f070e108c3d88531008204a40c08441058a00043b380f90fca23e4269814102b20b8456782d515fa03a47b38411080e39cc1ab4077900a1e1201ac9b100ee3e743d889ab006a10ac4b180410026035448b8ca700f103564d585b3157e01041be842b00ee26cc0af80b501aa2d647c383a5025220040c0811481ab2a9c5838a2280ef01dc2d789b081633afc4d84079936210bc131835506ae050418881ca80ef01dc03c89ab006a010421585b306ea14d428789b1122e16c452087b1034e10bc0f18ca7034e245c3d8842f06ea14d42878041085605fc06d817f0a6a10ac35981670e922fc416a850901620e4406a40db849e1afc01381dd1f02203c3908ab101b61cd44e884b3039d093e1ba8afe83c7047c7d78911190e23fc0f186bf1d1e3e043338aaf0026128c42e835506ae200c1828311039a3df42e68ad306961df43cc41e386ea2bfa0e7c1cf0b4a27220eec17f085e0104585833711860c4461881cb839a26f4083c34b07222a9450c40d582fe12dc2558f1b0ba902c656983750082132c60e80e9038217a40a6862303da0be437b8521069622cc45782fd11ce293a03bc079135600d421585b3016214cc06a815f00f202c44d585b3110a08940d3825508e2060c1708a5504521a8463489b1023e1ec403b8bbe81ab0dd41f789b1023e3ebc65387b10302041c0098f8104aa1dd4772846708f2172c37a8e2905d607a45568d6501aa27ac6b883a302da3a92083c4d31362245c020880102820d5c18889bd039a0d2c1c88aa5143102c62d984d908a205fc15183751362041c7c380b10cb101e603c85af136105d60ba86dd11e505d626c817f03c505761be89ab08561dfc044895d13562c3c79c412995620cbc47941159366057c29989ab0b66)) (q (ReplayFast.packedGroup 6 0x3e745e3892d1a3a0de41ed8071122e38ec4798ccd030210bc0708a4b1832206c62889490ee62a1c659811101c2292c4d88071122e1ec421788f303022f1c1bc82e901b20372088cb491dc205c403c8cd51a7a354c6648c49170a328c2248e531c8603d628f809c81c326c403889170f6210bc47981811f3a2f1c1bc89ab0a3e0272038c9b11f3a0f6c68e8bb9177a111c49680bd179a1ec46ad8d9b169a310c0128df91b9a34c44d980e10daa292c666881b18a225243b98a87021601c2070c9b51692310c5dc8bbd1362111c4968b4d179a2cd438c8e5b137231444d58dad1f3a0f6c6f8842d178e0de468e80bd1ab6366c0128ce11bf2373469880f50ef201e43b98d3d150e354c659807101c23324666819d189236d454c8b891b8a36f46df8b4f11c219544bd8c190a3e0d8c6c98100821705c41028ee1162a2d22080c34f013903d65dc8bcd0e32111c5a68c4302e207ec3598d9305963ae44e5812b099a075c36c86db060103866988d5b1f3a123a059c53505d21c2405982c881bf1aec3508c3681bb2b3473840d9813e14d41ea8b71000e014a066ca4b0e621ec46428817102611047118a5517da0b841a885c50679030e39887b111120b9c6428817102611047118bed0e52180c21840bf8a3e07aa04dc0cd013502ce026847e815b26ac0bd87b1122e10bc21583751f3a263a04ec2cb03d501ee025879480f333844d88edd03c501c66598ce11b4e34746d689b11a62078c66a8d3d19d6354c7cb8cc9089231246808db500db093c0d98a990e023d8a012c9b1004a1b3c35f8079015e26c43d889b1004a14d40368079122e01c4782842f1f0202741ba826500f626c448b842f03d200fc50c407b815a0e7c0f2807b0fce22244d840ad8c46014c04b8217068d02767378d6911fe245c217891112ae1cc435f82490bba1eb43e58b910bf20bbc762887303da24ac39c80a116c21d1410c87590e0e09aa03dc7310efa1e0c45d8ec50ba20bba029c053136101b64d887b11362009448b80710a6a0dd403d8071004a01e403689b1013a26c444986bf12ae0dd46b480410a6a134c7688917190e3c1439887ad103228644b281f517222ab455787250e16253c44080a1071a1f9a04ecd690082134c20f8217154a286203cc9b1004a01e40c08faa80f326c43d8802506ea14d44d8891700e201ec4d5806d004a26c471d8d6900e201e203dc09707b2014a03cc6bf12ae14d41ba89b1122e10bc215804103ea01ec0a981e513a61cd407f8145159e1fb4009826d00f23154400850316820c34793407b885e10ac020807b03d22a94187835306ca04ec04e860e80f710bc0208a1880db26c40128f811e09014e1c68f4680a3183c2dc873b1d15013e4d5841f037202b42d340259362268c4d9853d02be26c435f8025018600941b889b300da013c04b83d9080e281a027c053004a26cc29e89b100e2013c0f481e5154a01ec059404f8d7e014c3988acf030226cc0af89b103be013c26987b109bd013e05f806d03021afc0298731159e26cc3ca8029021614f40af80d9007e013c02880df015600a40858a6501b903660c08a188187030c06c873114b20fdc56782c6818726cc29e80710d7e030c07081e903ca2a9403d80b281c31afc061873105ea0fdc4d98b8d1a363a4a06cc41b13560104512808501ea03c47428ab100e5030e4d9853d135628940618a03154a0c3c2ae893109a6056a061c9ab144a010420d815f01b2031c0618ab101c205e40948ba501c9036606c893081cb200449840e18382077c68d891e81b326ac02085ab0836134c0e0817d02f204a45d28800816714f400e8023062e0f540a8809d8e760a4a036c6bf00a61cc4567802506e226cc29e815f00e201b400c801f012e0f6403d8a070e760364465406d8d7e014c3988acf030200944d989b1013a134c26784d100da1ec426f409d80a6060435186a1004a1afc4ab80b3013a2a9418781770cfd0276070803f0072014c4d986bf00e226c401286a10d4606044ab80b31a361cc456783710a7a057c3ca809d007200fc4d984d70d7e014c3988acf004a039401f862307ae0f4c01c86bf00a61cc456786a30d4200941b889b30a7a057c4d8830d068a0e7408083b9156a227413883b7067a03fc4d08a6481cb04cc1dc8623136614f4088850701c904461dc83b506e226cc29e815f06662d5455a811104e104ce01f862307ae0f4c01c89b309ae1afc0298731159e1a8c350802506e214f40af89b1002622d4080409d82661cec21c8151068e10e41b889b3013a0c6422b833282ef206428e409d8e7626cc29e815f13622ad404e80f907821f9c0e189990f5e179a04ecab5136614f40af85bb07921d2404e8de51b9e07520a8c9570e62106c1b886bf000a0c5c7bc85bb01421d343268641117619d417985471d7104ce4f58a0706320c5c2378469013a0d1c19e814502a2097c0bb41019abe1ec4444866719721c4c55a8a6504fa09b2070c9b30d7e01c4012818100a6255c0598e811a36106c07081e903ca2a944e48317061e1eec14983530e76249c3f540e183022862059c731159e0dc44d9853d02be18740ef80b3154a00e47bc809d154d03663278a4700e501b64d9853d02be077c02a894303ce2a9418b84e500da0a4a05fc0410d7e014c3988acf0302009420d89b30a7a057c4d8807112ae) (ReplayFast.packedGroup 6 0x2a140958c6d13662954170874902aa3d7c1038f6b010a01cc61b80f08257221435088f10d4631a442841118a5a22ca05ec0bd004a26c43d88bbf035631a205ec6bb004a26c40bf80bd0d4212c41b08ab10b6624ca05ec025136202f41b0410b936223bc478810a821b012c0f0410b8fce1e0422041098e962232046c08d0dad041e299815f156a3c4c09f8155154e01945794101843a3b2c1c540f588363ed2046c7b70119036e4e380df0b5903664d88a610fde03e448e405188a63eb2023cb6f008d00960128051136222240238d5c804b01440128562818701340c5409d85d6156a028c0d9004a081404e80510d7e05fc0af853d09b2114415180db18da26c41628f9b02a9027606c85bd01ea030c04e80d9004a014408389b1111210ac0808041099608140bf815f09b21afc7c087b1058a2894558860f0b4a17a446b8fad06ca0d4a061c0d901ea1afc557810712ae01440e589b1020222247d0879d01861efc307410781b200940184101804a05fc02880d9006a39bc06a40f586e200940288a808187230445c8e190cf5014606c85bd00a1025e003803480a3041c4d88101111203d406c86bf1366030c1ba8535013a10ac0208025099605fc3d88f81122e0fdc512803503d617a4074860f00a2025c46b8946820f036401280308203027401280f5136603644ab8041066e30c421589b111121ec40d386611dd503d64d889b301b21afc444879d155e03d406c8025006103d607a89b3136222243ce866b03960364449810081eb3e843aa87c5006a183a061c9b101b2255c4d980f5013a010401284cb102a222401880c31e0610ac48b835714da041c33087b10c1d03d607a80d8820303644ab809d004a00c4061865b0c1e1fd43f987f70d0e184412288d10e720a2c1f040ff885a107c7d040f59c7226c206ec8dd16d613ac0b340db89b20a8c5ef40d9804a120206ac5b30cb103363fd87f9132213ca061c1ef006902fe359874905a902f60f7803481670ba4507409d935602cc04e80251366136435f8c3708a20dbc7c089b081671204012405180a2014c1cb839b12be188a04ec09d194e26c204ec9ab016602f435f8e6f186e009401881ef004e1afc29a8375099605fc4d8809d122e110475780a100a60f5406e40bd89020092059ca65135502763db87b9013902b619e8867028a050a04ec8f11b3a30da038cd3107b62a1a036cb3d13bd013e0bc821e804b00944d189b0804b01c4036804f136202b4003802513620dd40bd891704320b7429a82950f623a4c444842f0e361f9c57a809d07190096012804f0a6a3a6a056c37502f6245c4d581f505823e743d8842f017d027655685e90dca320c31180ff04e101c601289b1009e01b404e837502be05ec48b82dd0f623a4c444871b00e216cc0f7898d0b9605d423f84910ab235c44f583fb154a11ac6b2816d021101c657a8070813b26c402789ab03ea02b4036c9b1134626c4027806d0aca26cc7ce8df1085a2f1c1bc87b1054a057c16e809d012e06dc75c8103068e137c02a409d9362013c036856513662f1c1bc807182be086416e853504e23de4420823d076501b602780ab1ab9013e02789a31361013e6cd8bb9177a2d3462189b11a6201c4027806d1c76333404e8d1d07b6030c5e68447017a2a4462889490ee62a1c0598071070e26c4036809d122e1ec42178e93030203d2059cb330e3205c466a80791a7a354c2c38bcd174230644d88e3b199a20cc48b8025070e366c5a6853519c237e46e68d310f62222406a89b1122e3a4c0c0888916662f3460c83db1a3a38ec6668d9b169a009429a8ce11bf23734698815f01662d24721897b1ca611242cb8c49170a163c51a8a2d040a2b943c48d8f08e2033206acdab000e2a4c3f38b891dda37147218db51ca60352066ce2902ad030e525804e813b26c403681bf009d01b606183db1a3a36b44d9804f00e2366c5dc8bbd169a310c67080251bf237346988a4b17422f3422380bd18322a4404e80d918a22d243bc80790ee634f45438d530b0e01b40278a4b00e2030c08080da80db2ccc721897b00da067466684490b2e312456f83991b6a2e4c6d1406d9b360f6c6988d1d00f234f46a985871b5a01b466a80cc8203106c1c3838912ba0d8c28f8ed30201036e0098041083626cc0af8025070e14d4102842107120b2c4ae899715ca1b9c28f80891da62c042ab8c41099e102a066cd9b19c226c46988dd11ca630b46178e3108921c3c2cb8d2b0219030e061804f0bba26cc0af87310a6a26c452580df182e205c77e8419044e0d445818a5505c23cdc4d28aa70716195c06640c3809e26c40388a4b1366057c29a809d018503665a68bb90215027670182c8809f036c4d880d9004a01c407089ab0082108c1c38535040a147c5768217059625743c4809d12822a9402781c681c326ac0208423122e06040be817911e624c44be87af0f6a20046ce8a250251036e4d580d900e2258c4d88e3b0082108c48b87b1002622247498efd095e047c562842f1002367422083570622036c2e789bd039a3b5430740d980e200944d989ab18d62bb41c48aa680db366c6988d1d00f234f46a985871b5a33840ce84491a4a165c69c8c4901b236d40368a2c81b301e469e841480e3366c5dc8bbd169a310c67089b1004a37e46e68d311ab61ec45e680bd088e))) (q (q (ReplayFast.packedGroup 6 0x1a920f5c9031e91079e24280f480f707a403d40a9815203f203dc2e300f5075e76e816c83731a7c4984035806a1ec44d84035806a26bc0eb856503720fb444489b083af00d44d782c10bc106e60dc87b1136106e60eb80350372079c0f689af06ea0b040bd856309e207ac2698d69136107b601a89af058217820f3c1e7006a26bc0dc837502f6075c16081ed0ac613b40f584d3030e26c20f6c035135e0b042f041e7806a26bc0f38a170a6a1e220f3c0351dce26ba0ebc1d70f6226c20f0c40b1881075e01a81b9135e075c0bd82c11366078422c845710f20ae4276854d0ab20dd40f584cf0816022462041e1806a26bc0eb89b30a620dd40dc82c102f610ac0fb81e709e207ac4a084d303c2137c14b815f0c39079e01a89af03ae285c4d985310f11075e4d98035135e05ec0eb81e70a0e116422b899483cf26cc1918035041a26ba0f0c375135e05ec16081eb099e010410082b9091a0b94347840b06220be471a41d7806a26bc4d985311d3507564448e12839b37646e2893f151232946598d9f026a36c43a041b9837200d44d7821913de1b3c4d841c38ea2222c4bf41b993621ec44448035038626bc16e81b912062dec5ab856507d9072e6498d8f04fe1ada0dcc035037226cc4d887b1120626bc5bd845908ae21e416e86348373072c1ba81cd011206e20e6c9b303860c8a0e5c1c3156626ca0e1c035041a26ba0e0cdcd127d06fe3d88f04837313c42b941a79b362d2a0c5c8dd16d603744e087470f2d05de2048d8e82eb246c4c0416f8d3e3d7209fcd1b027d059e4d9815f0a6626a46368de280db25840b3806c82db3bdc5b28167936e32c20aec7e71afa231a0adcb4d0d5d0546081844c819b2d3406641479b8a113449f81028257367c095414599c226c45418a711291050e6a7858e827728ec6e141358b262a52099c5931b6d04c66248a94825731246db411d9a7a2a2a088c9251435042e6fc8a9a820f37e453441039bf2299a080c08b0e4503fe481810281f724a408840f7801a3a9a05bc01702dd02466558091016d027629d809c81e31ae41dd40e58aae0e3a06fc0df135d038624f89ae81ab080c0fc40bf96c226ba046c211028d0216264831480e71ed42cd4035810a02344d88e3b0082245c05f8731004a01cc1b087b1095e00d430b842f03a631a42b2840f0e4a30ac3b48d9c819b0ff45f440bf817e1ec44d840bf811a0214012889100e6107c04c81f5136206ac71d89170f0e3d1447c8c03085e010401a88ff01c2074c36b8c69081e0c74615835706221da4546875f1b3a2aba04cc8fd121e23e2046c02500e607d404c80db011902664d887b100e6009404289b30efe004c04689b1101a271c22088f3084602645838b0f017e247204cc025040a02344d8880d138e01cc0fa8099088226cc0af85331e7208fc13682e114a902fe08e80e480c30184009835681330094042880d138e110403986b31d0a28944d1893109a601040de824d16a5025e3b98a88811b0214012807303ea025c06f8a4b1366057c29989b11106026410380d5160e115c22c80131cfa02fc0508f1308da2a9c1a88abf019a023206ac0990d7e01cc63589b2819b182408940bf8f62009444180cd0b62185c05f808c819b081c31d87290e2e180c3048f990dad02fe304863e813326c4012807303ea025c06f837d083e30dc7d186a3087a0c441b1409780e605744d940939aca1432042c0730ac201cc01280b51366025c1b089b080ff0d844d8403583de00d2039c02500fe3c8c410881d13621e740398901088223d2039c07f004a024c4d88f23103a208472680251362318c4d98451150a01cc170812b14a901ce4d984510a6613640af817f1c4a03fc382888501aa19647af8579010a01cc05f802901ed024e03f802501320094049807f088a26c43ce8a731c99026641c86a10d461262049c17f05d201fc0e580251366057c4f884d91716337c4d881ed0b66220c6a6879d14e6042c648853308a234240f98c6d1ebe036407c88510722024c30580cd0cf60de433a891b0c221a4c04c86ed14a9026604c8267023a3db42908cfe817f1e7444189b309b2057c0bf89d50f520de4216853308a234240838f5f023a02146a883ae817b057c2e3407f80fe1a8c01286a118d22f1c4d840ad93b6078468d8b2480ff01fc3d889b080ff02f447980fb017a23cc056802502be14cc03f87310f52388c30986090c1a0a7c07880250f5210b40af8d1b05d20cbc23989b11f3202fc06f82da81e322143948617065e0b742bf407f817a02b401280f1015a009405e853302be23cc68d82e9030611cc02689b114e604040af84730a66346c03f8aa7168a0cf2078c8850f520dd41f6842d01e226c207dc9b3122e26c2078c04111e6346c48b80bf11e614cc0af8a5505c20cbc10286630112147c63987290262038a05fc53302be05ec16e8219027e05540338a2e815b02b43d889b0815b02b435080250d4631a44428850815b02fc35980ad0e923bc2056c0ad1f3a26c205fc0bd13663ebc4d840ad815a01043598025136a029c442871f017e15e402d82011eea16cc01a80fb0ab20a6c09a8795154a35941f4837505f102b60bd86b30e3d0266174853302be05fc26c8adb156a024c04c831b015a306a05ec025136202f44d984510f6205fc3d4842d160a010426c815f0a66) (ReplayFast.packedGroup 6 0x244c1aa83071d7a054c0d2846901cd026e02680310a0626cc5b882f9108226cc0af82e90135059e28084f10d96094410f89f881371ec4464810d17ee23ca049ce0301360cf203dc51f0a1501361ba89b3009a147c102850a809b26c40b3856500f6158c3d8804d142e024c36f8c95103a1a7c7ae4093936626b40128267019e024a056cd311a3a36b44d9807919aa0c0c6758cc91bb22a5c085844d020624fc6e28dc71b7a36fc5a78db1093a0f94138407b80f626c2049c939054d01ee4d6816700f608d42b28883192a05ec17187b106ea26cc16187a913fe06b40f2883d015901ee4d6816702f60b8c4d9807b0aca1ec41ba8559142e024c0db89ac81270b0c4d689ff0a6229d43b18623086a1864619846f012602b2161c9ad136601ec171817b128629d442a83ed035b26cc4d6807b0a3e311a0d4c561134626ba0b3c9b1009a26bc4d6802502ce1a8435186b502ce0b0c02689ad1c06106c2b089af0d4626cc0af82e90a6626ac1ba8025081e38040d681a91d96028c27789f9156906a64d786a30d4226b40128c6913561ec444189b3017a380c553841b17ee057c17485330e623d7c68d804f0e4a187c0e887e7088203e45028ac10875013e3d889ad004a220c05e8e03154e057c17482071b3a00043c081d111f239f405685b309a62ecc02781a91391059e4d989ad0586057c1748533017a01344d780251356059c4d682c3009a26cc05e89ab135e1cc42b08e03154e0c720b3cc9506121ec406f8c69040e0b7c1a88ba91d96060c553804b02cd0c764d9815f05d214cc3d88e9305be388c4648ba91d96059a161c9ad009a26ac4d780250d660b0c184c9af0dbe32541a48c36858726b41a789b2848b21b4184421195023d72026c9b1048a0c744d983750dbe325440e804d063a09144d582110f620dd44d6851f13660d642b184a7097a0b0c20e8acd188e1ea21acc31d048a325440e87b10dbe08441ba89ad0a3e26cc1a9807b0f520d8434f8f5c809b26b43bf851f017a081479f8a8108ae2a9c769804d0e06346c77d835886c326b40db8c4686a726ac64a881d0dbe0d4a1afcb39028d09164d689b3069d040635186a102020d0c21e800106220912080c37b0bd62084364833d020227e21a9c9af0882223c3a485ed1cf215fc0cd85b10cde17fc322431d863a26cc4d6834f06a50c764d989ad069e356c3bf835f146613f422b83591366366c6e68d1d135a2d345998907180a110c5e6815b165630344d883db06ea14c45b88d31044e147c4d18bb90e3209242c681450ee62a1c6598361063a310a1b0cd1d135a2d346d689b30ad201e41818cc91bb22a5c0a38dbd1b7e118c22f8465093a18644238aad12090d7e1ba851f1e290d664d78cb504cd0c7603d831c86a726ac43489b10f621a221a7ce03069e13f404d8aa6869f2acc125c0b71cc1091e125824719050a1e01289ac84a320544aa8c34847726bc01289ac846b1594108412584f226cc0af8e0308421dfc1288aa7067a2e941438841154a00fc02588c9046a155c05d8069024a1c4c26b8904846b08142998515047608d40de81c70302247a086c10d13590d162c283db02850cce10b88468407020410182c885fb223c14541b9980a26b45998907179a056c606821b05f906c648181b8835f27443ca81b1035d033606689ac8187033c061432d85c209ea14ac90105290c967ca89010f4e21b417386a105a10c867c08321026e24c20a4c17b076607a40a48e5d067a012407b4321992e37c41bc8c470a3d08264d782bb02f60b8c70189f308362b2c10441d7936233840eb431d836e211a18dc2e100150c5e340898311b2245c5b142fb935a2f3417d431581be144a182c22f060734c41ed8b3a86032ccc4d58b491742242217fcbcd056626b217ecb4d0ad10bee5a68a7a839f34c40e742d39d520b6a0a9c15305a50be604f853d0be90a260da828883e307c44d542f585ba37820f8c5d903e10bce2e48024839b349416c8cc91a620f6c0e641ad81be06b203dc17b00f50bc669883db07e50bbe3cf8a1284ab2a9c12a41478216366c6ec814685cf1a8c3d588f485b728dc75642d987b634fa16ac3db15110b4e0a5883a8593095c1d68f1707510b1e3a48f511af238ba0ccc2bb02f60662162c9b3122e290a160c9b311b2316215cc2911a190ade44285e48043006401042978ce20a5a032c25700ca2c22010c02115ca27f471642518efe0942159c21b098d027626d809c85470adc4d7429f935e32d41564289849e0a2464942978d2e18f214ac59f0f3e0f8c282429184c20b842f1428b8c923a32142c7490bc504360f4810c85070b74485427f82be0b742998eca84ef1d242a7426784ce26ba0ffc53d03fe0b740af82770d6d09f64d78a51153a1b2c3a48aab190509c6680828283f322145e94177945a05dc0fc426b8e6e1a6c4fb4249980a0922133c2bb0565098670d89ae84bf0dd442342499d6a082a0e6cd39039909163c8833c835f06bc4e44227888604420e2c2cf0e6e071210fc5eb020108761068a3083f32ccc4d58b4903f1086e5998643135508464058c94841f33844d88c511b4e078c10d8d8c84171f345ff41f9974215b2099cda1026507de38e8a2c836706746808dd10366083c37e409599c226c404a856c83e704c454b88331b5907c63238a3e83df207c64a41ed952e)) (q (ReplayFast.packedGroup 6 0x10a416681fc82b7241c0ad89ac82df371c0e041079b8a041a0b6cdc50381059e6d08db082cb367c51e414999ae254a0a3cdcd1ca9042e6e6810a828b37344ac411d8ee6047209fcef7150d04964c58a86821b262c544410985c21f4a07bc917027d036e06d89ae81d7033407540e7972a0a82072c25b050d02de15989ac810711447ae400f801e03da038c011016d013626e80e4801326b44d8804d001201c408489ab0b9225e435c8275104a0ef2038c9ab001226b402689b100e2295c64b893510520dd43758d6b14ba06c403dc17b0a3e3ae450e8a9d036e211c55283b3007e0ad4126808280e300244d689ab14ba159401289b3041a0c8c22b845919860aec1574009809a26b44d88009021226ac0f780010d961d2413d8a9d01561594106835c801330140268b33120e00045a489ab174203344968bcd124623344dc89ad1b9a33844d88dad00e2002462281b918a201ec76e81d701ce00244d7820d00e226b44d9832308ae116466182bb055d039e6ad87551ad6295c44487b1199a0a2c64b8d1d17620dd466a88290a3e3ae467581b1143a366c0b28bb90d8a0a440d98b9301cd04260f789af041a15944d9832308ae116466182bb055d02ae7c685b102121d2436585ed111e09dc3f686a10bf60b1c413831f1221002602689ad13621b2c3a4827b021a26cc4d6804d1362268c365874904f60dd403884210a3e0994004820d036e0c8c22b80ab15c20b5c172812514ae26aa092c217108e2b340a484cf01020782004c9ab009a26c43a486cb04ee1fb405f86a10d461cf444487b10cce2174004891110c6270434e847c821b3e047ce8df10e3e03fc49840719a6230140268b33120e00045a489ab174203344968bcd124623344dc89ad1b9a33844d88dad09e21404038804d0a0613c44d689b10d96268c3a4827b153a37f408689b1009a26cc4d689a30a061b2c3a4827b09e22a746fe877f0aca2e043f686a30d4200044d582650a0613fc28084f11366295c44487b1081e104c333833310ba2f245b48f290d5904367ce832080e326bc62285650372314403d8d5b0eaa35ac0eb8a5711121ec46668c971a3a3ae450e8bb100e23354117882902ca06c46758303177206dc6648e891d3e363c6cd85a1036628b46ec8d7f039e07b2082ca5d0aca083451840d18b1a051203dcc5101a20512026c04d041a0dd44d9807b009a26c408282350aca37c44d6817b0a3e26c413283750f6226cc75c8a1d01fe2a9426f8328820b041402689b10f6222244d985310dc602b6599890700022d244d58ba1019a24b45e68923119a26e408889ad004a3114628858d028a366c1ed8d311b9a33844d8856500da09945e98d5b1a3a33343b98a87196602b41ba8bcd135a26ac0008ba1169226cc5998eb903fe05940fd8bb9154a240c26f8328820b26cc28f8105000226ac4d888890f62013407885ed02ea2ccc4838b49174203344968bcd124623344dc89ad1b9a33840888cb90aca08d41ba868917a629cc40e8d5b08aa34744318ccd169a062c53f8249028a1dcc086804d135a05ec4d883750a3e1ec42208f5d126204dc1b0410d988a06e403c816f135600045d081b919aa33ac16a851f075626b45a68d1d180a2f345a48dad16662ee40db8e891326363c0d98865145a366c16c82db1966332409a8146820b0dd428540f18a3e2ccc4838001169226ac5d080cd125a2f3449188cd1372373467089b1022226cc698853106ea0f6c44a86e31b36356c036826517a6347475c8a1d199a059453f8249028a1dcc5438cb3015a06e42ed8df7188901b62b283ec809b26cc1ba851f020a3384599890700022d244d58ba1019a24b45e68923119a26e46218c5114ba06e476e89b1135e09ac5dc8c05135a2d344c9819d00da012c68e8d2505b204442c6814502da0b5428f826513661dfc444828b050a2e4c1ba87b11b9a04347c680a706a616cc2d88413009a2fdc078410d9b5a0bc41af41058a160812078c0f7020101364d789f70e3e181436386d6809726bc3a48889182e205c40984411cf227dc0cd85b107e219ba000c001136602cc4d6400180960134078804b1366000411d810d1359012e00089b3135a043402689ad13621ec44d989ab135e25443658c8b009607bc40f809b0212220c05a885d12221552025c04d135610745dc8b33179a1c644838c050886111c5958c0d135a2d3475a820b188603442b4877903ae338476e89af0d96147c4d88375000226cc5b881051cb204942288507064a0eac6668aa519aa33ac025814b04f9012e4d98b71154a11446e68d9b1a3a01340008375020a356c28f8dad1b1e211c680804b01ce36f422f846513b60cb40c1412580021b82086c20d0646115c22c8b18820b1dfc701810508ae141c04941058a62147c1258514813725344b3894a800326c44d689ab000226cc0268503013607bc2b289af05e6057c17484f9035204144ab8565135e1afc61a88250882377a082c0bd1d962ea413981248137026c00040e780da073204dc04d135a00944d9850309f226b44d782e30efe099c65a831906e604144c64001935a26cc0af82e9009a140c27c84ff0a0213c404d81ef0836159419589af10ea1dfc7018ba515d60004186830b1582039c35086a317ee1104345810d02ce2792073c50109fe0c2c2788503006221d4498855d09a6) (ReplayFast.packedGroup 6 0x241c4d5800117422d24066892d0012206c08889ad179a086c075858d00e215941228ccd12922c8468e8d5b0a9a156410c89b302be14cc16e826d00ae30646d68c451362338464a86df103a366c0d88bb9169a09bc4bd807916a20a7404b82d91966332408382db145a02ec67b407180ae26cc299805080cb086403283950726103443f406584320904285403985ba08640af8533046e00e40c882b080af26ac03284ff135a002402b89b114ae00bc01289af0aca37c43d88503136609fc16e815f0a6605ec30e80ff09bd015e032802f1356207c44289b103de1ec4488856510ba26bc437886300ad01964d6802f00ca00944d782dd02f63ada032c81f0002221401789ab001226c43d8891110ba21bc4318065103e22144d887b110ba218c4378911135a26cc10c82dd1e26028403886bf027a073404d86850c960e12038c9ad05ba05ec75b4065935e015e35f81cd017d00be4d5800116662d245d089ad001230645e6821b01de26cc0af8533120e0334496881b0222301410287cd016e2ffc755858d0ef200bc02b8065135e310c6e8814900e234c457289b119c222243d883751ca2147c1ed87891bee049422b8bb91b3602542078413080a035473b8ed316d2194c72b85b302ae1ca457a8293069a03e43154095966600045a489ab174226b40048c19179a086c07780b71d56241c066892d10362ffc6ad86d51f3a32cc6668d1d060a00045a48b33135a2d345e68009183226ac5d0818b016e37446d68d5b0daa3e746648ccd1a3a041c14e82d280e32ccc0008b4913562e844d6800918322f3410d80ef120e0334496881b0f9a2ffc60280b71d5601946218dd1029226bc02b802f022216343bc89b30a66057c5f982051b5a26c46708e011ca2347450f80971b36147c4d18bb9169a21d404a80710a96155c06c8ccd053a0b6451b8587014a363c0788c9280e32ccc0008b4913562e844d6800918322f3410d80ef120e0334496881b17fe02dc7558dd10292287c088858d0ef2025c6ad837f1966333414e82d900e103c624b815281b324040a840a58b0a0d140d34071801230644d5800117422d246d68b331ab60dfc6648ccd05a6041a032c02f040a01940048205136626b40af853305ba09b402b854d17e6156414485651ab600bc5998907135600045d08b49019a24b440d811118322f3410d80ef0f9a2ffc2c68c05016e3aac3bc8dad1642091468e8ccd045e26c46708c950dbe2d445a6881d0362393c04b8d9b17720b64659878f199228b40d64065936222243d880f080af00bc4d98533040a1b8a028c3750dcd00e610285330dce0e0c12a402f801208144d58001136626b40af8533005e014427f84f10a0226c44448a5704ca3ae402b80510a0226ac4d98009135a057c29984ff1362295c1328eb90f62081457282dd050605ec01c8f5e80af1dfc032840f0826101403880d5067a3b4c5b4865300ae0292032c7b1111226bc42a8bc71f0224f447987211f360cbc302872880af16cc0ab4051936600244d6815f040a14cc0178ae51a622ccc48389ab00022e845a480cd125a206c0888c19179a086c07787cd17fe163460280b71d561de46d68051135e310c0b38dd1177205245a689b119c2025452b8d1d07b6078c08e8a351b362cec2c38057052a333202bc3db031634c414e82f11a7237640a18a97169604ec0b78401028a093c2c08e75038101460048205135626cc4d6815f05ba17144d88a570f620dd413286e11d72115c141818d00a200e609b84de805f08144d58001135a26cc442881f1d6600bc27f84f10a02075c4d789511362325452b87b1122207341fc840f0aae0eac42e8863017e1b4436980391a3608543ec87170f02308c15b8e690fe100e64d589b1103e325421087b11d66002410289b3135a057c29981e71a1200e40c088f509a607841e18b08807326b468480f9135600044d8881f192a26cc0af8eb30a66079c55288850f6221747af87d705c2044c2d982b70c0203643378b29184638f2017c9ab1d66207c44289b30a6600e44d7895113620dd464a8a570f62244442e88591d2e218c0e680bf0da21b4c00982050a3e21d44d689b3005e346c26f845f0972134c09b8153039d00be4d984570012081428f88751356325421089ad02be14cc0f38aa5005e26b4769818100ca080c252803f06ae02ec02b82eb030500be3eb81df0b66044c0ab8601068e19bc01780570f02308c1ad41e1908202ec6ee41d78aca07bc4d841cf94220d1a05fc09b017e27020e6c74d1119059e4d788070fc23b1c6fb4039903e26b44d9851f13620dd464a8cbb08b2115c5ae4009935a26cc01c800900621364672845110b6003419d8f4081df03340774147828a37040a3844c8277059c0b781450b02051c6cd813a838337040a3409787b6025a0dcc7490bbd035e6598cc901ad06ce66481ad85b6041a0d3ca2b020d054617387a707c6144a083ce91152e042c2268103034e05ba06bcdd90262041c0b68150807300e44d980090a3e0dd406b4039935606cc4d888890012158c4d78bd70e9226b40d689b30a3e114467283751566216c38a8f430676065c1678b75099600e444b82650282211a0d9c9b3001211442b0872a835b26c44d58001009506962b28e9a833b26bc2b2817b041a0aec1558e82833705b4081418b85da264c66b84b482eb)))) (q (q (q (ReplayFast.packedGroup 6 0x20cc20d80e1194e014c71d88f91d2612bc5dc85db1a3a3ae466684d317ee2f345a68aa51dba2d44117807b159a333c0648a19060639c442382c9159e0a7402282dd073e022c1788d390d2217c462188450b42212445d8a350eee050c361802e805b356c05289af1886329c0298e3b177234746668ea90059029644487b10a3e08144d68001014a1ec40008917135a26ac52b868911e6028c6b440a58eea01b40df81871be2028e5fb80fe80af081429a8e5f0f121c2409380928067081401940519356093c0518e7105c21792016c00b180a30645998bb902422c8c3e683011d56241c221842717fe08bc6e8805105b2089c2c68949012e33242d082db146a00b2029c9ab10d200043d884af03a610643de404f840a26ac43489ad00021ec42958551030e01b41bc81370e7614d404f8e56809b2ccc5e6815a8067198c0a988db15b900be09a810b089a366c017402d800228e402b400b935a000401680af13561cc44d8807f122e1ec44418787023e12bc30f81d30a6e31a400586b301ca0c5c3b08777114a22a4062400b815e00044d5802d136212bc3d881d30d6a26b403f8007014a013470181bf17ee220c03880b10c3e16cc48b87310066089405e805305d2002c0af853304aa1c94765840f009d02964d58001005a26c425780af0f62074c35a89ad00fe001c1128105015e26ac0168731006600044d88ca7135a01fc30f87b1110612bc0e98c690d6a38040df8bf700e202c400385b306ea02dc39286bd1b3a11dc3b48dff073e02940098e3c816f26b416e815f02d2014a057c02d004a26b2051c1b5049e2d9c1cf884680f733844d88125027e29c45a8402d9362028c03d8001005a26bc44481bf030e2fdc4d680af01fe2152057c9af05c61594069898503b2275c1108ba481471ec44d8407b936226ac4348001005a06fc6f88bf71b0d01961818e4f00c900b64d7802d0aca26b40bd80a2805b00044d5802d136222241458917135a02bc000802d135a26bc0bd807b13621ec4427868901fe35a2057c0ad135e150c74d40ad935e3a6c14885311a19028e00089b111121ec44d6885507da03fc0c3407b800226ac01689ad13622224145807b122e026c4d6807b135e150c0d2407b9362000401686cf109e26bc20d837512ae01ea04dc9af0aca087415c40958b12139a019c901000226ac43687a7136202c43e087c90ff20a3c4c3402d812a26ac4d6802d03f226bc0bd89ab0732086443682dd0002106c1be89f3059e07c4019890115a629344c380fb0f9e2b2204ac001136202543d88a52812b000401689b10f6202c403f85b31106338466689af135a0b746228b33120e2ee45a6817b02422a4408d8c511292369c04d85650ab208d465c8d5b03de34745e689d10e3205c45a880530129026e4d789ad05ba098204acdab000226c43d880b1122e01fc6cd8833022a08a46348ed707ca00a2029c2dd02f6274410082190002057c13f847f0f2a060c4938aa508d60cc2016c02d00020bbc4d84033935621b40008399162500b6016800113621ec4529402d988a2ccc4838bb902422a446288ccd19c2369c04a8d5b135a26bc10c8535005a33241818033179a1c62019cce1169a31144d7817116a215240db80a2805b26bc10c8535199a02540168e45013e026c1ba8c451666241c5dc8121152231446708da713621ec400089171ab6046c4a483db1a6226ac01980ad0b2a3cd409f8d1d049e3dc4311862900a502b64d689af04322c546d580390001028e0108d8e8073366c41981311bb2042c0b68103089900b604d8d5b005a3e744d8402d9a3a31145998907177204845488c5119c2369c1ed8d31023625244d68b4d13562e845a4802d16a204942ca89af040214d410c800105ba366c419813102161134081816d1bb204ac6d58ca502be378469c8039036e09e472785590395026e4d6800113621ec448b88f9135e05ec4d5868914ae03fa02bc1331b3620cc0f98056812b03844d64071883610b419f4065999234e42d08ca5020d015e0b68165028d01460cf829c805f04ac0cd400193662af4000402d8b063064066817104de31140128bca80531524727809705b2035a004c3db021900064d98009135a00bc02b8001004a26bc10c82f500a226ac0048001135a00bc01289af136209943d888891366086416e8f3704fe015c5e980ad135a26bc16e85bf04aa21fc0c6802d005206bc1584051935e15940324001805e26ac4d98009135a057c2998071135e037c398805106ea000410384fd09de1c5455b831b1f4602bc30f86a31362334c22081d104ca346c21e8f5f01462ff2000c9ab000200bc0388375135a014406d89af0e62037c44289b302be14cc4d887b104ca025420781a9013626bc2cf83148137026c1708109056e295414086bd0d4611046348777087a2db4188839f014a38f204dc9ab000200bc03880db135a00241ba8051136226cc299815f110a26bc06f87b1012a06a42ab854b081e099402b80d90135029628f8c0b0e1a053a04dc15f0a6609b428f8663046e31ac11e823f0176038c07a803f03d207840e381810949025619f86b50d4616c421886010e51014602b89b30a660142038c9ab135a00244d9821905ba01c42b285590a9a2c8404a82a513621ec41ba8c950dbe099440e84411df60b7c07b832902aa13b41d840959666) (ReplayFast.packedGroup 6 0x80c5528e49053100b600284811362295c4d5401f800a26b4007c2dd0e9e011c6ae400b829a0712002c005000226b40058181097e00b2005c01f000200143dd800b135e26b428f800f009a26c4441803306ea061c0e98071026e01ac199402d801626bc00780331361007e4d5800b135e003c00287bb000221a400f84bf0f51002e000800b000a1eec52989b080170804005802f041a147c0168001001e260c02680050f7626c44d6807f122e220c3c382e3036e05ec45385b30066099c13080cf0ab232e41ba87a9030e06fc36f8051103a10b409b815d068e1dfc3ca83e917b900be4d5800f1c0226c2007c04d005a26ac00789af083a26b44d8806b005d003e00582bb00a6083428f804d000226c44d6817b0d9e37f4017800e80a701344d889ad114e015c02d404d936226b41ba851f0002014c036808f1f5e2fdc026406d80a626b41ba851f135e01e40bd804d8002061c13281370099014e00287bb000226ac434805303a612bc31c401f805a00044d5881100ed0016002801f00d701b44d6401f800a0e7c03d89ab005a021c20e814b003e008c4d68aa500de01aa047c39f135600b4043841d0296007c01189ad154a01bc035c02d0e9226ac00089b1122e1ec47d7888903aa2fdc0358e1519061f9c57d85b3040e1bd45594087935600b40dc81b7135901ee002807980161a644d7406d8046006c102806c80df26ac011801f005a29f40db814b154a09f2036c2e90a6a027c7994069954e0c8a002c001000a1b3c4d84039810e0eac4fc8e60800b000400280690a3e26ac4d889170f620dd47008e3b006610bc058841b121a0cca002c9ad00d200144d8802f86ea2d34000800b0a3e2ccc4838c0508862ee40908b2b044e245c3d884af1f5e38ec0e9842f179a2fdc6668acd0e3229fc17b820b129200bc0008faf17ee245c3d8842f159a229c02b8038805f08ac1e3802f00da188c000811f11fe1ec40e98faf095e245c4d5802d10d22b1420c85a310ba11045ca8763110e21ec2e98723008a028439f86f1055101b668e8847188e06d45b8830f1b56267c6ad82d119c201961ed8d3116a201e40324051841a147c1d58caf00a1003e4d7817b0002061c09b862304120b8c007826080d3001402dc9af135a0b8c453817b001e098202bc00113561ec425781d314f101164d787430e5a1c9201fcbf7026d003e4d887b1111226b4000806d1be203fc0c34005808a001400780331361003e0228005135e003c4d840338002245c256400f93562c840008df1030e06fc05189ac800b26c4022837d0a3e26ac01685ed0002260c48b8317111e26b402b800f00661d247c68dff19b216cc32780050002245c20d8edb06662a9401f80690f6226f2019c9ad05fa026a007c41b00ae26ac01689ad06fa147c00080330e921b2c7c680ab058a2aac2d9805b0efe003c3d881011e0900ce4d5802d135a000448b8983135e159417e803280af38044d54053935e26ac016888905161ec4000891714ae01b474d8543015a26b2028c20d1a6d011600089b1008a240c0c34033935e05ec019404b8a8625dc3714045935a26c401680011356061c0df837509a62fdc56680450096013e28f8265009b3ae44234045800226c40df8bf7030e23fc4d5802d11120a2c3d8891106ea070c48b89ad041a00e452b8c17158a01b41f688171a423bec2038261033a0a4417082311a1a03e42a1896d078a192c09c403993621ec41ba8001030e26b407f851f04ca0ccc344403385220254686402d9362011428f8039135a00b41748001122e1ec444181bf030e1e1c1ba8053095e074c5fb813700661ad40388332808b26c44d7802d135a0ba413080e1007205ec00087b1030e013c07f87a88073000402289b10072002c4d68051005a015c6ad8cc906062ee43e68b33120e30142218427183201345918bff05d2081457c8535193e363c00082ef199a33846d3854905f60dda028c9b1005a26b400089170f62061c131813700a100e60008039008b1b3c4d84039936201bc005851f135a00b4174820515f221d46c780451ab62ccc4838c050886109c11387cd18322ee40908b2317fe16340598dab07b634c400082ef199a25246708da7027e165401c406f936226b40168001122e1ec40c38263026e014604f80b305d2081429a83750af639c472b816107aa30fc0ed4045936226b41b8802d00021ec40c38263026e081429a8b5a805f34c41ed807a805b00044d887b1005a06ac017804503a61ad2022c9b1005e02944d7402f99c2002c3e68b33120e3014221842718322d244d58ba1019a2c8c5ff8001005a0bfc7558bcd136201fc2d788890f62245c11380d10a3e08144d6883306fa011465380531c7623e47498bb91a3a33342698bf7169a023c43a822f16a22b340648c4302ee025c1f3829d146e0b6477485a1005e26c4000800b111200b40228ca700a60df420d851f135a245c7498bf70f6223e42698acd040626ac0d581d30dae218c634820510ea023c47f8891013238ec03780bf0e2e1b0c15b8e670ed22ca42c88e3d0efe2e92017c02f068a06d4028404581c226b2016c9b1001626ac5d08b490f9a30640008c05166634c41ed802d001626b4102853500420dd41ed8d3113621ec400089171666241c60282270886109c3e68c19169226ac5d080cd16462ffc0688ce10a3e)) (q (ReplayFast.packedGroup 6 0x1e3426981370b160f345558263006a0b842934071804e26c43d8837500de0014044851f040e24f449b8b7706c60eb4165878d09a6240464b80618112147c1658bd1133600bc29483ab00820d1c587806101f9015e00289a3120626bc15e878c80a73b345fb80468097312c08c402f80ae0eb2013c06d0096009c4d789b100de26b403889b3040a01cc1bc8815126a147c044842b00a60e9c50e83d5062213dc3118ca7005d01ce64b89b0809726c4189804a8063218c3e84027801e01c44d9803100060dec4d880270f660d0c11189170a8900c60188073057a365c4d640738f1608344f789ac80e300c42288205064501be012800680db00842b3802a804300844d6406b81fa193c079402180421202017caa5059605fc036402186e200ac044841f00d600842918072804300ac03a81e9003a00640108389030a26c4042809d00de01c4653802e80eb01ac1b8802b083e00e404482050592147a039c3d7075901c60f482cb098a217c5618d35025901be20f843307a604bc1b3844e80d700e404e801300d601bc71c89b080df0214015841f01122c2c10284cb03c20e9412b406d980e00ba035c02b118638e44d8402f859605fc44c8cca80430dc40158341018e2c7c0178abf0b662dbc0228021148e1fb43038aec804300ac01c82cb040a14d4010806f00da230c783806a80df107c33c406d86262bc2015c045005501ae02088c3004a0b2c265817f03922a9412e820480b70e0446240598a4609640b983ac80af058c1b140538a3e0dd41d640518182003a025c5390005003e4d6804b041a158c007404b8096013e4d880450f622e0a025c9ad000a0094044851f1362012c71b83790a52269c43c404b800a0af4044851f00960dd4294818d05ba18c2026c3ad00b232745d3404b9362012c0228f9d1361012e02480050a3e26b43d88375134623d4269804102f6307c50c4049800a009415e8f3b008a26b43d881950d461a840238917136614c45e386671d360a9c14d804b00920562025c3750112147c7d34047800a022428f837511f204dc7d34045935a07d44d680050aca08340074039804a001a01ac9af0e923e04513402f8682065c5b4401f8596010426583a101d2007c50c402d89a601040a089a313ba0d5c01781bc801b0af4006807500fa00b2019c9bf19fa133c50c402f8296273a016c0a115cd00ae4d6802b016a0012015c9ad136226ac0018e01135e00ac01689b1000a0004003851f06fa106c19b800313561644653891511b62dd42658e03142200e40a98346805b00ac4d88003000226bc44889751356043c7c285911bfe1d1400088d511a6000c4d5881f12a21ec45868822805712040024007800e00142b189af000626ac3348005000e15842b189b10006220c00089ab01be06ac6404007935a001400382bb041a2e640cc8002800f26bc4d6800300562084003402b805626b400389ae8057000c40e89af000226ac0d5844117d9001e4d88003000a00044d5807f192a02d40034025806a26b200fc5ef1391002e0a983468007001400180310901000e10289b1004a26b4000802b000a000c22d845d194e0a7a001c025135a007c005802b000600040058025135a00ac653802c800700043dd8005066e0cec19a851f0a22009c653851f0a220c8c000804b000a26bc2ce819305c6023453b8917057e00bc1ba851f135607ac2db87fd173a000c623402f800a05844fd8fa5048500b628f83750a2a14bc28c8005135e0ab40c980cf054629dc15f802f098213540168f24805f0dd428f80050986228c016c40b086a10946c88eb9006500964d889ad000a00ac22580250016007c1ba851f075600b4000891708a2012c01788c70f2612040008783000a116c22e8b19012626ac225817f09960dd428f86cb02d613ec6458c33161a0f542a88ccf105635ea017c02b135a0014016800b06ea147c2258025075605d40b0802f000a00b4005845d135a00ac22d8093095600045978161000a05fc5ba83750a3e276c3d881e5188e3e9c16880811ba500be3718e410a5e12ac002817f13b6226c0178aa4805b26b428f8511005a007a017c4251d71002e4d8804d003e00040238d15135626b45628869005600143d8891706ea1d7470a851f00961444160845b08ba12dc005834b171e37bc703802f0f4221ec418882d088227dc47d872d1d9e1bfc385400b800a12ac25b845d08b600040bf84cb1a2a26ac1ba8e410eba2b144348073172a01140278e030842063c55189e910ce105c627837b19fa022c073800b0465013e00089170f6226ac56288691bde00bc3d08a7910f611043418808809b00ac4d682e3000a011c00f80011a2a030c0c480cb10ce3b9a023c9ad005600144d782ad1c4e033c065886713561ec46308ee6805f1ec444383ec805700bc4d6801f005626c2019cbdd011a097a015c005135610740c98001038622243d8891706ea17f470a803308b61174255804b0582388445d87470056291c66185b3051a1e4c5868688806726ac444828b0172000448b87b10386107458d8977052e388468686670e8e16dc42e81eb161a1d5a017c9ad003e00bc2408004805f26c4016c00509962dd44d58a5706ea2a7444c804e803f007c4d789ad005a14d4010802f0002329c4d8402f935e00940178265136100be002817f09962dd41ba851f1d72) (ReplayFast.packedGroup 5 0x26cc00282cb011201bc5e889ad003a006c4d8401d922e26c200dc7b100a5005e48b80051d9a047c4d68bf7026e002a00ac6571da5002e004806f108208141658ed8801310ac044851f002d00060378c050052000412788ab003a006c00c89b111061ec46708205001200a400089b1004200ac4d9800b040a008401589b30a6626c44d6815f0002108c44187b10d361a843518c6917ee07a442e8015026e23e426f88c900aa1f5c17085b30086044c644860904d208e4639400b8f6226b416f815f084601bc102803d00321084009805d08ae01d40918067120204dc01683571da638041ba803100fa0162004cd5b0a56214453987a906ea347440e842d0a3e02242208d9b0016007c4d98dad17722a0402f89a7006a2ef477d812300ce2d24221891b135a2f340128447120223fc770858b1656333417b822b0416310c6d38b51041e03447278009004e0b6465980dd00e6029c0fb402b936226b43d88917001600fc47c40298596000200fc9b10f620dd4108800b136500064d88001000a26b46538b74801726c43d88917001623cc010852a801726c448b806f0a3e1ec44798ac71c2e15c4036800b1362245c3d88ac700de385c479851f011210ac0088375002e28740148213003d002e00189ad06ea1e1c3d48b75085a081443a804d040601a42f78add1422236c005401f95ee007a014c2cb01122f441d5834716ea26b2011c003005626ac4348856802b0b2c0f48e7a801b0054060800c802f008c45e40118022005c02d4027804e00a2018c36b0061013e02789ae80ef0dd40138afe80eb2c1c0154025979a00e45244007804a001a032c02700c901ce01381b280e3009c2404069804e2282031c0270a15017e0138f3e80bb009c6354057804e17da022c027142900860228021135d013622e80ec8063018c4d64027936201bc0138031040a0014165804d0a3e015c61c895504a605347618041085602244cd8f9d14ae004c576805d025238f202bc027000a10ac165851f009a022400e8dc8809b01bc01380050112147c1028bd0806b14a4020804a8063009c002842b040a01bc013800505960dd41b183110a3e022401783ad13622f945e88c9d029a0d1c01d803112020bbc45689b3126a325c7b4804d153e2bb42098068806301bc01380050a3e0dd4044802f05962f441d68c9d068e0d8c03889b10f6214a401a806f004e0014044851f06ea14a401782cb17a20eb464e834700762f940a6899b06c60c4403889b10f6224444448045161e26bc79c80fd00be010c02b84d3034222b447c8327126a346c48d885d00622f8a02bc06f004e00141ba8060806b325c49a89ad00ae))) (q (q (ReplayFast.packedGroup 4 0x23e45fb8d1b13621f5c36a842b0dd10026037851f000a0b2c044820509ee33d4004400780021e9c00080071c7626c2003c005002226cc00380770a9600e400289a700022404587837d135a00e428f841f01120eb4165867902be006401d80fd09be010c5774007800224045fb88f48003001400380010296094a000c205135a001400389a70022006c165808908560104006800100ed00364d78b2710f2197403582e11362003c1ba8f190f2d0006002800701120b2c00889a7008210ac28f8375005e02441a389ad154a01645f28ed9003600044d88005008213444d18a1880030004587855701fa04bc08b803303760182000c9b1003626b400380050a3e0b2c1ba8091011210ac0178347026e00444d3804100962d246c7836306222f940a68b4d1ab61ec41ed8047116223d44d18f110002012438d800c803726b40bd817d02f22fdc00280070a3e0e040ee8be50342068c00380050596022428f8bd1085600bc008804100960eb400d801d1ab6001c00282cb0112147c215802f0122007c6d68faf1361007e00383db000a2d2416580890a3e2f441a38d8f169a00060028ccd006e310c0038c0517722ef422183eb165631444a489af1a3a33840008d31179a3cd4770806505ee08aa00ec0890856103c20980a918a9006e1ba851f00c6) (ReplayFast.packedGroup 2 0xdd40098389059607a40048005136200044d6801713663e741c4815f00161ec434d80831d26195c00a80068013003402280570012104c74986a10d462fdc20c8247182e2eaa006c457154e3b4c1164009800a0e2432b8ed3000f2bac19c822c8003001c0048001120226b40f48005059600ec04487a711ea)) (q (ReplayFast.packedGroup 1 0x2044d8851f041a001c034800300460efc6204001809e0002003c9ad135e08342b18051174500160008005040a26c44d685350016005c4d9815f1f3a) (ReplayFast.packedGroup 0 0x40388004800300044d7800f0706))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008240800000000004000840000000008001000a0600000a0200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008240800000000004000840000000008001000a0600000a0200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008240800000000004000840000000008001000a0600000a0200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 55, 77, 78, 85, 87, 100, 115, 154, 159, 174, 219, 226, 229, 235, 250] 0x40008240800000000004000840000000008001000a0600000a0200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
  · change Q7.OrbitH7.ext p d 39 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 113 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j7.mp hpred)
