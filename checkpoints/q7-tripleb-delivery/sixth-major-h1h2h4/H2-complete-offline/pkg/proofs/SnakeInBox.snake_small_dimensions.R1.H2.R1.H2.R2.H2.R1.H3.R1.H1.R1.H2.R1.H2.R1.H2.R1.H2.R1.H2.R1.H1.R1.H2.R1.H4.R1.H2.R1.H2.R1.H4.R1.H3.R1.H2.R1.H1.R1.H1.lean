import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d236464889)) (.fork (leaf 0xe61ac31823) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x2023c470881)) (.fork (leaf 0x1ae2644b893) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ce39471863)) (.fork (leaf 0xf61cc29833) (leaf 0x12964b276))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xbf57723a)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xf61bc3686b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xa611421803) (leaf 0xda1ac32863)) (.fork (leaf 0x1822844e821) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x20220438841) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xdcdb2362)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b635c69853)) (.fork (leaf 0x1ce1bc33827) (leaf 0x103e00260))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xba1540e815)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ce38c63867)) (.fork (leaf 0xf21dc39837) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xce595242)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xe21bc3384f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x10c147) (leaf 0x1be36c6b8d3)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f23d4728d5)) (.fork (leaf 0x15e2444788b) (leaf 0x14685c))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xe7dc838e)) (leaf 0x1fe2fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 4 3 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e234466891)) (.fork (leaf 0xee1a433863) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1b22644a889) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ea3b472865)) (.fork (leaf 0xfa1d439865) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xc6d8623e)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c23646a859)) (.fork (leaf 0xe21b43582d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1de39c578a7)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e634c59873)) (.fork (leaf 0x19623c45883) (leaf 0x148689510))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xe2dbe37a)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe21a433829) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xde1ac1782b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23a4738c9)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xd5da4346)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1fa3746689d)) (.fork (leaf 0xf61dc3a873) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xb6565234)) (leaf 0x17a2b44682d))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1a625449883) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x12b826)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 10 6 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 1 6 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x19a32c6284d)) (.fork (leaf 0x1ca19422825) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x72064)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ea39471865)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12d653278))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc357f23c)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b235c6a899)) (.fork (leaf 0xf61ac3182b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x15224444809) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xe05b924c)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ea3646a895)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x106e06262))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x14227c1081f)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021e43b875) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xd259d338)) (leaf 0x17a2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x108a0f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb255d2b8)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16224447889) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x12a824)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 13 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 9 6 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 0 5 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ce1dc34867) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x15222414809)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xf21d432835) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xb615429843) (leaf 0xca58d240)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1be36c6985b)) (.fork (leaf 0x1da1b43584d) (leaf 0x11762744c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ba354668c5)) (leaf 0x1ce2bc53827))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x15a2744888d) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xe5dc4250)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1be3646b897)) (.fork (leaf 0xe21a432829) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x10ca17) (leaf 0xba15426845)) (.fork (leaf 0x1c22844f891) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1d239454869)) (.fork (leaf 0x1021f43d875) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd9dac248)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1e61ec3b873) (leaf 0x125e44486))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xba56d236)) (leaf 0x1de2c45788f))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x110a1f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14a864))) (.fork (.fork (leaf 0xe619431843) (leaf 0x12c8a8)) (leaf 0x1ce35c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 11 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 2 7 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3943a8670cc1963084504a)) (.fork (leaf 0xca18c22825) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x87)) (.fork (leaf 0x16e27c4b893) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e639c718c3)) (.fork (leaf 0x1e61cc31833) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xc157b2f4)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf61b43582b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2023e440879)) (.fork (leaf 0x16629451883) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x2023c4748b1)) (.fork (leaf 0x14624c41803) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xdf5b724c)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e636c698c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x105603262))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x13e25c0f817)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xee1cc33837) (leaf 0x140850))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x122894)) (leaf 0x1ea2d459835)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfe1bc3584f) (leaf 0x138840))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ee3cc738e3)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x15069928c))) (.fork (.fork (leaf 0x10815d) (leaf 0xe9dcc252)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 4 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 13 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 16 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ae354698c3)) (.fork (leaf 0xde1a433847) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x14620c11803)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xea1cc32835) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xc214426849) (leaf 0xc8589310)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1be3746d85b)) (.fork (leaf 0x1da1b435865) (leaf 0x13683c))) (.fork (.fork (leaf 0x102145) (leaf 0x17a2ec5a8b3)) (leaf 0x1ce2bc538a3))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19a2444688b) (leaf 0x14968b514))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xe45c124e)) (leaf 0x17a2ec4e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1d21e434867) (leaf 0x133836))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xea1cc1a833)) (.fork (leaf 0x1822844f89d) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e23a4728a9)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13e675282))) (.fork (.fork (leaf 0xea15422815) (leaf 0xd7da8248)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1be36c6b89f)) (.fork (leaf 0xea1cc31853) (leaf 0x124e42274))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xb8569236)) (leaf 0x1622bc5588f))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ee39c5b877)) (.fork (leaf 0x13a2644a893) (leaf 0x159eac292))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xf15db256)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 11 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 2 3 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x19a3144684d)) (.fork (leaf 0x390360680ca18822024) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x2102202402803004)) (.fork (leaf 0x1722644b889) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xc214427849) (leaf 0xc4d82302)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b235c64859)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x1ea3545a895)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1922a444809) (leaf 0x144858))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x12781e)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ea35462895)) (.fork (leaf 0xd219c32849) (leaf 0x10960b264))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x7e0dc17827)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021e434859) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xd45a1246)) (leaf 0x1ea2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021c436851) (leaf 0x1398c2))) (.fork (.fork (leaf 0xba14426845) (leaf 0xb4561234)) (leaf 0x15a2ac4682d))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1a22c448889) (leaf 0x148860))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xeddd4254)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 10 3 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 1 2 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 17 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e635469893)) (.fork (leaf 0x1ce1dc33863) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xda1341680d)) (.fork (leaf 0x1ba2f44e895) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1d239c638a7)) (.fork (leaf 0xea1942a835) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xe615429813) (leaf 0x121812)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfa1b42682d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1ba36c668cb)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15a2744680d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xe6dc638a)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1be35c63897)) (.fork (leaf 0x1d21e434865) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1021041e821) (leaf 0xea1cc2a853)) (.fork (leaf 0x1422744c821) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1021fc3b86f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xdbdb035e)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1e61dc39833) (leaf 0x13b846))) (.fork (.fork (leaf 0xde14427847) (leaf 0xbd5732e4)) (leaf 0x17e2bc5388f))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xf55e3258)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 3 6 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b6334658c3)) (.fork (leaf 0xd219431825) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x85)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e6394718a3)) (.fork (leaf 0x1e61ec39833) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xc05792f0)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xf61b435863) (leaf 0x110619268))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xf61cc35863)) (.fork (leaf 0x14e29451883) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x14622c41803) (leaf 0x143856))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12681c)) (leaf 0x17e2f45d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e635c69893)) (.fork (leaf 0x1ce19c23827) (leaf 0x131832))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xea1541a815)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xfe1dc39867) (leaf 0x13866927e))) (.fork (.fork (leaf 0x103153) (leaf 0xcf597242)) (leaf 0x1722d459895)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x1c23746d8d5)) (.fork (leaf 0xde1ac3384f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1d239c728e3)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15e27c4788b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1298a2)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 4 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(inc h 8 7 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 16 1 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1a233448851)) (.fork (leaf 0xd219c31827) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x11620c05803)) (.fork (leaf 0x1b22844c889) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ea39452865)) (.fork (leaf 0xfa1d439835) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xc758730c)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f23646a859)) (.fork (leaf 0xda1ac3284d) (leaf 0x11562326a))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x17e2ec578ab)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe35bf37c)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21a433849) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1622bc1882f)) (.fork (leaf 0x14227c4e899) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1d239c64869)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x124818)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1c237c6d89f)) (.fork (leaf 0xf61d439853) (leaf 0x13a844))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x11b806)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1a625c49883) (leaf 0x149862))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xf05d9256)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 18 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x19a32c4684d)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x7506a)) (.fork (leaf 0x13225c4a889) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13d84a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc3d802fe)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1c23646b899)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x13583a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x17a2d44e895)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ea3cc69873)) (.fork (leaf 0x15226444809) (leaf 0x146685286))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xe0dba24c)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b23544a855)) (.fork (leaf 0xe21a433865) (leaf 0x1328b4))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x15a29416825)) (.fork (leaf 0x1be27c4b81f) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1021e43a869) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x123816)) (leaf 0x16a2944a835)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1021c437851) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb355f2bc)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16224446889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xecdd2254)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 13 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 0 7 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 17 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b635469853)) (.fork (leaf 0x1ce1a433827) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xba1340e80d)) (.fork (leaf 0x1ba2844e81d) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1de3a4738c7)) (.fork (leaf 0xfa1d432835) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xb615429813) (leaf 0xcb58f240)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b634c6585b)) (.fork (leaf 0xfa1b43282d) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ea3946a8c5)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x19a2b44888d) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xe65c5388)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ee3646b897)) (.fork (leaf 0xf21a432849) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xea1942a845)) (.fork (leaf 0x1822844e899) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xdb5af24a)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x2023846f8a1)) (.fork (leaf 0x1e61dc39863) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xbc5712e0)) (leaf 0x1de2bc5588f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2023f46e8bd)) (.fork (leaf 0x16a2744c895) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xf45e1258)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 3 4 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1181cb)) (.fork (leaf 0x1ca1a432845) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x5b036)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1d2394718c5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11e88c)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xde1ac3182b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023fc4087f)) (.fork (leaf 0x1c62cc51883) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x18628c41803) (leaf 0x145683286))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xdfdb824c)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x398370680ce18823026) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xba16c0e81b)) (.fork (leaf 0x1be2844f897) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfe1dc33837) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xd159b244)) (leaf 0x17a2d452895)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1de1bc3584f) (leaf 0x11de34270))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb155b2b4)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x12223c46889) (leaf 0x14785e))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xeadce252)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(bitC h 36 1 5 (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 13 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 9 4 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 0 3 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 16 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ae35469893)) (.fork (leaf 0x1ce1bc34867) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x12222408809)) (.fork (leaf 0x17a2844e88d) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xea1cc2a835) (leaf 0x13466127c))) (.fork (.fork (leaf 0xc214426811) (leaf 0x120890)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba36c6585b)) (.fork (leaf 0xfa1b43582d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x17e2ec5b8b3)) (leaf 0x1ce2dc578a7))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x19a2744688b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x128820)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1d21a433829) (leaf 0x10c611266))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1722dc1c837)) (.fork (leaf 0x14227c4e821) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f23a472869)) (.fork (leaf 0x102a03) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xd8daa248)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1e61d439853) (leaf 0x125643484))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb956b236)) (leaf 0x17e2c45788f))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1aa2644a893) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xd619431823) (leaf 0xf25dd256)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 11 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 2 5 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 18 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2402803004003004)) (.fork (leaf 0x1422644a889) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ea3a472865)) (.fork (leaf 0xf21d439855) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x11f88e)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f23646b859)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11462126a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e638c69873)) (.fork (leaf 0x15623445883) (leaf 0x147e88288))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xe25bd24e)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ea3544a855)) (.fork (leaf 0x1d21a433865) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x620bc1682b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1021e42c839) (leaf 0x13be704de))) (.fork (.fork (leaf 0xb215422815) (leaf 0xd55a3246)) (leaf 0x1722dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021c428831) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xb5563234)) (leaf 0x17a2b45282d))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x12e25449883) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xee5d53a8)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 10 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 1 4 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ce19c31847) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xde13c1780f)) (.fork (leaf 0x17a2744681d) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ee39c71867)) (.fork (leaf 0x1ea1d432835) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xcd593242)) (leaf 0x1762dc59833)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xe21bc35867) (leaf 0x1378be))) (.fork (.fork (leaf 0x104147) (leaf 0x1ba36c6a8d3)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xe75c738c)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1d21a432829) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x20238440861)) (.fork (leaf 0x1c22844e891) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1da3946686d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14267d284))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xdc5b1360)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ce394718c3)) (.fork (leaf 0xf61cc31833) (leaf 0x128649276))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x11d80a)) (leaf 0x1de2fc5788f))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1aa2744a815) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x12d82a)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xd219431845) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x5)) (.fork (leaf 0x16e27c4c897) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e61ec39853) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xbfd782ee)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xde1b43582b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xc611421803) (leaf 0xde1ac33863)) (.fork (leaf 0x1c22844e821) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1e23bc738af)) (.fork (leaf 0x12622c41803) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xdd5b324a)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ce1dc33847) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x13a2540e815)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ce38c53867)) (.fork (leaf 0xf21dc33837) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x101153) (leaf 0xced96242)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1bc35867) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee3cc6b8d3)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x15e27c4888f) (leaf 0x1468dc))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x129822)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 4 4 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e234466851)) (.fork (leaf 0xd219c31847) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722844c889) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1da39462865)) (.fork (leaf 0xfa1d439855) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xe214427811) (leaf 0xc758723e)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b235464859)) (.fork (leaf 0xfa1b435865) (leaf 0x114e22442))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x17a2ec568ab)) (leaf 0x1ce2bc548a7))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1962ac45883) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xe35bf24e)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1d21c434867) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1622b41882d)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23a473869)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xd65a5348)) (leaf 0x17e2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12363f272))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xb6d66234)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16625c49883) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x12b8a6)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(prev h 10 7 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(inc h 1 7 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1da3346584d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x73066)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ca38c62865)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xc357f2fc)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1b235c6a859)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1ea3cc71873)) (.fork (leaf 0x19224444809) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xe05b9370)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ea3646a855)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x107607262))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x7a0d416825)) (.fork (leaf 0x17e27c4b81f) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021e43b869) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xd2d9e33a)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1021c437869) (leaf 0x11f637270))) (.fork (.fork (leaf 0xd214424809) (leaf 0xb2d5e2ba)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x14224446889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x12a8a4)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 13 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 9 7 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 0 6 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b635469893)) (.fork (leaf 0x1ce1a433847) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x19222424809)) (.fork (leaf 0x17a2844e81d) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf21d42a835) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xcad8e240)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1be36c6585b)) (.fork (leaf 0xe21b43282d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1da394668c5)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x19a2744888d) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xe65c5250)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1b235c63897)) (.fork (leaf 0x1d21c434865) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xda19426845)) (.fork (leaf 0x1c22844f821) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1021f42e83d) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12589a)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x2023846f8d9)) (.fork (leaf 0xee1cc31853) (leaf 0x126645274))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xbbd702de)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1aa25449815) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xe619431823) (leaf 0xf3de0258)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 3 3 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x10f1cb)) (.fork (leaf 0x1ca1d434865) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x4f01e)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e639c718a3)) (.fork (leaf 0x1e61cc29833) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x11e80c)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf61bc35863) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023f44087d)) (.fork (leaf 0x15629c51883) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x2023c4688b1)) (.fork (leaf 0x18624c41803) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xdf5b736c)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e636c69893)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x105e04262))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x4207c0e81b)) (.fork (leaf 0x17e2844f897) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xd0d9a244)) (leaf 0x17a2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xde1ac2782f) (leaf 0x1388c0))) (.fork (.fork (leaf 0xa212422809) (leaf 0xb0d5a2b2)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x11018f) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xea5cd252)) (leaf 0x2023045e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 13 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 9 3 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 16 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xde1a433827) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x18620c21803)) (.fork (leaf 0x17a2844e895) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ea1d439865) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe214426849) (leaf 0x120810)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba36c6985b)) (.fork (leaf 0xfa1b43584d) (leaf 0x1368bc))) (.fork (.fork (leaf 0x103145) (leaf 0x1ea3cc5a8b3)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15a2744688b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xe45c1380)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d21a433849) (leaf 0x1338b6))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1c22844f89d) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e23a472869)) (.fork (leaf 0xf61cc3585b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xd85a9248)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1e61d439863) (leaf 0x125643274))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb8d6a236)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16a2644a893) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xd619431843) (leaf 0xf1ddc256)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 14 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 11 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 2 4 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1da3344684d)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x610a212422843084)) (.fork (leaf 0x1b22644b889) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xf21d439865) (leaf 0x13065927a))) (.fork (.fork (leaf 0xe214427849) (leaf 0x11f80e)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f23646b899)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1be35c4f897)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee3cc59873)) (.fork (leaf 0x11e23445883) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x12789e)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ea35462855)) (.fork (leaf 0xd219c32829) (leaf 0x10960b414))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xee19c1b827)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d239c72869)) (.fork (leaf 0x1021e434839) (leaf 0x13be70280))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xd4da2246)) (leaf 0x1722dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021c434851) (leaf 0x12163b272))) (.fork (.fork (leaf 0xda14426845) (leaf 0xb4d62234)) (leaf 0x17a2c45682d))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x340580a012223846010) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xee5d5254)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 10 4 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 1 3 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1b635c698c3)) (.fork (leaf 0xce18c23827) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17a2744a81d) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1de39c71867)) (.fork (leaf 0x1ea1d432855) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x121892)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1da1b42682d) (leaf 0x13783e))) (.fork (.fork (leaf 0x101147) (leaf 0x1b235c6a8d3)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x19a2744680d) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xe75c7250)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1d21a432849) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xf61cc2d853)) (.fork (leaf 0x1822844e891) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1da394668ad)) (.fork (leaf 0x1021fc3783f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xdc5b124a)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e639c728e3)) (.fork (leaf 0xf61cc31853) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xbdd742e6)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xf5de4258)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 3 7 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b63346588b)) (.fork (leaf 0xea19431845) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e639471863)) (.fork (leaf 0x1e61cc31853) (leaf 0x13c848))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xc0d7a2f2)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xda1ac3182b) (leaf 0x110619430))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023c440871)) (.fork (leaf 0x15629451883) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1de39c5786f)) (.fork (leaf 0x18622c41803) (leaf 0x144681286))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xdedb624c)) (leaf 0x17a2ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e635c69853)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1318b2))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfe1dc39837) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xb215429845) (leaf 0x122814)) (leaf 0x16a2cc4a835)))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x1c23746d89d)) (.fork (leaf 0xde1ac3382f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3cc728e3)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15e27c4780f) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0xe95cb252)) (leaf 0x2023045f8bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 4 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 13 3 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(inc h 16 3 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ce1a433863) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x12620c09803)) (.fork (leaf 0x1b22e44c889) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xea1cc32855) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xc7d8830e)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b23544c859)) (.fork (leaf 0xda1ac3282d) (leaf 0x115623444))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1722dc5a8b3)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13a2444688b) (leaf 0x14968b288))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xe3dc037e)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf21a433829) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x720dc1a833)) (.fork (leaf 0x14227c4e891) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d239c54869)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x124898)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xb7d68236)) (leaf 0x1622bc558a7))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1ee39c6b877)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1498e2))) (.fork (.fork (leaf 0xce19431843) (leaf 0xf0dda256)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 2 2 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 18 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a23344684d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x79072)) (.fork (leaf 0x1422644b889) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1da3a4728c5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc4581300)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1c23646b859)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ba3544e895)) (.fork (leaf 0x16a2b4548a5) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x19226444809) (leaf 0x146685508))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xe0dba372)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ea3746a855)) (.fork (leaf 0xf21a433865) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xea1941a825)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1d239c728c9)) (.fork (leaf 0x1021e43a859) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x123896)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1c23746a89d)) (.fork (leaf 0x1021c437831) (leaf 0x139842))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x11a804)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16228448889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xed5d3254)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 17 4 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340880d) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x13a2340e80d)) (.fork (leaf 0x13a2544681d) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1de3a4738a7)) (.fork (leaf 0xfa1d42a835) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe615429843) (leaf 0xcbd9031e)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xda1942682d) (leaf 0x11862926c))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1ee39c6b8c7)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14c691520))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xe6dc6250)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1be35c69897)) (.fork (leaf 0xf21a432829) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xde19c27847)) (.fork (leaf 0x1c22844e899) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1021fc3d86f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xdbdb024a)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x2023846c8a1)) (.fork (leaf 0x1e61dc39853) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xbcd722e2)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1aa2744c895) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xf4de2258)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 38, 70] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 3 5 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1a23346584d)) (.fork (leaf 0x1ca1d432845) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x6a054)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1da39471865)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc2d7e23c)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf61bc3582b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x17a2b44e88d)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ee3d479873)) (.fork (leaf 0x13224444809) (leaf 0x145683504))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xdfdb836e)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1b235462895)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x106605262))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1422741081d)) (.fork (leaf 0x14227c4781f) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xd1d9c244)) (leaf 0x17a2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xde19c2782f) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd212422809) (leaf 0xb1d5c2b6)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23dc798d7)) (.fork (leaf 0x14224447889) (leaf 0x1478de))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xeb5cf252)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 13 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 9 5 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 0 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 16 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b6354698c3)) (.fork (leaf 0xee1a433847) (leaf 0x130830))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1322240c809)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ea1d439835) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xe214426811) (leaf 0xc9d8c240)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1be36c698cb)) (.fork (leaf 0xda1ac2682d) (leaf 0x11762726c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ee3cc5b8b3)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1f23d4798e5)) (.fork (leaf 0x19a2b44688b) (leaf 0x14585a))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1288a0)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xe21a432849) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x20230440841)) (.fork (leaf 0x1822844f891) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d239464869)) (.fork (leaf 0x104a07) (leaf 0x142854))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd95ab248)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf61dc39853) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb9d6c236)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1aa2744a893) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x12c828)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 11 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 2 6 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a233464851)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x640a813024043084)) (.fork (leaf 0x1722644a889) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1d239462865)) (.fork (leaf 0xf21d439835) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc658523e)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1b235c4c859)) (.fork (leaf 0xe21b43584d) (leaf 0x114621440))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1da394568a5)) (leaf 0x1ce2a4538a3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e638c59873)) (.fork (leaf 0x19623445883) (leaf 0x148689288))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xe2dbe24e)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xe21a433849) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xda1ac1682b)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e23a473869)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x141852))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xd5da4246)) (leaf 0x1ee2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ba3544e85d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12263d272))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xb5d64234)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16625449883) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x10218428821) (leaf 0xeedd63aa)) (leaf 0x19a31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 10 6 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 1 5 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b635c69893)) (.fork (leaf 0x1ce19c31827) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ce38c638a7)) (.fork (leaf 0xf21dc39867) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xcdd94242)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xe21bc3584f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x107147) (leaf 0x1ea3cc6a8d3)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x11718d) (leaf 0x14d693524))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xe7dc8250)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xde1b435863) (leaf 0x134838))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xd219c32863)) (.fork (leaf 0x14227448821) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1da3945686d)) (.fork (leaf 0x2022043c841) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xdcdb224a)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ce394718a3)) (.fork (leaf 0x1e61ec39863) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x11d88a)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x2023f470881)) (.fork (leaf 0x13e2644b893) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x12d8aa)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d9a20dc8490521106639d8a16882f0aac2af409f813e184c50644158a22285a209c8d30c81104643e82651105103e50689db0ecd10365068149044d102e354870088131fbc43e4407910a2adc44144059352285a201c90912160a421fec9d7142d0fee47188e714450fe62a589eb14190fc644683f087ef232c4628a2287eb0cec19e828887e70f9c43283f191220a5a1f7c70b15421c121f6c105020e0a521f5c7e712ae24aa1f4c829105a0a421f3ca0f10c209b443243e5866a0cc414443e386720cdc14443df899a126a1eec3d307b20f6e41388bc87ab0c3c18a8294879b3a3474e42cf859e338a1e4c2cf19c10f1e1678cde873b0b3c66e4395859e336a159c2b317f50e1e1598bf886ff0acc5fb436f85662fd21b1c2b317e50b061608bec86c30b045f5435585822fa21a9c2c117cd0d2e1608be485870b0c5e7434985862f321a2c2c317950d0e1618bc886830b0c5e3432580162efa166c2cd16dd0c8e1668b6c86430b345b5431b859a2da215fc2bf169d0b161628b3e861b0b1459e42c7858e2cc215dc2c7165d0ade59082b705762c4a17dc2b7161d0bde50485c885c728142de42df8fd6284216ec6a30e110b6e337867114450b6650887e512ae24b216ac29d0be220cc2f342d381f6282a168ccf90fe233ea167ccd700023362026c2eb009a0bca164cb47169202562fe8095141d0b0e5e1829f17890b065f08be3057b1ac450942b997a229545e942b397de0a945f842b1975e2eb45278b8480172dcc00582cb059a2ea41588b5f16de2dfc00582cd057e2ea41588bab17222e4c5c28b7b16da0b3c5ae42b197362e645aa8a4916ad002e16882d3059a2dc41658b6305922d4c1628b4505860acc15c82bd05820ac40058e9b1d322b52005c00b15c50ac61588af085830b0457d42bd857a2c2215cc2b916310ace1598b2885870b0c59b42d396e62e0a168c2cd05960afc5ca8b97170a2dcc5bf8b6f16c20b3e5a78b4714862d2215bc2b715fa0a6457f42b7856e2c02166cb6505422d9a165c2bf05922d4215fc2cb059a0afc15d82b716462c9458e8b1116262c34580813f15fd0b361638b3285970b145a042c985920b1c1618b3485930b145a142c79656000c59642c596720a7459d42c385660afc59342b385720acc58b42b9857a0ae458342bd85820af457c42c185820b0c74c8e9715a50b0e0058ae085830ac457742bf85660aec58a42b385720acc58242b9857a0ae457b42bd857a0afc74b8e9515a10afe0058ade857b0ac457642bb85660adc58142b385720acc57a42b985720aec74a8e93159d0aee0058adc85730ac457542b785662bcc15b82b91d223a3c56542b980162b6215bc2b115cd0ace15982b71d263a4456642b780162b6a159cae90563281c572400b94062b5a004c009151a002a157c0091516002a155c0091512002a154c009150e002a153c00914fa002a003c00914de002a002c0051466001a152c0051462001a150c005145e001a001c005145a001a000c0011456000a14fc0011452000a14ec001144e000a14cc001144a000a14bca09140a287a14aca0714062872148ca051412286a144ca03140e2862143c00b13fe0022142c9fb00150a0e4fa800a850327cc005427f93de002a13dc98b001509e647b800a84ef23d4005427591e6002a139c801000d09c63ff800684db1fec00342698ff2001a132c7f7000d08fe3fa8006846f1fcc003421f8fae000a10cc7d5000508563e9800284271f3c00142118f8e002a106c6c5000d082e3618006840f1b0400341ff8d7a001a0f5c6bb000d07a635c800683831adc00341bf8d6a001a0ddc6b3000d06de346800283631a2c00141af8d12000a0d4c6870005069e34280028327189c00341918c4a001a0c3c623000d060e31080068303187c003417f8c3a001a0b5c61b000d05a630c800682cf185c00341658c2a001a0b1c5e3000505862f0800282bf177c001415d8bba000a0adc5d7000d05662ea800682af174c00341558ba2001a0a9c5cf000d05462e68006829b168c001414b8b42000a0a3c59f000505062ce8002827f166c001413d800e16640024139800e165c0024137800e16540024133800e164c002412b800e16440024129800e163c00241278006163400041258006162c000410f80061624000410d8006161c00041038006161400040f58006160c00040eb8aee002206fc5710011036e2ae800881af155c00440d58aa20022069c4d5001103361ee800881970b4400240c9859a0012063c2cb00090316163800481670b1400240b185860012057c289000102b6142800081570a0c00040a985020002053c27f0001029613980088147059400240a182c2001204cc15f000902360ae800480f7056c002407982b2001203bc157000901d6095800080e704a40004071824a0002037c0b3000901b6057800480d702b4002406781560012032c0a90009018e053800480c30294002405f8146001202ec0a10009016e03b800080b301b4000405780ce001202ac0650009013603080048087017c002403b80aa0012012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x144014635928a284a2bac94d14250abe15785748c530a84314463190ce283a316c863141d0a2e000828a8c4f219450745db8006176a153c2a711f104b614f812c86e70dcc507437586ea283a1bcc379141d0f8615383e086ef0ddc5074625854a1b1a311c29d00f9188614c802685af001416b44df8552137a034c00300d1125624a8a148c3f126450a4497892e285230ec29f0d1d08861108a0c8447088c506427d800e09f2112c2251419126e24d8a148c3724b45084619925e284230bc9311421185615789f68c2726a450b4009801227f2308c9a3142d17fe4938a108bfb26ac50b45f3934e285a2f6c9a5142d03e607c8a0a81ef03dc505450f8a1e285a2f2c65d1415178e14e85e68bc3198450545df8cb2282a2bec65b14150d16004857c864328444bd852f09dd0b1e1a28321176e0ac45d68baf177219b45cd8b9f17122dcc16343218642177c1908b73058e2e2c5ba831b0ae20b2418682bb0b0a0bec5858a371619177e5c28b8916e60b1a252cd99094a366a2eec78b154a1e3a25ec7a10979176606180c10511175e3ce85fb0c89175645b8ab91179174e61787151861108e2118a1081fb03f450542dd8e1a0b722e8c3ef037e1c4414b45858b0a2c7a2bdc57b1cc1173e2bd8e5e86430c845d242c985922d2a2b8c57116b1173601a805705d917266a483171a9515b614e83350ad916f663f8779190116d66cc88931b35169604e85a391d2282a2d0c8d3095222e440382908b3f22e410984f28b3b0bac06382ec8b371c8c0e882970b33001414a4597997a1eec65d4595991a323c63f8c8118e629b463545938ece28322c8c7b70f11163e1798a3505dd1636447888b1445162e506822904491626265816f0939161e307865888a7114c50b43278d5a1c02192c143099d0b2e0a1825703350b0e1c28893141d0b062e38306857f0a642d242b9906620bc14842b39a920c9c6a5400b8572161c15982c1058a2f7c161800b16e60afc5bd832505622e32005c32505620b2c5c88ba700162f022c3c17518110ae660d8c190b0e0ae46054587858a2f6c1b08387069305d460342c58692161c1908ba7058a0b2c5c94587977a0c845d18b9917362eec5d78a5117590c861628b8f16e60b1e15b8b76858b0adc15f8b7c856f0c842c38589058a0b1c2c282b68b130b245a645878ae22d6a2c2c58514162c742e38b1a8b0b2c6c0298b1c8b0733240038cca8b03341c0028d088aff373c4758dcc897738c425d8e328af7284472e852f1cb50c8e73e82af1cfd0b3674280091d0d0b2e15f8b81059a15c41658b5e857f0c8c2bd82c9057d15ee2b88b5c82eb2ff45ff817514290b461688a128af308b40fa8577811e2334507421d843a28322b9ca0d0d5a1ecc3b7424f98fe093c640457196aa027c5ab456f975a2ebc33f8679052d107650686ad0f6610722b6c08900f9157e2d586408abb285c418854a8ab71a8c3834559942224b455a892e8aaf217c50741d383a628820dfc701037e1c12113c227141915562978a108a27144c50b4553941607ae3db8658837706ec0f587028a5f26ec2978a168aa3282c32d84fb0a9f199c14b454d83aa075c144454b936e23ec4d545499442099c11482228a8b285425781710929150e1da88cf0c8d14fe52281f68a7b05bc09d81b5034114ee115813b03f114e601c80e28a6b0fb414a803301c514ce0eb807c8a6308ac0ea813103f114ae20083ff051114a6183830b147623c45054527903e209414b4521941e1fa44648831136e13ca28dca0f10ca2ad443344fb9416196c0b3865889f30f5417644f390c2283a277c92914211396115822489bb0874111807b09b708b414a44d98cf619f451144d792b225544a98957052e19d433b8a2289ab38544ad8e1689a70f5418444d18e3a288a267c1f3147e07da263c4951429131634086831445130e2f78640898301e414a441b9096106a25ec6cd0e821e2a25bc7390e6e12d640282908953212425444b38d520a42254c8051171128e3d084a2894f1ed439d878e894b227c44c829689471b243db878c892725744b08a228923103c4d144898c56198a242cc351895120e63f8231190111f64438a9b110103fe07f8a0a88f71b243c9447990d2283a0b0c60b02c2101a23bc15f035e0a4223ac6cd08e71a4c347447189262852237ce450552391a236c6a3052d109e0b5842688d71fbc4a244699c2a385c4b28967052d04060808a0a88cf0a5c3f1886888cb23a420340fb9416291c07d409f813e184450544639ada3602230cdd9054e376a22bce6708ad117e3f48a1088bb29e428a445b8ee2283222cc4cb060910fe21f8e7088af10fc737445592aa254c51144538a2e29a428644519296284a227c65d1526197a226c62b0cb910de21b8a0c8897132c18344498a5a076428944478e5e1a3a222c52d0a2510ce4f284328887275c203841103060a5a215c1830855110644d8a22887f39ac1558e6c887b1ab44a2443b94161bc4377865888731d0c3a08290886f2764219c6ad0ecd103e42284328383283441e840f13b610443b681c1052d10d650587b70cb110ce421829088631fc4509442f83220a5a216c9cf13aa288a215c26d052d10a64428ac310fd109e1398296884b1e8420944238fd226dc49443f387e6283a210c84b0e7e179a20fc7b70f191076506873b13b2) (ReplayFast.packedGroup 6 0xfc42fc846690ff16cc33386468fc70fc414b87e30c6121de50586650c0a1792438c52d0a1d21a650787e9139613ca433c60b0bc51eae2fd87ab0c8121962e1870502b615f2431ca0d0d5a183c4f28592904b1e844124861857a18d242fca0f0bf21f9242dc6650bea191242cc79b08f5215e05e80bf05110a8e16f82a3141d213646388d508a920e6257803905d520de1108a59044520d614887fd057d209636487949047133424b41238cf61fea090c1230242288240fc6d70f1120664db8a170aaa076428948038f122a8c3c748018b5a0afa3ffc25b0f1d1ff636a86d305211fee36b84948ff305c414447f789ae1f5c2d885108feb2844511845512ea186a366c6cf0d9a0a423f9c5af057d1fae50785f113961f920c3c169030e1792239c6cd08e51f9650787e90f611f7e2fb86650c891f6647e88ff05211f5e4ab8959052d14be275852e8fab14b4297c52f0bd91f4e24a8a6109351f46149828a8f9f285c29681e10a2511262248a168f9b07940f1828884c7098c3c741b9834606d60da81b9052914be2978a108f97095c09a819a8f9323ec50847c7805a05e431047c59206241414841df83be04d40f847c3919e0f0450747c1842a087c31a47b1941e232427947ad8d921e6c3c847a58daa1e223c3cdf51c0d0e766f48dc507391afe6cf8db08d6b35d46c746b39aea3622358cd4f1ac90b461688d388d5f349469c45839a4a34fa2c0c5830b011a5e6428c988d2b321464f45bf8b7e31ba347cc5918dd1a3662c8c7486c70d8c625417582ea309a345cc0f184d1a260ba8c208d0f303c6104597872a1ad46d9439586a61acc6d04353861a1ac46c5430d861a1abc6bb430d861a1a5c6b3430d861a1a3c6a8430d85a2165c69d42d185a20c341a9839519d90b461688d26861b1a14186868d19611a1633e868b193519f62e58689190d172e2df868718e116fe2df868518b516fe1b1867d189915265348525141a147c2a4436386960d8c61b434b82ea0d2c6114175868205d460840278532012c013459b8e3607242cd457b8daa1edc3c444478da623fc14f86a90d2a111a23ac29f120a1d0423a44bb8f8a16fa1e6c9f10b950ade15b86be85930adc5cf82c909762ed21a0c2b706820f345d0446f88de15ea35bc6b70af51aee23786ba8ee31adc35d476f9c26388a3b6ce111c451dae7098e208ed3384471047679bde38023b2cdef1bfd1d8e6de83c88ec3365c6d647359b2a36b238acd971b551bc66ca8daa8ddf35b46c146e19a8a356a36ecd471ab91b6e1bf8d30859f329416746d9994e0b3a368cc7d19211b1e63d8c908d8b31f464946c398a63192005c00b18851b060058c408d7f2e7c1a042b78d7e0adc5bc46bf96ea2e2a166ce7505990e1e73982cc86c339d473c43499ce639e2162c2c518550bee1628c2880170b140058c2c858f0bec60942c58d7e0d241c38361058e0b145ee46bf85f6305a35ec2fb18290b3673b82cc887f39a421f457b9cb215ea35dce570af5173e72a85ce8d73394c2e7446f9c5e11ba35bce2d08dd161671585848aff38a42c245719c4e15c21e4cdcb07910f1e6e483c688c3371c230857f1ba511862308dde8d6b3674359cd870d6335cc357cd630d2f3534347cd370b2f0b44691437f99ea0dfa1b7ccf306dd0d5667783548b0333ac1a942d1872a165c2c08ce905a233f22c0c5811a15165e68a8d16859f32e41674343996e0d0a18dccb30635160e657830c872b1a341ca8583195a165c65f45838b063332346cc970d17320c344cc6d0d0f315c342cc490cfb30cc1b1cc1f069705d4606434197660b220bac4bb02ea0d8c1a58bd517620d020bac175180112ee5ce83cd96ea2e1a15dcb0d05750c8e58582ba859b0f3416683231d050b361668e8a879b0f3425d83231d0112ee1668e8888df11bc72184bb1c7111be2378e4c8b0b161472084bb1c6d16162378e4a8ae315c471f84bb1c6915c62378e4887930f242bf8dd6879311846f143c7878e15fc6ea43c788c237821cec39d0afe37421cec4611bb90dfe1bf839d05a234121cec5811a250dfe68a8d1e86df0dbc1bf82d11a050dfe2c08d1086df345468e435586aa0dbc1688d0086df160468743559a2a346a1a9c35306aa0b4467f43558b0234321a9cd151a310b3e16783530b2e331a1a9c58319a90d0e1e483430b2e33121a1c58319a50c6e1e3831b0b2e330a18dc58319a10c361ce830d0b2e3302186c583199d0bee17d837f058e2f641aa42fb82ea3012164c2c906de0d4c1a18bd6859305d460142bb863615c4164830d05760bec2c2467b9426240450846779c76133471e46759b86370433a8dc10782370a33ac8cf141d0f6647883d914151346447888b09a20fc226ec4dd141914ce14e809d0a65156e386855a80fb0a74042807c8ce71edc3c445e7853a02dc04e807c8a7f08ac09d853f0a7511ce14f84728a970a7429944e58a96285a26cca0d0292139226bc95312aa136426b4515853a179a226c44d1415108614e842085ab1cc416a45118c862a5c324419f833a294c0cf40ff942e145453d851081f703ec07f40b5854202d2338c515142d14362868a168a2f145c50b466f8ede2832330c76d1419197e3b48a0c8cbb001c3e6437186e2283a32dc0010fb11966154898c8caf24ac5084655928e284a329c94f142519464a48a128c9b))) (q (q (ReplayFast.packedGroup 6 0x27fe09682bd142615d44c3861e93fb014422c49f78f8622e24eec9dd14210d6650986531542194203dc1350ad601ec5078831119a22f44fb873b141a266c4cf835909fe14140b8812d057a051450985750ca20f544c387f10a5127ee02280fa93f328444db88fb13b904c60988a0c93ef01ec5088a0f136e20c450988fb13ae26b24d2c79d0bf619021acc9a50ad601ec2738505026a284c5078831119a22f445c89f70e6610e44fc814d04b61e341ac49f7941e20c446689f713f2096c2ee49f9941e07c450889b71126025431349f78f3a17721abc4af06ad27d6001829486b3265c3c287af1422254c4aa8359122e18541fd49f394260c1418484cd0fe218d24f8c529117927be39989bd1359269603d89a51421277632b8a9f0c2d269650787e106b3283c4db883106b10e0e39d89d913590d66507889311310d5e01c819a826304c411584ce80f7277424783590ac2159c27384ff09e2141403d84af06b215ac2738505006a0a7c4d283570e8617721abc83d0b420c541ab407b80f626942ee40a58fde196a03dc7330e7601ec506829507060df425f8a21014a08a403881f293bb12bc27f89dc93db28341128a47044127ae0288a0a80f704c4096807b03e5278e09a825703e127760b8861e93ab234c45c49a5826a096c4d281f093a70efc41c435785da0d5c177458b8e661e6c2ee425f84be07c2052c7330e7628342c58229014a07d24e6c9a108361b3c3c549c98d92107a4e1c033052926ee402865a934b28444dc8733107a26d44d688fb14250d66257856b09fe14141ac829f134a02540b88135142204b44da89bb057a20f42d085d50bc621e44e18498884b16dc21249c3899a18d24dfc7b30f4926ee47d8a12936b275c50949a991f6269e4eb89ac8087096c02147ad8f661eb2021c135008526963a189a10b410d6627384ff09e214141ac835d05e60134065829512772694399873b141a04c4115814503ee04b436b893b04b61e324d2c171025e04b403d85dd0f3a1ea40fb49a385260a220e8c9d90c2107266178c310392074414a454f8cca153a04cc19b013206724cec1f1014207d2085c29b05e50426084810b1441266650b899d08022664295499d942e14b4338851703ba0f8a4ccc3e30f9d24ee3dd87b3044924862968370871b1f0c1ec838d1181226650789210c590c8e50883231c1e1dbc4af88988ec70c8c44c46b786461ada33ac6750ec50e7649d8675073915c6191857088c319d423046bd8cee1af22c0c8a30b010d5645183548cfb19dc15d867d193d0dbe451836e8db7228c36d42fb8cee0bea163c677058d05d615d867702e90b1633b82c4861b0aec4518677061a3622168c2bb0cee228c16845bf8cee0aec2df45cb8cee0aec2e543538576228c33b83528d130aec33b86888d0b19dc15d868493270aec33b867d19310d8e33b82bb06c50d2e33b82bb06950d0633b82bb06810ac633b82bb05611b0e00586c28ee30c8c3b8446f864611ba35dc3230d75161619185848aff0c8c2bf476792761d9a3b2c93b0ec90f1e33a83c6879319d46df83c8932324ec6f5498d927637b2470c8e10c29010e0cd80430341262e2418c8c8f07282c09985c30aa11e063c18781052d262639b87390f66284c35687c105221ff40a58326930325441f08a2092ff18b4558862692fb282c05d80fc82f32854265817908e1248e466892292e331fc1268c8092df285c39d89db0c2125b650689d90d5a19ba4b4cbaf0cda2eb24b3c73b094e1ed4551878892cb23ec3eb861892c722444b0c1671105257e70e8e1f09aa3814704495d919a22e24a8c3110626288216fc2df06da025427940938122024c279494f900e252e46488b8928f2854257816f0c3d2516045822d03f1250e2e48d56928317246a9493f887e1ae422b8938927b197c55385928d83256c509400b8cee1b0400581bd1839002e17d800a9277379433d8de68cef2f440a18bd2864719dc50a42bb864600f415d49399cf60b323f1c7e3141d24de30485e2926b17143f949338ba6302a020c04100521882498ca0b0c121782497c5c5057d09a61348574925b0ec41d2492b809624a2136c26d046e221a494c02b0c41249e2f281530bbd249650782df124717ec2794921952e11e2301ca0b0cca180c2f248df92fa28421e0c3c111be283a48fc02f0c4109a61348634863b0c7414a491d8e1a0a5a164cc7f0ef6320215bcd8d1b450ac615b82b10591244e6a989119a5234f2487ce1512e2385a0decc2f037a30c20c9c1931419134626882a7144524361f8847d080e1fb4302829692171a8c2ba820b0e11242644886051105241e6fb8e08920b1fb414b490186920e1a0aac3270d5a055247ccc2f0e4630c247bcc5518b923d650686a10e12081c22d48f3941a1a8433782070e1123c60b4829691d731fc3be8c8091cb11e40c184f291bb026c05a48d9985e1c6c618466193ae284a0c9c6071106064c330416b910e05ac43e415582aa1c2246bc7e90d3625642ff48c58c3a0a42453cd911b4d01fe03f8622914b369c6dc48a399ca0a8c67342b5856a0a2a450ce0d1c39226e161829491331dc42bf843f0d720d2422b83868eef1ddc14b488598ba31ca3e9c7d3142917e6505860f1106104421785e48b5317e4435420d8b520afa0f4c20d03d219ba440c5e1153615f2233ca0f07e6) (ReplayFast.packedGroup 6 0xf6447484d31415112e1ea844a906f08bc1148a2080c3026c03044d3941a09ac26944d9802e004452044d380a220dc26c84d294770c2c51d83068a4f35242938d4a954f1aac30e4aa3942e211c308498d9956096c65442c5931a0b145328c24858b0b1461e4a65985e30c45328c1c954317fc56284ee953f256450787d70bee0fca54bc15b052d2a562aa89b706e92a4e048825703e2299e53381ee952313342ba43b78c1e249a1d5c3a5076e0eac5104a8f8f661b5c3c44a8d900e0832545ca1707c621c2544c17312551866508865715661862543c05107a60c0a05ac5ef0bc5019614a84db011e0176032806d00ba02d2541cd7d1c3a36447068da714ba03724f0cc0b0d1630e461d81bd183a1a1a44aca0f119e189a27fc2b909fd171e4f080088883225422040538b8e014c5054a81807a0afa53fc09103e129b63f38898948b0fc414b87ed110d1b461d98a2086ef283c1bb8a4506f11b1636886c518fe320463b8c6b14da31a24c8c8c91062230a3b3c64302fe19023b2cb9916e60ac233ac6750ecd0f261e4876686ab0f243b2431b86360d5217dc2fb187926361628c3e8ecf26343b34597931a37f21cec4611b3e36da1bfc39d11460aec33b859686df0dbc451837f1a65261e1b78d2e929b0dbc696446188c226421e3cdbb078d25262668a148fe3284c4a68949130e1fc41814a5582562952520c3f51481237601088dc92cb2594508490b9216284a4f7c83113dd29a646d8a6894fb1edc3c9493593ae284a365c6cb12691e0e0958782925702e449545f18e6217c42f143eb87d628420b6c04902d9219e41f886692ff25fc507468b8d7a1a2a210c60d0841292646688bc81fb282c04d80fc8e5b1cb4524493d927a283253cc9d70bf929de4ed85f294eb1ccc2f64a738f661ff43ca4a6f942e14ac2874a698bf61fa44e5886a904b1ecc39d882494c30a641484a5d9b720f1a52dc3e9052208544434a5594aa284252cc82d0c16101a52bc4b9055d16e62db85b905d529563eb869b0cad294650989570fda1942527c269052d29364a882f28a2b17bc28a4a4b82b6054c3854a498be2269a523c3d307490f6e46683da86c719d43b2416d817205b4494434b86960d8c24281bd1839290e257895105ad28ce51985b5141d290642083e3141e23a4080c8cd1179018650580fd1476040202ec05d00c207d2517cda30af326446da84608aef008400c878d0f161eec55684dd01362832031c7a11459017e45b88b90aee15e4031805e92d728dc3c448378042006450684db013620da2d1c96b1c2d017e02f8a2f0b46283251fc1110cda282a036c06b00de07d2032c06500da07d251ec645151e191a48ec7111239168e010801909b602d404d85a2946f1ce439b829080c701bc0318a3680bf01b402f8a3783ea096c5144a358042007c00c84db11b928ce6cc838b1b35257e5d78bad022225a45054939942237c46fb8e0f0ede1dc421f893908ae1ae44af857e9463271430a4a2f84b628b63c68aad0f1528ae6c888a5914a0f1a35fc6bf0739289650a84af144928a63c6878b0f762ab41114a2793aa12d640384b4944b1b5c30f41a3834628e40d04a07941a31a42de89bd98e63222491c9bd124528164918a0e91bb0fb446e44db8456136a4ffc3330a5a1462027c04f0f6e1c0a350c70d0d421c22219c4331419270e41d883f0521269e41f860d0bc51656647859518d231ca254c8c91062253c25482909343284c47d87d70ae9252e41e88e90ba9113e2278a0a89cb275c272493b87b220f42ea48619062252a3d4c29305e91e0636585ab057d173616488eb052d14a641884ff919a22e21abcc7f0f02320216bc2ef14e20bb20e7c403134d072e0e581cf14410a1605b80b90511060e2ce85cd0529059e3e188bc81bb26346fd407b82e20d5a021c79f12ee185201dc4a91172201c21c4037806e04d402181350ad600dc14f84e709fe14143a1899f0e66266c4cb89a10262168401d84af07aa0bcc27c85291385010e0b880430bb901d6048852080871ea43d083568077038406e81f0806f04d427f84e70ad627fc281850509e201ec14289a11422266c512893b05ae140c28284f109fe15ac03d84e713fe2894142899b132e26842948a11052a000c5028037012a0a8c0c185f7139a226201bc529052a000c50284af02e20a7c3a185a1025a187c03a82bd07aa04dc294829500060a8c2408037119a0fc44354037941e29c401b87a1008500de27c8037007619244f9816703220f6444142d782e20a7c3a185a107aa04b415e8a1312b612bc17982ef0f8622f41ec89f300760a5416b83010c3d14a615180b10536031c5078899119a22f429484cd091e21b4430812c940b1f5c50949cd94e20dd24cac5f7052d0a165088a25053e265414287c3119a0de4507893b139a2812142c5dd132a28943cc87a7140e20f41424a07853e1e9420d89b5135927363d08a07139a26b24cac9951366289c4db8a0f0f860de449d8a050f421772513c8bd0bba1e6447388e308aa284a142c8bd050a284c471845493ff27fc512ca1111f6284a50fc091012a1ec250ec1430bfd286e39d8a1993b626b2504c4cd1426275c32949ff89fe14140b88135136a27fa503c99b0bb927fe25789fe940b05c4257829b052a010c2ee41318e661cec0984a038f8627c2500c7b50b25)) (q (ReplayFast.packedGroup 6 0x25a4168498d960e2ba2191cb0d06450c765868b0b06390d2e5838b7306950aee5858b0716e60aea1a1cb0b16e62c1c1a142cf96162c341674939961a24e23b1cb0d0ec51ac658586b08cfb2dcc583867c8ddf2c2c37744639616118a0bacb7302e90c365858b73160e26341864b3396e62c1c16845bf96e62c1c2df45cb96e62c1c2e5435396162c1c5b9898d06a51a265b986888d0b2dcc583868493272dcc583899285632dcc1584485960e1212361cb070d85002e583800b18a6319a21fcb0d087d115e586845696632c2c6b44b2f960e3142596cb07189d16ee5858d6a878316ec1e082f28b77236c2dd86409657236c4344b298bf61e7458f81570c812c7e3ce85d7163e1442593c03f0c412c9650b851714d6143a576c2ff01f512ce2598ab687830f045764b2394261a8c4ac8ab696432c741fa4a4d8da229323bbc1db0bb91dd63ba8776963f00f41e082ea963b00bc061802696370ed441c493f961a1aec49f4b19890631a20d1c13b0346028e05181f6962f283c50887e9162e0a4415c815f0fc92c5e0d781b709dd001e0038a20962b0a8c2c74b13991631543474abd957a2c464db8091141d09161228a208d2b1a5418d4a75942e26e453a4aa38be62b1c5514b0f8fd22b52097c12f02592c365098e6313ce3992585cd5f108235823bccc790b2908f63bc823d14190936126824905292c265078827119a189a583cc4503b6311a4c5ca15095e1f4a39eca0d18d631dc4c541db8e7a076c5064b058cf61fea581c03505d92c0625f883695ff1edc3c64afd806a0c5416b4afb806a13e257cc8b5115a11e257bc0dd1c192bd601e82ea95e70fdc23c47f982e61fe2578ca131422255c3f6835884e314fc1384aef8d2e1602576c03d0c812bae4a88a21097e0c2a138c4db052a023c0fc423f847e09c41ac4ae996e607244af834a95cf31fc11c8c8095cb31542418c5d1379251612b894484e7284c3f6835904e611f2571c2911386196a570c4db044d0d065b9834095bf317c6398ab295bb354c18d891095b725346a04557941e236c2fd8556937720ec4dd43df89620f7a56cc7b9130a002256bc72f0e620a42121c3d5048625421a0c341056225a45cd4ad5941e232423c4ad38f421e32365c8070d952b46257849682430424090857c956f114455b85749557050c27741818302146a541c17302e20fd2431ca0d0f7e218a1f0c113065a0f82491c6470c8a28f401e825b03351b461d486d091471e742ee46778e661772230c31b191232721cacaab0c210dfe466837e86f3248c507406b86e201ac1bc437f8bf621aa15dc98d08c219dc45182bb072a36da18dc98d06350d0e4c6837e859f26343628c79059e323436d8ca10dc20d0c231894d0de235041b18d570ed235ac54187628b0326342c04acf931a0d0a36cc98d0db12b364c682ce85a326341684aab955617f2565c8d311851dbe2aa85fc8647380c50985971c1a0c8c3b78df70ec637cc26a8e1c8a47148c1574ac58da619ca25bc807096d286641e8a189587350c4a14abf942e20f430848f7991a16542de88f6957b15544dc81f0956b17144004a9d87f21952480c5ff158a240247aca0d11ea2a744794727985e1c9c6184ab389063222558ca15095e1fea557c525055d17fe428884f0bfd2406428884f09dd1eb65098635158a19523d1c7290f591e5e47484d2863b26347018a130d1a322464e831b1a5234f46a98d691af236346d185790b2e38343b7868f0d2e160435786b10d661afc6fc8e0906391c2e3df86ad0ee50c7670f857f08de10fc48084570b9e15c470c8e1b09aa37cc3c342b39a92352c159831c8a5326dc4d444f78e161c2402984cd0605134e1488807117d0c9612d864084171e5c3d18a22815f20dc19240778f86232441c405f89a62854276850b0a06005c00883f510820cdc50780a9015e000402f805300ee233427b8a11136e12bc263849b0ff60bfc5098a41117a275c47d89a90a52253c0a382ef030a06240f880950c4e191c320886d06b218ac3c2862707ce0fbc0c8820b152d26564ca8a0e955b1c3c38983fa93df001414b44f794220cdc5078a1313ae23ec4f7407780ee284a112c08b01c501de02f8a150a06005c00883f510820cdc50780a9015e00042578a11093626dc17f8a41129e163a02fc4f709da142c420833700be08945098077142223ec50789b7070501de506822b142223ec4eb8077141e27bc267422580be2854276850b0a06005c00883f510820cdc50780af0002233450989d7095e131c45c8a35141a28444db88fb148227bc0a3813b045602b203bca11054a028403b8a1313ae283c11288fb141e26dc1c1440787e229143038406844b08944f682210f76282c04f88e9124e2432056c1f703e6096c04a864080bf02b402f83d506120f6400b801107ea210419b8a0f119a22f2536c60b0bbd290621c89a887e7283c1f985f7148926564ca83f280bf017c5084a358e762a3a4a4c08b14692416507888d14d91366482865280bf005c00883f5066e283c4db84d3142a13dc276850b0a06210405780011482283455784390e661b54257849b1292017c0a58aad09b2282a557c841066e283c4db89a914252ab6506822d13da15dc15e87850e01290639d89a91425134e056801700220fd419b8a0f1082142c27b8a11136e284c47d838307b6) (ReplayFast.packedGroup 6 0x1b0470b4acd985e2d5461849399af224e236cc69b0c490dbe36c836e8ddf2b341b746db8db21b6a21fcacd0db50d8621f8360869310fc1a445bb8b761bba596c5bb1afd2cae2dd8d7c85f70bec59742c5858a2cba567cca3159d2c4e61d8b2c948320f4520453984b614e256fcb5b141d2ad65ba8a1695472a8c50b49eb87b223a44f58304920324045084a558daa2ad249dc13714a923761e9893a8a5f007c46e413183b604c225cc67b0a5d0ece25c83b2956f02e45bd49fb9656283a450c80710011aae55b8a1288e71cdc47f86ab08e50bde02982f68b7f2b7c58945818b7e160239cca0d0e7218343d984328a2f282c08389fa8603369c6d188a083c7282c1e980bb142e07940f18a6b07ea0a2428b88c9051615542338301055a0a945b64c03813a0a22600c5c30af92ffe2968a9297fb078404281f0841b17041064bfb810a179a07bc5d901ed0b4e022811505a52806506860f1401069e508869f14260a5c3eb82d9034e2ada34fca1312b21a7c55b4bf989ae0a9c22a4bf79b4e36146c8487b942237c426a80dd0ed2383443d4bf585122fce156828a97e302242994bd58e2a364c5ea4bef8182020604b808097db2884128853e9327264c2c049399b4e363449c4beb9a82355a5c0c7a70f32115249fc3631b4e2e0243dc4d517be3874728893e90f321e443d493d941a27943d9893c8f2b1ecc3948794919f277c0044157919e0eb40ab4be9877a2f9e296836707722f9641b8ba497c71ecc394878887830f0417748a59b26229243dc87b0ca52f861f887d70bee21aa194c32909b52f7626d8ba48fcf36146c64157934a175c0ab8bdc8967284c28d87e70bde12ca326c3f10fae193414b4bdf887214a25eec9cb16b12f6e0a181f09697282c0998b4a8cfb272c482431b8cfa0c6a5ecc6a9149d1a9647388e30f4e1e6422a8a108c07282c3078a1313ca180c2f289270fae2adc32986a50fda153a5a2c53f0a5a01922f0c7e916462d122a8ca0b0a9e17842a84bd78de236445eac3631b4e29743b1ce03142628446f884d50ec52f4e5918bd187e229a25e7c8910c612dc6242868c948b04dc5b8491793960dfa34bc60710f229122dfc5bf09061a5a48ac5c50e011f9e48a89168c9b1fb43f3864c927b1ab449e49e193c22cb2598cd5516612f363da856281bf1ecc3c440d781be035c5104bcb8aaa13ca08ccbaf022a2eb208bcbad022e04625d8c15b02a61c0a5aecbb10b0108e663f8c8104722d725e4cb851816282c5cc896906952f1e17c8a38978b00bc1774ab3956628325e1c7b50f112f062cb8e0c977f0bac01e864097632e8434b431d890a0c724c6cb8518162ec4242800513192ef66908d350b922dca5b3cb670c812eee69e8b6e97732c4c2418c88976f141427381f08ecb1d941a0892b17092ed66508ace8ac71ca43ce878e8767158c1d98aae976730e459645cd91f217325d8cb85181612141a588d90add2eae187810a927329746d180dd0af224e22cdc59b18612dbe6a98b3085b70b6c3eb49f796de27dc1754329865220da5d4c1dd03c20a225d3c3bb14712e960f98a5303e92e8e2428c5e9743121434745cf9626322424289710391115e2e78456973f34ac69e4add993a2b745984b9d8d1e2bba5cbcd53166235e2477c8ef16612d6e4db8b5a972b170c3814b938fae11425c8cb4d000a17325c7cc2f186207241508b549627317c58948f191e2284a5c6c31b18be3274589cc69140e31cc5894b8b9b1a28ba5c4cc9d06352e1e2428c5f18e502060408622970700d418a82ee970329743b480dd1c1a387449fc57f127d046608c8a20955f09645574b7f8ebe00bc5bec39305d5244e4898b3094730bcc51c82f08d0b1a142c04a4f9216293a450c355078e1d8e3b480dd11421d8a48bc91708f11f1e70a86c11c2d012602480b90f8d2dee016802696f309741e28aae951b17045464b77852217c630585f088bf1edc2c88aa90f190c8622f832096672ccc2e486b096eb150428f867096e71abc35847db8fb6029211bc265046e11e25b8c12907e218142324b6f876a0baa26cc7d709b12db61f680fa847b31fc11e8c8080131ee40044b6b81360a52353c5b10cce14422e8c6a70c390b7616e82970b8617425a4c22d169111f63f6847c96d32b5c45140b58e7202d21a6c34d06ca2c9230bc4d70c2d250660e894096cf055c32249139a6a34842e4891296cb233432040b58c1a02d25b1c25b0f252506344894096c30fc42fb851a96bf057c14845858b0a24fa595c5fb16552d7611e829491e707740964529905614a2478c8f30ae609a4478859292831214499834a91df34d46958d3d128105164778008825f05140974b5b8fd213ca5accb2316af24144ca4b558e361c8c14b4b5384b61e840d14b518f4e135a5a7c1590b4e1e143204b4d98fe09346404b4b8a9e1e0c2e185e1953617825a4c09b044d04b609a812c82b32d1c323815102b21c125a3c15302b61c12438ca17066621c25a2c3f110d52d0e4858296964f00a45934b4185fe03e259fc5ad0c812cf61328450967710c41454b39856a0a2259bc72303392cd63f08a04961b055414b475f805e188417f82ee8ebb1d7c3ae863481a3034441c46b98d72115a583c8cd104e2c1a585c4c912a12c1e47488be9493209c4748a4895d3096c3c542d1960e2dcc5c28a0b1732)))) (q (q (ReplayFast.packedGroup 6 0x1ff217bca130d5a27943e08a510f662c8c193815502960a5c404880b079a291417b42b798160b1c162800b18aa31843628d2100ee285464a843f1a6a172437084af092a262c15b8c0f141a120c6358c77191a2ed44a68d411aae16ec26484bf099a284c47d89d70b6a26dc60e8c2509aa380c7128af1063a2c6c4568b8506821a1c5898ae5171234a469e8b6f165a1c5460a8d6f049e35e45668d931be212146d383550d1e1da45778bbd0d6a368c1e380dd1c1a38742bf846f06920e1c22b85711c3238246fb839d1b0a1aca60acb8303b20eb451c82eb061e304e0c48b44863b284c47d89b713ae2bc45068c6b164632546c2830d9b5e302c16382c50016315463086c51a4210fc69a85c90dc2120c63b8c8d176a25346a08d570b7607642da8c251426135470184af0de20c744e98b850ade29241a08b9b0d0e0d2c589868f15ca2bbc5c48bbd1a5234f45b78b2d1b22369c52e83c90ed20c3412c8c10863b302c6908d350b9216d416382c518c231dc6468bb5129a35046ab8d6f165636446d3800b0d8a10fc37085bb0de236bc52e83c9184a23345248b57173623e41588bb30d0e0c72608c3bd0a450c7662e831c981f284c4db8c06856f01dc50a898b183a3254257849502e615143fd8e25099a16d46068a0d18d607645458d851ade34842418c0b058e0b1462a8c6118ee32345da894d03b22ad47288c2500161b1421f84af1a6a12fc26485c91a821b846ab846316561bc46c88da7181e36bc58d83b3170a29341a081cd0d0e2ecc2428df115ca1a3c1aa8b8915de1d8c6948583177a0f1c5b78d7b056d303e2e48d210906302c16382c518aa318463b8c8d176a253469a8d411aae2cac6c88da700161b1421f86e108c61bc452e83c90ec5303650987b3064e1ab44f2815502961f0438489891012202c1e682f70c1e1c2c10388e9080d28664db8a189813282c5098b2311d21aac5a588770fad180e50588e90c05298653083f4940f281c5c44be78e2e1c645114b5b95de0b244b88b5b175e2eb42b78115000a2d325dcc79d14f92e3e158868696f718143314b6d9a822bb66ab8b2a929f36143594445866611122e7cbb90b9e322424280050b990f1629283c514ad19d6296809103e9138628f810886ff0fd41d24301845e08a452640eb9b261ad418040d385fa2bb203bca1106fe01dc3998529142501de50a856b0cea0dfc06980770d7e284a069c675142a15ac03b8b7b141a1584240848f01d620e42c783bb01a6090c27046bf807614a233ac37f0cea1ccc4514675942a15ac509837f119a19d401d85288ceb285464a8c0b170a0d04345856b099630743438b1316f631ac5068ae5171234d416382c518c61cf45da89871a82250c2e48d211a5234f45b78b2d00161b141b786dd0b76120c62a8a1309aa0dfc47d8e03097e233445e85051c4a36bc2b084cd01d616d447489d716461c545cd8af1131a15bc3478aef177a35ec6c98da714ba19d43b48d85061b172460583410d161a1c5898ae5171234846948d3d16de35ec2418c551b1a368c2bc85971c1a38742bf846f06c20b3422b85711c3238246fc86bf0d660c346b78b8f17ce0c3c51c487b900a1f6a1bfcb6d06fe2dec6358a0d142a3254712856b0ac2120407589d5129e201425f84cb183a2da42418c0b058e0b1462a8c6118ee323400586c7176a0dbc61289d5100a253c46488bd1a6a380c5098daf0b6a23a45cd8d8505621a1c5898ae51712261c6a086dd128616ec37885b503b2095c01c8df106c621ec52e8da71b222cac6b783bf012214b417a824303e92db650a856b06fe2dec6358a0d192a389460582c7058a002c5c289d5068234d44a788050d16132c60e8b690d0e3154589848318c21cf457286c7176a2e241b789871a821b744a185bb192a253c4ea880516d2302c5c283410d162c4c5728b890906315446488bd1a6a284c7018daf0b6a23a45cd898d0d1e2bbc6958d3d1b0a1bc440285c916de2cb42da8d911b4e297433a887a86ff0dfc5b689cb142a2dec240858f141a15ac17e82ff13a620e403b80d101b2228c2fd80fb0e62167c3fe845e96db03ac50a85610902163c0698b7b141a20e41dd856b00ee123c5b684e18b1e00e412b8099141a076406980eb07aa022c45e81f509c223a4505809b0a910dfe50984d51c062dec50a8e250ad613342408c0b170a23341a088b9117a132c60e86871812272c451879d0bf6111c59489a50bae1cc41e081470fb20a4418b87e106fe0644591864c9813172469a8d2118160b1c162800b170a0d043458b1318c61b1439e86db0dc232545da894d1a82355c2dd856b18d628346d78c5515ca2e246948d3d16de2cb42418e510b6a23a438a8b9b131a1a3c5778bbd1af6364c6d38a5d0cea1da43b88361059a1ae42bf8e1d1c1a165c2bc8da31b0a3632603c8fb07052dee5bd8a108e5b284c4f2872d0f820a42602c04500d12dee50a84cd09962dea5d3cc5518ba1a345dc4b7b94261ab42b589e50f5a1fbc5baca1313ca1ecc46680b50ffa22e44c487889633364c6d341cd985e07346184ad598aa172c5778b1913252a664648ad5153218c25b6c243174e20da4cac14b146d0cb61338329838a09f2121c837065a0ca2120c24304822542127c13702522652122cc7f1902093c1224b5b98162bbc4c988eb0b37166c6174b2f9c2a) (q (ReplayFast.packedGroup 6 0x1c545b783631af222943b146978e721f622dfc4af092912ee69a8daf1c4a26dc4298e511ade32545da8d850dde16d4448888d159a12145d38b89130e350436e894308c62cac3788d911b4e29741e48762869b284c402880714822c941674323895e125218ec7390fb20b3a186ca13100a201c2f782910d5221746b787d90bee32544db8d9b18aa34d46d78b23059e1aac293848312ae1b846c28b75159a118c63584850de22b943478b8915de261c695830195862cac19142cf942620145068739096e1ecc35689e50ffa0b3a110c6a30f59055e04c829481a71f8405240d181a600e40688a15095e27da069c221142a034c25788cd134a00f417580d1099a19ec466815711710bde1aa8da317610b8e4db8382856f2e043f84221942a034c509848d0cf6233406884af099a12fc26482b7136e142427a83831172230c50683b316fe0c04295829d0b4a088415e8a1313ae239c47186ab0f5a2e043f787fd14510b3e0aa88f0856f16d47288c5518162e141a0868b142a132c60e86871626317406984af1706172469a82c7058a318450984d51be2380c246867b1c4a348403b800b1b0a0adc6c285b51ca234d42e48d2118160b1c162800b18aa31843628b8506821a2c50a84cb183a1a1c5898c5d18f2165436d86e101a637c433d8e2500ee0a7406a831d1ade118c37882cf11d22e6c4c68ba7159e25346a08d57165636446d383550ec60f1c6d18d8d192a2b746bc42cf942a133433d84cb1646088c64a880a856f14ac0178b7f05de36bc1878b4d192a202c16780b51ade0c7406a4223942627943d986ad080e04fe3d681550fde1ff206ac4cd09962c8c50988cd141a27943d986ad15221eb43f787fd02aa0c9c4788407149e28dc35285f7027e1902069c8cd18162e141a0868b142a38942578d21099a01dc16382c50016262c3fd8c95183a1a1c5898c630d8a10fc06a89cb0bf61e7458f89a516520fcc1e0830d007a2834635873d05d60bdc5da88951ade28141f3894d03221f845668297090a0a942df8b891a52350c56186dd0b762cac1a683d5146628fc38a80d306462df46d740d5942601dc50a898b095e1fec26680d503b6076450687b313ca1ab40aa88f505c610ca06aca1500ee12bc24a81730a8a0adc0008d35192a348460582c7058a002c5c283410d16262c60e86871626318c362843f0b921b8462a8c5d18f216545da894d1a82355c2dd84c9097e284c3fd88cd01a2389426682231506038406a828b146a23ec52082f9141a2c8c1778c1516ae1704540434d8f3a1edc53e81bf0b8a2b5a171c6970f590ade69a8077142a32546908c0b058e0b140058b8506821a2c4c58c1d0d0e2c4c63186c5087e17243708c5518ba31e42ca8bb5129a35046ab85bb095e132425f8a13092a05cc3fd8545119a034471284cd051207841118a8301c2035451a88fb118614a45068b2311d230542d28b57141617642a5809509e62d3c3f08a4081ab0ecc2e48d351a42394454584530a1e35bc06a8b2b149a37c40e68485174e2e246948d3d16de35e46c98761056e36146c642b79b520d543b183c70b6a368a111c8cd117103862aa89b70a1d03661a4838681a30d3450a82b7091a088c4e584af0bf6233417180391072274c2c780d101b2038450283e7033a02643f08a13091a12bc26684cb0ebe034c1ea852b0f6e0a84223829d16aa0a443fe870485c7233411185fb142a0adc509867b095e2694594803d028e0b8c25d880d0e591c160a587048e5b272c40487e110d624ec1f8434d844628545098447141a284c35684cd0e7227943e087fd09960d3233ec05312510ade11182b70e6614a450943f38e661e742ee43239ca234d42e48d3d16de35e46c98da714ba0f2419185791b4636146c6434d94261ecc356832702961cb2186c7290f661e4a17bc4af13a60d345df42b780ee285415b8c0b058e13342a284af092a05cc0ec87fb131630346c28a8b1ca2307461282231c4a34d42e485b51ade3254690848318160b1c162800b18d61b1c21f86e108c61bc44e585fb0f3a2334502867d049e1f845668bb318c61cf45da894d1a82355c5958d911b4e37c41aa876314ba36bc58d8641028e2da215bca1500ee088c4c58a0d0f661ca425787fb099a23d4509893d02aa1ab44f28607052e1fb43d64223942a132c50a84cd056e19ec17b8be900ee303c6358c95099212fc5918c1d1c4a361418684bf09920ecc266867b08022fa4257830116362c8c50989d70a0e13d428489b7091a0ffc5bf88b3115a14a429587431832284c2ec89ed013a15b429982bd04460fcc04a87c10f76305a60cca0b0f6e2d2c486430d9426275c4db8af10619305e3fe8158981f26dc1c18a1297d326dc509838314192ec61e3876294a32ec428842f7942a133415b84cb05ee3254405c5b50b9234d46908c0b058e0b140058c5518c21b14506848318d631dc64686db0dc201dc50a831d1ade118c2658c1d079a25346a08d5716561c546128e511be238944058d851b21202e6d383550ec629741e38daf1b462c6c5c283410d0e2c4c5728b891a5234f45b78d791b0a36321e6ca0d0906302c16382c518aa31846358c77191a32545da431d83b212bc5c184c9097e2fa418e8a3905d62abc1288b0b005e15044cc431d83b22d141878be902150bde509867b0d5a27943e082f7016a) (ReplayFast.packedGroup 6 0x132416a840107fe19ec50981d91646086c199852d06ce0e9c50587b711d22d2c2f0887709b1086e33d8b230b6a37c420083ff1a6a284c26a8e030906076460582c7058a30746128b8506821a1c5898c6318aa317463c859500161b1471288c90fd235bc1e68527047e23e42428ba7159e0dbc37084631b0a086c19186f118d63944110821709d6141c56f8d2b0966261c04a8ac31af22cb45d28d931b1a08a41178da71b460d541e3876901ba383470e857f08de0d241c384570ae238647048df7073a1acc35883b30da220dc1e583a50bb2325416843239a6a2c8c2938c0b058e0b1460e8c25170a0d043438b1318c6317463c859500161b14567836f0dc2118c2da8df11b0a086c3788c6b0442085c69584b3130e0c8a16aca1303b223243f48695066614b443880e113ae26a447d82d50e862bc4591834d052e0b3c3fe8a8d14811a5650988c90d2a26dc4d488fb16b212bc3fd8a8d10f610e234ac8c918160b1c60e8c25170a0d043438b1318aa389407b8c6b15ca1a5454184af09291a5660582c7058a307461283410d0e2c4c6318c5d18f2165400586c5159e0dbc7288d6f0b6a361469a848303b21fa407088e5120a37c456684850d1e1a544c38d410dba250c2318b2b0de236446d383550ec60f1c6d18d8d1af212cc64a8aee8d0b284c3eb86a90ebd099613282968bc3275c1fc8444874f17645234367875e0d9c1d38be48b7f1ff4546829086472b0c6bc8b2d1b260bde6c68da705ed08fe3f488c9079a2c8c5098b590fae0a5c32687e30d561fb411f85ef07f21aa44dd8a61103108862418c1d18160d0434388f9090a1a3c64a8aee84372c8c50987b30d5a02d411186ab11c6239c3eb8b810b66294210bcc95171103de50988c90f661ab405a89e50f5a1fbc3fe870102aa0884029814b14aa12bc50584c707a605c45418453056a085c10d80f684431f6451b82910d562d6448d861c81ab28340d38a15099a01dc509831d044212ec33d8a130e720352110c323142a069c06884cd00ee088433d8a130e72035225dc333141a284c35687b310e212ec22981db03c207744f487ad0b2615cc15a816905121f5c14c85750e721f62110ca13141a1ecc46487e9059e1ce43fe83cd1426283435689e50f5a1fb43848155052e23d410384af03b6197c26382211506038423c44c58fae1f642ba44bb8f662ac40aa43cd8bee2f3a191ca1501a2133418d431d936e301a18dc807063a284a186cc69141a315460e8c0b170a0d0434386a486032ebc2628bac834f03440d389d485ab17dc448886a859f23f43ed41a781a2232450a84cd100e201450981a714d2111c4d282910b66088416a41a7942a034460e8c0b170a0d043438e25099a01dc180867b061a19ec6058c1d170a0d043438daf099a26dc72881a7059e214c6b78704859f19ec6cd89b71ca237c462a8d35100a36bc60582c7058a002c60e8c25170a0d043438b1318c61b1416784831b0a2dd464a8c6b079a1bbc5728b89130e350436e89430b761bc41b1876314ba369c6c88b2d09662bbc347898d14922e6a186c30d059e0c6c60582c7058a002c60e8c251626318c3628c5518ba31e42ca8c95176a1bbc241867b1426201440388551ade17dc64a8df118aa34d46d785b5148222345918e51159a149c6c28b75090a1b846358ba70d1e118c5c48aef0de2261c69584b306c62b0c596880c86370b1c162800b183a30945c283410d0e2c4c63186c518aa317463c8595192a2ed437784831be2284c69a8805100e36bc46485b51482224444685e11646202c7288acd0ade21fc29386ad1b0a12145cd86e118d62e9c18d868510110c3660582c7058a30746128b1318c6315462e8c790b2a284c402880700161b1446487e91b3621ac2fb85ef05221aa41678c95176a1bbc405430198160b1c1628c1d184a2e141a086871626318c62a8c5d18f216545098805100e002c36287e9061a12ec1918c5518ba31e42ca8a13100e38942fb85ef10aa1f646b78c95176a1bbc62a8c5d18f2165464a8bb5142634d440288071b5e16d4520888d16460b3c566852716ea120c6c284850dc231ac5d384630d1e2e243788aef130e34ac18043238f6214b452085bf02e605c44cc8a8b07c629ac34b834c861b284c402880711921fa41918a13100e389446487e9136e32545da86ef10ea05cc0b8830d0c6226645458a6b063921d6257849486472c3c435852d0bde1f64148829f064605cc1f1834c8443284c1f8887310ea0882428cae903e120365158762901732542418df118aa284c69a8805100e36bc5208b230d56394429389571b0a2dd43708acd18d61214572868f17122bbc404c9871a5612cc5618793965a16ec5eb475f8d221cb659e82968e0b37c460582c7058a30746128b8506821a1c5898c6318aa317463c85951a6a002c36288c90b6a22444468b23159a0a5c2b78527090a21fc5d38b9b192a2b3c3778b8915aa1b844c38d2b0966118c5618b2d1af22f52352c98d0d1e2d6a259cd351a5634f42e48b6e834f19ec60582c7058a30746128b1318c6315462e8c790b2a002c3628a13100a201c2f782910d5221746b788511b361ff42fb89b71ca237c462a8d35119212cc59182cf034e1aac293848311f2246c242861d192a2e9c25b8bb517121bbc63589870dc21a3c6a0846315de250c6958b2b1a7a))) (q (q (ReplayFast.packedGroup 6 0x3466d183c6809f285426580f700ee285406a81fb01a2133402783b106660b4450587b71426111c4e588c90fd206042f884b5059e1ff41488a8d125e17140df88170c99013e50a80f700ee035402781fb01a2232443480951426111c3f584b51396217c26682cf0ffa0a4414c8a8d08ce1f5c59186a30cf623ec10d8171150609f450581e30a1a179c59c8a9c85a302ec523427d8f6e24520fdc077142a034406a804f03f603da13bc7fd151907ee5098277046e07ec20082d11416111c16a41fb8a5a2c9419b83390ff214b40ec867113961fa450f8257088e0b5450582d1026a07ec47942779396284c46484cd0fd621a43aa82770cf62c8c13e846683f708140fd42d5919217c447484b5118109f622384b5059e16fa13bc8c910d21fac3f48a991396284c13b8a5f0ff6111c25a82cf11820a44436820d08ce1a8c43787ac84ef131c258890084c30f644c84223930e3502090c031033d03de02780d501a2285403b826101ee0ec419980910a5a0dec12b852d03b202440f88143174a0ec450988c90fd2133425f84c9024226dc47d84230c322c8c46f8aaf106e0df426d800317c104860ec852d0122278c266887105a219ec1ff848d14162c8c3db827c81ef285406a82611426013c06888c900ee088c50588e901ee26dc4d488c30e861d0425a40f7942a0354130807701a2013c1118a0b0f6e23a43f484cd01ee19ec1ff8401091a2c8c090867b1646282c3db88e911921fa404a80850c6214ac44883f10532249c305887313760b52090c27d0aaa2c3c1f885c3124e15f43058873168e26ec3fe40f7942a0354130807701a2013c0ec87e901ee287c0708a83095e131a07bc077009e285406880d504c2088c50587b711d2132425f88c90fd213340908555161e23944468acd1b0a302c16382c518aa318460e8c2517320ac43438b1318ba31e42ca800b0d8a12145d38acf06de37c47288d6f0b6a389464a8b89130e09dc60e8c0b05621a1c242848318aa2bbc34780f718d509de6958d4315861b742dd8b2b0de236446d383550ec60f1c6d18d8d096635e2090c1d9156a095c592827715060e3c1d0802b098e188407184ad024109f642b81d904ae14ec5d2822d04fa00ac0208621052a014c002855084fb215c0ec828907ea01f410485128447132425f81d904ae1fa405d8a8907a60c8c11189b7143e0c9c28f81a709da0eac114826703f209f40bd834884470f4c54480bb099212fc0ec82570fd22ad41a68a8317f6088c53783ab143e069c114826706350d3625784c68693063c263432783b2278c5d283f5045208bc1d5432383b2100429583f517f50c6e0fc817b04f909de0ec89e307ea2c92130c04f03b2285450980d501a22324266807704c2024429689e3046e0b4450588e91182201c4028a0b0f6e23a45098a45063619ec59182d514b2182c13b431b8122278c5458173095e131a130c26101a2282c47488c911790b563db8a1305221ff4354840b0d56170c3eb42d18a5a076454483e317f629ba13bc92707e109860688a1300ee285411b84c9097e013c06a81d904ae1fa413080d1142601dc50a8237099212fc02780d503b2155416a8a5f091a2ad418d808b03b2095c01c83c505a20424267813b02f60f5419182f484c3287c587853b112625241308a5f091a0c6c55a8525034e00e416883d503f20bd40bd832284c3098450a807705aa13a425784c684c3285402780d503b2095c50980d10fd2133403b8bfb0446287c587853b11262524130817302e21234144850d05160ad41fc82ad0f5a0a54351827686470eec510826704f90c6e0ec82d117490b5650a84c9097e013c06a81d900ee24ac16a847f0a5602141688ba485ab12bc26342d184ae00e41e2824305ea0eec41b427780060fc2130c92b0a5612bc263423791921afa111c555136e0384537848d125507960f285e684430984291421b895e131a0c0c8910b51013e50680d501a22854266807714260c6c11b867b07fe100442b804f066624b41ec87391646088a027c47f091a19ec50984cd009e20143ed404f88020ffc42b867b141a1ecc50986ad11921fa4027840107fe215c33d8a0d0f66284c356892b0a560fd439c89e51646078403e87fd0f5a088c04f8155149e21b40c0404f9416086c16a82d1146e282c33d87b304ae15544e089c513960884295802b0c420b2c0ce8053009e08fc38f87251262182413b8a2285a32c3c47282d0846f284c5068a1501aa0c6c18e87b30d5a034446487e9099a01dc191817314be05c454187fb08a6055438489e90f5a10c414588570512078403e8a8b01c2027c472823706910c8e50a8077064d0b4619182d100560a74295427784ee177a0c0c1810cbd0d2632f8207052d04860298120864f12bc263431b942a034446484cd063622e2168ca3705a10c8e12b82cb033a18641f58b55172a1f5a16ac7b30daa171419342d18f66284c35687fd052208fc0aa8684847f1ff44624221853a2ff43fe82910286187210dc8ed0b8d069e29284e081ab034450a8077034e035410d88c9134a16cc4fd83331396133450982210cf62f4a110c52d164a1ccc4d4421b941a035406888c9134a16cc53485d70322069c4fd89cb142a1fa4266807714261f5c356821b141a284c18e84ba8437284c33d893b0e59035603b8a1501a2069c06a84cd097e) (ReplayFast.packedGroup 6 0x29c14e87f910a2201c402843907e6141447188e7063e177439c825b0f422e042eb8b45051201140148480863f1b444038805087212642b586d11572073c42588bd0942282c053829d0ff221441f984e70a0a15842b38a8510122d14022831e9013284c39c81ce86330c6441b4481890228240ce843100ae0c22250c56b1295126612d85dc856f02444f186be839f15ac42886d107e6029c27385051572073c41e88bc839f073c4c788af096a201c3e28805087216cc5058a131256239c47183d9096a201c3e288050872177435482b6839f22bc40388050872073c509431f900a2ae424c84a107b20c0c182880901660c7c47b8ba492570a7c0258289011206a447848518ad61b44403880508722ae45078521106226dc3f484790baa17bc3e2886f135906a60a181a910a11b462b5883d13a9048609082948397095c53f4069839601a20a4c1490da124562658946921b1b5c30f407f812e01fa053c3f3014d14be4dc8268847714bc11a823b144109a641e89a8814f029c50782930ad6029c5078269011e000428184e70a0a15842b38a8514220ad41458bf311ee1f0c4698a3907aa0be412084af02760bac0fb81890c3d23de50988fb107a024404a88b9117a239c4718325007626a44d988f709ae2e0432248f79426275c1ac48f397020d62192c091011e02542578afd052a11b439d8439141a051c192853e88db023c14a85dd04b61e845a288f3034509a60538a0f0a06139c282856b150a09a41498a0e84d30dc43e18a11174a2fcc41e84af04d10de63fe867284d30a2c21888bd1426239c47188fb13ae0d645c085dd0e7600ec5068afd09b5029e27385050ad615842b3883104d20a8c0538293051a28444db846d04d20a4c151883106f111b646684f311ca02545d288f7121a267c4cd873b141a27c426d83bb0006284c578846c921b14a4509446d88da268247bc241174923ce5478a0c91d71634579425184a207da2dfc3bb0d5218d2134ca850a060a2c218856b09ce284c4eb8831000213c428284af04d2284447d831d0a5216fc52088eb141a25740a38b8317e6233445e8a4909b6238c4738a0b10be27b404a82bd0c822e0432848f18d5208fa2dfc31d141a20c411b85bf095e2fcc5c188ed84ae136c02e813b099d23ae41882371425175e2738505006e04d404785d682f31cec4df81788e5711544bc88168ba31cac2e84373941e27341b9406f941e01bc4e6806691bf317439e8c7911ed087615e86ad0439232e2fd88cd0c89019e037806706e5037e3fe80de8bdb285c41885ec918b176429945b78b6e25ec37247939be21e4a45fc3b105a1229639885e2912b1b5c23848898942125a43fcc6b1325130e46d84c2906718042f147eb941e20cc3f540eb96561c54075487b941e188c04a88cd0a3521d600683e30112188a193c8e9064d074650b873b03a121ae39d861090bf076c3998ba490ab285c4eb8abe90a731545068c6b09062e72051c13b0146069240bc8cb146112763fc84af0939203625a8aca90170c1405983028f171e843c5480988620c0a310c0b90c4117e647485f88f6328443d884e514251fde50b85fd12690c76418831c8fc7118c37847b18f622a1426589468fb71cec29447b18996149224fc49f0626163a255c56109551d7e4c1820a82ef004c00b81768e5b0ed41fa82d08e0b12d445c4241861e0c54120470197522a2a2fcc9270bf105de2008176863f136c18f88368da305bc0da81b28d7f2a241444559904e16ca123ca110d3225642ac4241848e0902358c8271382223c58746a58a8e0f5c1a240d391fa034a12fc25b04bd1a5e18b830488fb0fc423e82968d2b283451b8a008d0b183c50644fb8afa13ec16d405d89b6017414a420f840a083c0fb466d942e1cec53b4047808e0c1230ec8e9096a26422fbc09f0a95179e6948ac31a862cac36e8d910b761d8449f425f94ce097a272ca17105613922ebc22d03e5173e3d0878c846708cc4a845c790ae0ed41d245bf8e6614a22d9c8e90ba90fa64028ad684970fa45bb42478496091c14a45a99c4a15fa2d1c7f709ae17dc51e42d98d260b6414b45958b46385203ec1e100f916264e589248aaf284434c89590c35154630783f10fda2794444405d81160172293c0c909b50b6e4a9895505b514960b78ad084a7094c071430788620c1a291c36b06a2143a225c431089513a63cd8ad70f15138646484b5117d136662e89bd171113362578588895712ac5bc44bb8d16174c5d944b38f6a161a23fc40301490186505810500c105e639d87c51431031e05880c7147505de265817908e205dc144446b8be62b242f644678f3a1e2a21bcc89159d108e3bd89ef0499102e1588bcd17350fae4a68b6c879716cc3338642878b19b4071406d80da0a521ddc4cd14290eae55d8556870f355c2dd437d95de16f456a421984322652167c827059d07a65068a1313b21ab421b896d02aa05a40f4437b91d625c42cd43619be22cac6c8873506c624e21a6ca130daa1ff4201846a869331546348a0d162622142e743278c1e220a18dcd350b922eea16ac3f10e421632167ca0d0436285c39d89db0be626dc5084269936e28420f4c57504d207a414b42cd86c20b3210dc04f142107ee0ec89fe822f045c5d741e391f62c8c48641818f6e29b43fe40f78ff2125206ac12b1695)) (q (ReplayFast.packedGroup 6 0x285404a88b5095e125450888fb0aba17f4507855506e20a4c3fc415f8946282a055c6c90d46156c3e0814b087101ce0b2848102be1d0450a873b141a12d42c58095074222d41c9867b0416030406182871422076c2aa89b7152a0dc406480ab051201cc0f982a909b50a1e2fe89d71425082e2518a0a82cb28540b2840107fe17642518a0a82cb284445984811336284c56c899f074222b445a83a30726059410589f906b20a8c218828b08861edc50585450bb105964cf89970e76283404a8a0f055a14b4151829b13ba059400184db10bd082e240895504160a1c24c84428417254c364820b0f1a1ebc39544998f0a1edc50580bb0b45110e36487a10f1905964ac844302ca1f5a0c2cba90a9a061217bce5110e2283c6b78d851be216d46bc8d910e2a0bda20bca15082e19ec3648a150f42107c3c68a0b0dfe1bec06080c30a56285c18f8431126a18d2240c6c90f1511ae2358a1688db0ad44eb8886885f05bc2658470883b1b3427441b7836e2d7a20bc3a3099605bc2384409942e2ea443843e7895e00e41df84f90132274c14987f887bb14b40ec8a0f01220dc41ba899d019201721e0ca130d5223c448d857486bb38647278584865f02240eb81f083d7366c519889a8217282c2e281ea8197283c14d810b01960dda195c29306e10c7e2658a86855f159415742e5895e0b5a156ca0f0a5a0ccc1b842758f1a2aa43c44251942a1fe40764197832e285a114c1db0e761ccc29d8a0c843b2b8450641e5942e073e41e81978cda2b1c4b74195936e17b2043c08703c906160e88a0c82f30f54120808f811e2e920a0cd930ec20d8c3b48771059a1ae42bf8e1d1c1a037452e87e71b5103be2aa852d0c2503b650a84b10929039e2aa89b91649036e44b889d1445031608680f502061e5a052c7dd014902c639f8936814f031c187858e814716d46b8408192e2072203cc09501221092033c29b05e9016651d8305008a012c14a82ad051100de1358060805323a420440279422061401484af07e6139c28285610ace2a140138037174a0164418824105de187c03b8195032e07c202cc0590a0a139c1f98037174a009c0c284af0a0615842b38a85141e0dc41dc85dd0e762834580861e80b3141427383f3006e2e9401381850ad6073c01485030ac2159c54287a10f4e1e645a98059095e20c4027861e80b3283c1b9837100ce0ee43e1883d01b612bc45e83d91706090414a80c511ce238c51d8aeb077608a450988fb083a115443c4037804e06142b581cf005212bc1f984e709e214142b08567150a025403c8a0f106226dc466862707ce167c5c180a30ad601e45078027039e00a425780a70a0614140118021061e00dc5e28289053a01640bc8080814702c4152813b16a6023412084cf0146248a058c295011602c43d0804f0c3d02c62bb86410bba050421c40a396ce10ba046c58f078101e601381850ad6073c01484af07e6029c27384f10a0a15842b38089011e00dc144802f05ae0bac3e1830f005e0a640478091012a12bc18f8a0d048627b403c819f0f4212f42ee86410836265c4cf84390dc61b7c45c821309dd01e602b84c0804f06140e78029095e0fcc05384e709e214142b08567016209d4507808914e2023c1ae8037051200bc1768027095e00bc047873b104a1ecc0cf87ff0146060a013ca0d048627b403c802f0f421b2451483d5004e0c4c09d808d01da0394128832a80f3067c03c818281630fcc27385050ac2159c5d282410a0a139c1f98ba5039e029c28185610ace03bc01a802f05ca02c407780350a0a139c1f98ba50a06039c26d80c914261f6c1b940e78e76284c3d9831d12da087450740b1941a08b4114822f09b600dc05880c905120dcc29988cd018e0f7425f830901ce2602195c41713010c7e39d831508d909d641889b7049b233416f42438456090a10ec29b049903be01484af05ae283c13a8029095e0b5c507856b10620a8c17687c3136e13cc2f788bd07b2239423c850509ce0fcc5d281cf014e140c278822d045600dc07785a5051221b414c804b0f8a0c141848a09142602c44fa8a9e81df08ac11683d901de000c02283050612284c21888fb0fae2822077c295018e02c4436886f07760c243d68a130096087414480ef0a6509d6506831d142506162b581cf005212bc1f980a70a06139c27885050ac2159c54287f902e2123c5128a35141a027418f808100b22e941168275031206145db427584860bbc17682d70f86283c41888bd018e0f6414a80450609090e116824306560cbc14a4081941a02745fd88750102188c5078095106226dc466862705be22f450988fb142609d41ea83c110de21b447388f2863f04ec11581f704b628a2037c08f00de2e9218cc831136e0c740278a0d05be2f720e7ca0b039e0eec50987b711f620f447489d7164621dc5a58273052d073e2b5802906322a1425783f3014e139c28285610ace187c51287f90112107c5d2825b0482073c5db43199492283a154c4af0032006c57d41cf830a0b5a014c56b0da2201c40284391572029c27885050ac2159c0e7829d109622f41ec8a1311f612845058029004200dc144804b0bba290447188e70f321e9c5c089af14460aa440589d71522282415e86ad08621ce44f68319061100a62508a0b142623ec2b586d11572073c42588bd07b2) (ReplayFast.packedGroup 6 0x1341bb80cd00d6283c1498377027606840e381c501ae016c13f406b852a01ac1c588e90c1612e459d8428891323a4433860b0911110e0ed8673095e048c42a8a12833b00bc22181830339141625a88ba89e31ecc4b544ef82e6247a0b4c66f02d2164a22dc45b04da197a274c2a31635139e50b88fb14e911fe07a84b508fd0ab64108721055913060ec84ce8053183c4f28028897b282c30788e90f6a179225dc4a5000607aa259c4b1098d025e4e180a48107020c04b8622894310041fa4167875a059a248c1db092112662bc894f1b4912462848610890315ac226447f8d9e1fca11fc7d9047d11b62888767152d117646d89c512ee1e9c30a444d866622fa0d9c26b00a206ca222c9e71425110e017809884c3282c474844e846f2844509823704c220142218a11136e29045094443900e098620083ff10ae141c01383b510c209841d243c182060f0217dc2fb185e0b141638c0b14c630c21b3c8eb141d0d961b28366885f040c47841a9835e06a211bc831046d109e092847e85c720c417141818302282a01bc0371415108e0f08874814b23f405244178966282a1e1c525142908861e1822087f3111450b43cd879a283a1eec985119d093e09c824e87272c3c507432b942e117428643259356285a043c339010d01fe05b807e8163212c058431b922a285218cc6b1141d0a363be84228517075c5fd40b5905a02d2139c82d0be107ae0f58d98843f12ec4f0421594f2285a0f1c10d024e285c4eb8490835b15ac50a4185803a00640e441778046007c0e440eb857a06b4383407380721f2a02dc09510cd00962aa89b91622278a004cdf10012284445a83a3142a38941ef8545095e12543fd8025142e201c402843903c500960398c0b058e0b145c2834113c2318c02d8c5511be32545da8009142e28d46358a0d15ca085c4c38d211a522b0c00586c506de350c36e85bb004a12bc0bb8a11074222d41d183930b920aa45098e0311f606dc0c285d91792214c2c18b6f09aa283464a8e4f14162f2420f885304b62ef429f8d7b09ca35c406580eb14660a520fdc7d7052e1fb41ac41e3942e284c47d828b0c2105de5088a0f00121394509405b80120fcc50b4009801228341d083a30655002645983a307be0eec50a842f00b6283c0fd83f90012076443888b50a8a2ac40bb8a130746016c507887107e614b445983a1115a22d41c985d900020a4c13f8a1117e60ad41bb846d012a0c9447d889714262054479841282ef282c0bb87b70b2221dc4cf8273168506de1498bc70fa105962f4883280b7059403988b3074222b445a83a3142a0f7c21783bb04360a8c2a284af1562176424a8a0b0ff216443db841f053a016c13683210f0606dc509852303c628420dbc4f315f206dc2268215043e194c4858426836f1e0c5058a1311ca13cc315857d0b8a0a440db8bd882cb000464a807318160b1c162800b170a0d044f08c630d8a22cc1d088ad116a0e8c1958a0d18d61cf45da836f142a38944c584af183a126c3fd868704360a8c1468293142235bc1ee8ae503b2085c070898715f22394482888b159a121442981650776284c4678a0d03b223ec5918bdf13ae2d5c0a58147000605dc26d831909c627b415e8a910e0e2e040ad851082cb34ac5618d430dba118c18d816487bf28542388a5f09350f760738924865728544c584af0936125454783bb04da2622190c1db0aaa265c28742f7878e368c6d285b51ae21aca156c9830cb10a2e50b89d7142501ce039848084ff0cac50740ab91f629e2039c0ab142e1b2403988ad116a1e843c684a31416198405d8a3d0c82051c21c8215043e17f43dc8a17142226cc50984d706b102ae36487a1015601cc4568b670176107c505417794161edc50585c30afa056c1f78a1282cb2cb417b40ab915a01cc50a80ab0516283445988b5142205dc09b83a1074605941f8851b04fe02ec505890907f207ea13fca3d0f16258c136c1db07f2266c286417787fe10042ec88571416199451e4165941e0e8c0fd83f9142605dc507852d07420e4c05d809114160dd4302816482ef28f40c8896082cb227c23240ab8516283450a807311660e8445688b507460ab405581770f62283c0b282ad04da19ec5088a130fae1e2c4cb89dc84db02ac1d18a130f1628543e984b1116622d44cf899704d905960b283a10746284433d83ff10ae17645098a3d14161f5c3c587a10cd619a44ee81db0f1a155432587bd0a2611941fc827f08220a5c2ab869912f21fd20b2c52d164902ae156828b141a285403983a1115a22d41d1848102ca0c844cd899f14262bc414b80ab07be155a190c1db164a155443884f2855b285403988ad07260a8c15680bb14161e8420f42ad8f42190425785b885171b243d08a2c850f21ac50b426d942225943eb89d70d322774136829684170a9425241f393822714511415f87ba283a039c073142e057c0b28a1482bf01cc24081db07420e8c287815f100e201423b81b710e20c84507415f9a420e8c20b848100e630742e982fb00161b2464a8e250f4228b420f8a0d18d62e6c15886bd184a2ecc631873d0d8a2ed436d894d1a6a17246a086e11aae16ec0af41658d9210041ff85d914161e8420f415f9a42076c3a3887115ca35bc5c48b2b1a520c6c17b407382be01cc0b283a107460e4c06086611426))))) (q (q (q (ReplayFast.packedGroup 6 0x29241f1818e88b32924507444d942e14b45248a0e85c70a2c29541b385c6283a06dca0d0f3a1e8450b863f0c76096c05d81b3142a2a242b58323089a0f7c06d8555104e0b8e171821a81b7285c2b581d90a1e19c454180db07e9087e09d84c08367283c1d8833309d1063e1df827e816302c43d08c0a8163087c0c780b1142e1e8422c833b067a06cc50a4459831e02c450b84590ad62852274ca0f02be0244238c107006300c40714459831e087c1588b9906822e14319863d016218ec50b80bb089a291c2a18a0e863f283c56f89b708b10b8e15184f2844b201c52a40b1843e0d045c2863b0c7e063c0588a1505622e6441e84a307e60894171831f100e17e421c8866863f02ec58d859d009a0ed4151831f0122024c5078470863f096c29c853b07d90b8e1a08b8505622e6400088050426167402683b50552136c0d9828b010a0cd45e58ba4836712bc1a08b8505622e640d986be844b20f431f88e91185073e08282248163285410f8341170a28341588b99031e02ec39d81cf07a60c7c05888e913b6059c1d2833315462842058ca0d0e7618ec0588a0f01be284448182e31425116627484f2863f211c41888bf141d073e2b581cf142102ce18f83d300a202cc22c459d807212bc1da859c8bf310e41bc4219850a038a0efc7f9092d06ce3fc8072831f188c4138a0f107a285c41d8a15058e087c1a08b850c7618fc2fc88e90c660ac45cc825b11761e743db87990f4e1ff4048852d03be2a143c481db0432144c33a81f1133a283403282050462284c1ee818f185e30c42cd87250c0a189a0c7cbb3184a307450a816f0996187c0c781b28c4f110431441df904e283c41e8a170f3a14b41a08b8501221edc42088e90c660ac45cc825b0f12076c0ef850f07fe086450680870d7d086630782190cc5188e474821f06822e1431f88bc8bf323a441f88bc8bc730742e985e68b0f237c5da4513904e2104507852d082913f62b588bc897319ec59144158a262a1420a431b942a15a4542831a88e326dc508406580320084032446d92821a3a1a4c8cd08d90b263cc87a714450a0e02983048417082c0f541e7850636620dcc6dd1a6a3502007cc0b001e282c5cc82b113c21a2c2f18bc90f6e0b2462a81d918ba32546348c7317120d246448687183a28540b781b9003a03540f342c9801e2e6415889e10bc6282c60582c9001e282c0ed86730dee12e42f842c9983a188c343848518620b2447484168593282c0ed86e91771003e31a862717360ac44f08c0b0bc618b400784fd142a05bc2fc8c5503b2078462e8c9518d231cc5c48c89059211c4605801d023206e42c3447183ce2d34099856f06962e14238850109961afc0638bf288e328540b784708c6b0764506462d8c4e2e6c15889e10bc6302c60e86230d0e12140c288f90bf2079a0dcc257169a00c40dc462783b2076c4318a1288e3285426584708c470764506461586821a1a303c29313a517e63d98562801f003c00b8ba88bd32854257861e89fb284c27e81db03b2218a27eca15141613f454485e88be3076450645ed95662e2227ecb9b056227842f184fd0562302c4c686870ad230722f4cba907fe28520f3cc5503b2317464a8a0d18d231cc5c48b91191106e663f897103ce06e22f3cc251765178e0ec8c951719175e3a487590bc516e633d83588b4b02440fa86750edd168e47d88548b3f28542b5856880eb025403a4593954228422c5c62d12fe13a223dc7b708f511e6507882708f1161e5c2834a8b0b31dc646436182322e420a0cdf114222cac6bc8361028212ea2bfca0b0f7e161a2bdcc2f18621c7c3928a228abb157450845798f4e23822b4c569142915de2aa8b1106e115a626583c2820320c408044fb89f6282a2aec143143a2b1c30d42db94161f5c16d8c008aaf201c4974525887205921c0c53f095e0aa45d5829481b704b409a820e800f36646cd8381000e036a291ca130776132c32a87ed0ffa2c32286ca0b0f6a183c2fc4505852e1dd43038772897323a420b44898d4609f2221c53714ad0a3e1478bf2885b12bc263434589920d12214c7d70d55025e14884b5012d0e8e6cc83811b350d162a3834480d70c3c035427f941e0244296827e8283243c0a042b39a6a0acc5f5438b942e1d0442a437791762b0445c435791a61412179c7b701a90bc64408a0a8507036c6cd41ed861e0c5403241e395ce16641ab41d7888a26d433841c5941a1cec50041a1877220da0cec88f1611035e1dd83de819b12bc57e40cb8fae23ec32b406b85360bc2026c1db03b215ec562841b009a01ac33986c90dae177412d8a11095e23a445e80cb0bba00041bc863910cd032e2a6802f033a066c0f68d851a423254241857b158a106c0cb8c6b0ce61b2460582c7058a31546308c77191a2ed44a68a3300161b1c21f85dd11d222f41418df11b5e3894727863f170a1e645248639118e0d046b8886713c20a443e28ae503c618445c48e05085a16542f3406b809a076c2bd8ac508361f0c47488bc80b723ec509404d83b619cc25781d9009a28441d68391141e048c0ca404d83b617742bd8ac50f6e076422183a3009a13bc0298a1109120a443e281e3142501360ec81d503ae110c1cf856903b619cc36484af0bba096c2bd8ac508361b5c144800106f201342f78866809b283c065829305e6) (q (ReplayFast.packedGroup 6 0x283a314c5771746174c60543ab8fd2272c1d589fa8a731b0c29c453b8b32167c362873d0a750f0609383c082eb12e40ba46279ab22caa311cd59165916ee6ac85ba8373261c0dc45f9930e350a2edc94d0371172e4a68d428b7b322c56745b399162e2217dc2fb18c1168e17d8c6280170bec00542c5858a31822cfc2c518c51666162800a86970d2c346458786961a3a2bbc34b18bd0d061a0868a8adb0d0435e42b185621a2a0efc1df1429144e2898a16885f049c2174305860a2852096c171025902ae0558a168a87168c50b4195832a285a29bc9b70aed010e4e3804288ff040c23f433581820cd21e3c10d078d0e561ca8a16882b105450b44918cf61242069c82901a512364e185b2814b201441d80a486af32543ce83f3142e102c69083570a6e2e6c15886bd058a123439485dc8a6f32545e6848d058a0b1c2a18c0a891b123429b43578f3a0d5c3ce845f0bba1b4c36a873111d2270c406435797360ac435e89e10bc61774398872f06ae167c5608a2686af167c1ab45438d92117a0f1cc2503c62eca29cc6c50a7114de3778537176914ee5da86ee8a73161c377453798c61cf2279ca0d18d6120c36344b985621af2205cc95087e13cc005848d09721b146308c550a6e102c3da87291005102e20589e08a6f2e6c15887a313c113ce16282c70d7a302c15884a3173513a65068c6b0906161211eca0d18d216f42c241e3847a061439381e28983183c4f2870a897331ac506800b09061b1a246c00b18c61b12242c28b05110fb61f680e288eb1b4c2c8437d8b960df222cc8d306ed0cd619a8bf083bf12bc0ef44238026108a226c09517b911063548474885b0244296842783ba278a1bec37d10fd00c60e5825702760a541f6803087ef0fdc1fd88c081f7257c08c85990add00fe505829507da00fc07d440f8fa6126c3fd83bb02a90fe615187e916350f1e093840f084d0ebe47488c082af0a6c25781568657282c2e287b705e10ba64b38a1685cf211c50b42b3966234d435742af876a0b420c7c18f141d091e505890b10ca0a5a10dc76513c1085e29b8259075e0aba096c401025906be12b853a829b28444bd8246828311144eb832a81e70254042864481e305340a583ee81b71dec1188a0c80d300d403440658162036c5c283410d7a0b14631873d18d628343ce8ae5159e002c362836f06ca096c3d087990f4e0b9c07880f3149235c42318a1703b2283c296853f00ca36140a08a0d0f3a31ac0588ae5192a2e220a0c9870566283450b81d91492283c29f8c0b142232547018a13149235c44748e51142e389418d8141183a244c47781450d0e08942d988d310a620ec41f89c306ee12141bc87d9035e2044409880f185e30c447c861b0e4a1102079ca170ad62852078ca0d142e1e740ec825b042e2924507852d0a7e07b450a80f302e205cc54583e314de12340788bf0842f02c406d8b8506821af41628c630e7a31ac506879d15ca002c36282e70f4e1e643d083c7159e0dbc1b28d6f08c636145098a0d142e285410b8987192a0ba4541821a878f0f4c5068a1703b214b419983ad074a030c0608a6f14290d9669a85c90dc10b9e1b28a1307f235bc6d780db170a0d0435e82c5001602c463186c50e7a31ac506879d15ca2b3c1b787a70f321e8410b89870372118c10d83651ade036c5c283410d7a0b1400580b118c61b1439e8c6b141a1e745728acf06de1e846d78a15042e261c0dc8463141e16d41fc8a17150634d421682e68437361450785b50de2283450a8c951c4a209c52288cd1ade285c0ec8c0b170a0d047288d351a82250c595821b1b2205bc0b881731b4e30743db81450dae1a1c226850f142237c42aa8355120a1d8c56683c7090a368c4298d8d11de35e2226ca0f104e076433d83ff0a561764508809d0a9621ec04a858d1306056459183f0885b35044a143f99b5e285c2b58a1486cb0d946d78a170ad628521b2ca0d0f3a096c06d8b8506821af4162800b0162318c362873d18d62b94567836f0f42285410b8987037236bc50b8333141a076429f887108020ffc2ec8bf10ff214ac59381eb0a5a019415985bb05cf285c50681d905ce0c145068a1703b2086c199887107f20ffc200854706ca0e9a173ca0f066621c41ff8401075a0e9a10dcdf11c4a39446b78b2b0e2a10b42268a170802086c58e83f48437285c20083ff074e209c25782e70436125a226c4af092910b64898d791b26369c1aa8763078e368c6c28d8c828b1edc4ef8144860b12fc4444145930a0512174cacf06de2e244c381b91a6a35044a185bb142e37c471281d91ca20ba450b81d9095e2c74263852b018202742b685b5141d0ba637883630ec629746d38d91165635bc199887107fe10041d683a681e7036c5c283410d7a0b1400580b118c61b1439e8c6b141a1e745728acf06de096c64a8b89130e06e450b81d90f4239446d78d351a82250c2dd8e25142237c41828acf06de2e244c381b91a6a35046d780f31426285c25784c7092e19ec1dd8a11160e209c591880f102a086c522864d05d2199c2e18b370bb50c165078d710a7e2cac6c28d910ec20d8c3b18a5d1b4e12bc25d8497077612e421640f39c4a250c72889130b6a36143c940f181e603c4182444197f211043eb40db941a036c2268a150f3a11645448a1703b2024404389e3056e) (ReplayFast.packedGroup 6 0x110a0dec56d037a178a32fc62d0972197a237ce1f08dd16a670f85a88d77387435d47019c3a1c023bfce1d0b5117e669585f88ee338943bf46c79c4a1dc235bce250d6d0e1e1c386c68b7716ec363446388c61b1a378c3870de11c561c38714908b16ec38a477997461de2159c2b31af51a0e5b78d7a8c5318a434145058e521412169c2d3142503f607e8a0a800f0e2400340ad899e02b2340c681142d06760ce8a0e83c7078c50643b7876e282a314c1750c51210e4d789cf135917a63fc85e883ef09040bc813b03ed20ee5f38624838f071c26f4833941e23344138b6716ad20c64828acc8fbb1f74507482f941e272c4178b34904705dc07d470b8fc22da20e9c8db0e1507366178c31039a074a3d5ca17135e273c2fe42bb9b0a0aea2bfc5c50afd10162d587aa82eb05d42f14169942623ec20284030782106a0aaca0d13ca05a41dd84cb02aa23d43eb85228807285c201861083a3074450b4579936625dc2bc45f3942e275c47d89b710560c92201cac70be50b4e20182d28aef31ac5c28b990aee208a416c57718e5028e51780a309310fbe0ad83ee8a0b279435687b30a0920a636b8788904731cc2f6451d8a3a150420a45638f66158a3e9c0b50fa5126635a84988fcf1f9c39a4527974a0dd429383709043283439d8862848b31545108245039a2d7240dc97305590a5e54682969017260c1644809941623a443b47cb87762c8a353c7a10d4d1a063a188450c210c9e41e89db064d161e5c283410946302a06dcc5517360ac462e8c7314162e1406d84610b6600145a681190b0d036e1588c5d170a31cc23085b301b61f2a0f4ca0d0e7628343d981e889272ebc5d6856f0d02124a401c7ed15dd1f4e3d984590caa12dc3e947f5820603d42d0443d8fde0d621b0c36114190b4e21e829081e3247407840fd81fa0b4c14a41118c0a113a07eca0b022203f221ec7ef08791fce3be834c833b26c40ce47db970a1f6a3f6cc1d170a302c30a869c8cc32e1433047dd96c20a5a34ecba112661a721b0cc55170a178c62e8c6918e630741b047db94162e644b4846c8cd328542b58ab08b7b10dc33485bc8cdb17bc0d943618cda1a24230855f06c1018e36480628fa71b4c3c4469d970a1a745d041d191f6074234ec8d90b0e1a7409c856e8eb304642af820a8d0719b434187591266085a3e8c0dd0eda135470247cb8ade161a341c6d10cd9124e34184928cdb31a46398a0d08c20dec33645e38ada178a3e0c0391485167e2d1873c86bb38746fb8e0901ba0d721dbc8e9076d154647488270aa1078e635859f03c61612014c83b00511ef625d88a68d1b282c05d868c8ecb1d9450841bd837a179a3cbc6ff05991e4e37f80d882eb06f40ba47879bee1e4a15dc3531b4a0aea1cecda307391dae3c38e1a8b2f165c3b540dd81ba1daa3c9c0dd1c1d1cd66c98da88d8f364439a45998b321b1a361c6c30d8d1b162cc86c48017002c36247838d861b123b8ce4f0ee11aee72786ba8d73393c35c477f9ca21dc2380ce510d751bfe72886b88783043c1e045138cf61bfa256c701142d0b5644582d4817302e4507443d887a284a1a5c83d0a2508862b0822086630cc43e842178aee0d2a0eec4ad042d04b60ee812c8efb1b5c4114577868215da3bdc1c90c6905d60ba8bb28eeb118c38a4067861e019a3b7c8c9075d1d96509852f0636285a3b1c8cd134919fe258861a89e7002c27946018ffa1642110c4ad044108ce11983d48abf2ebc33f8bac89ff17ec466855f09fd036e64080db18fd010e46880428bd718042f588a4875f209c1d74761904e2f423accb710da11cfe1598d788cbf309432f472b810e1afa393c733142d18d6635863514190f0e1e18a148cbb1974426452f8e6614ba0a4c149052919763bf865c8e17206c4d246e39ae22bb2311cb6f0c451b761d683a68c8b22b4322464984461b8a1c4cd990712366a2b8cd290ae118d65d186dc8c4f2e8c5b84385870a07220a9cc5d0c6905460a981508787132c1e145718bf2189a1f5c5c907d5115e01c803d16c905460a886488403115c712857081f3082410080f8870723ec1c14707905626b237fcb9314211bee5068c6b09062d7237bc7b717351bbe39e88df0f463152371c5c915d91b7e24184d88d9f174c5d185d3192a1b3c3d18a0718d61b7663986d189061182367cc550cd91b36192891906b102e60488920807f282c05c803e8d7b0e846d7423d847a315446f46b3942a132c1ef45cb9a52172a217c10f02061f6421746b1942223f432b4423813e108a2c1cd2b0b0510f64ec843c8d5f15ac45b46a1941623a43da83b68d3b161c5d0895f0b3508765068b6b04391a3e50b884312dd178e1a085e31815023e116808e8c5b307431646278c4e34d469e468d94160f4c28b42ef92a20bba16ec7b70d920b72345ca110d3a271c4bc85928d0f1a74508464184b6095c32044c5898a284a1a0c34117662c4c53286148ce315042a38950835b23ec0d68a168cdb2dc423085b30cd3120c31e466194162e644b486888cbf06f45d94383936e20ac1c14655896a116216ac88f17ce0b5213ec6d504f9194e3d986a08abf1e842af459f8b3e1cf2325c6d508bd18f66348ba081ef285425780f68c731cec3c4463598e610da158c2b117662c4c5328b8e8c5b12e46128b130bc6302c5c743ab8756))) (q (q (ReplayFast.packedGroup 6 0xd1c1888313047604bc27c4227942237c43b28a0b142a2a24016822107c6283c5098c95183a2e6c316859f176a34842e48d6f1b0a16d43968daf1c06135429783570bb61f8c1b187690ee20b3437f877f15ee29744538aed1a6a2b6a03bc5711222229c5cb8a5d1b1a28bc03b419b86aa3634068c76901a2066a110ca1508021512016c02d0ac6283203bc3c91782165c03b420186c629743b4819b95ee01de3b8807681a72f043bf89070d6e386410082cc805b00b450a40778efe1bfc166402d942600b450885f3044215ac5248d351b0a284c0168a110be60884542819b1396209c0698227144a01dc1518a04844f2e6c509802d142217cc110856b1b5e37c42da80d31ade0d5c2e486e10fc60d8c3b28c1d0c5a14bc26a8d21192a2f8c2cf8bb515b62bb44538a5d01ba1dc416686ff0efe2bdc70142218336284c01680d30442284c0168a110be62a24113828b0a55089e509802d142217cc0cd89cb104e034c1ef804f05462812110ca11141634d464a8765183a34841ab85c90be62e6431681cd18162e3c3c988e91c0614bc26a8df1104e16d46b78d85148a089c3f182210cf60ffc2008bb504a61d9450587b7095e00e450889cb076a0fe42e382ed12760c5c17e864d092e170c36b83ef0af9094e56d8daf15da16c2113cab103c5088660e87790b3e04f456641e388be282a0e6cd350dc1066e0cd86c908be282a0cdcd85142600b450885f302ae36bc6f880d31ade1d9460e8d210b921b2422f8b9b0c5a066c2da8357192a1e4c3d184b903c62ed42ed877506c614bc26a88a714ba03743b882cd0dfe1dfc57b8e02833732543c986ef176a2bb469a8ada82af15ac15740d3942a00b450989d306d60734110815703b61cc420a8445141623a43db8a11088e272c151864b01a61f6452d893b01aa0fc20abc1cd077e00b44e98a130552282c3db88591422111c4e582a3095e00e4325878f04c6207c3cf819b02ae050c150814511d2092c16d86b0844328442978a12839b00e41728313062200b44e9836d06be0dac14983bf15121e7433b8a17010e08843e68a6f0a3a159c3e081090476099c12a8252805b00b450a409b90a208d2016ca130b92283c1df8d7106ae34843b28c1d192a165450b802d181600e425782a90442284417284d50622026c5058b990c5a2e3c11385670ad6117c6d786d71a6a1b8470188a303b61ca428e859f039a1f045da863504aa2b6c2b8891101322e5c2a881eb1b0a19b211acaed172e15443f385a281b3361411a859f176a2b6c1c28aed06c61da43b880d90dfe1dfc57b8a5d114e211c519877b122108d64f2850c844f283c1df8a130b2a285c016809b14161d945cc862d183a302c5c78227080200e41728311142213544e982931be2088415484af0b9235c41ab8d21192a117c36b849709920bf42e38d351b5e1b8445181db0e5214742cf8b0b039a2ed412a8635013215c448881eb0eea0d8c2214227941e274c14980f70a8a0034256409b941e00b44e9829300720b941df8a130b2a285c11082a9010e2a2439587f90f9a147419485670f82099c12a815700f6026c11a80710ac6089a194c293142e2a243e6851d010e14ac3fc83130622088401c849d14de1324585835b06d211ba016ca0f077e284c2ca8a170f3600b42b38561150a27245058087007212bc4e98a8905ca0a4c18987cd0ff214743e0810904ce0954129809b0c3e0bf45a04253895e13e41198328805b19c450783bf1426165450b85a908020ffc04382850a5600b455b848704a60bb2338ca0b0d92117a129c313142e0efc22484ab0122151c2a086710212094a2d4ca13141e165450b852d164916562978a10888735c470185c90ed22e5c3b887e7088511be11d825502ad0d0e6f88a110fce29743608af71c2a1f443cb41e79b0a37c45088d710576241c2d4846f01b2080470c876b0b2a079c1a14875973e17245cb41c190ea283a0c9c1930381147628e8a1690eb0f9445f486d8c16025a435c04b0a550ace0838033062a3012051c84716e629741598af71b1a1dfc051886a905b178c60e8689105a24cc5c3481b92a6206a435c9070d6e386410082cc90cb270c2f5809690c316d458c4169942e23ec50681e913b21cec36a8168880b233420248558f3a29ca39ac3c917821db4363873505990d76701835c90a72f043b686c701b21cd635c85a91be2241a1aecbc1142237c426a835c8cdb363439a8a5d079228bc2cb8bc10f2d16c645385a28a2316c452585108573233414882b90cd91b4657b877e8b470d8c52e86d080170bec00541bd837a168a3c9c65f0b451b4657b80dd0f2518f631385b38da218f42d942f79b0a0bda423c8a70fce16d442342f78d061f9c6c682f68d2f0eec34b482391ce0f72069c0d3049516666358a0d0906166232cc6eb0cb115fe2bf8a0a89b32e5c26c89108bdb30745c286150bc618d446c8c1d170a18542f18c6b0bda18d4411882c870b118c3f185711b32366c51983850c690446505866502211cfe2c1873e908b16d442248519a6a2442360caf70eda1dc416686ff0efe385c36047978efe1c043cb47938efe1c043c9444394ba110c06c48479ae22e5a2ddc4db04862c0a2a8cd850b7501a61d1838904160c54034437b886e0dec2de444395ee1dfc37f43bd98aa18a209ec133027a154212cc3bd04b2) (ReplayFast.packedGroup 6 0x167c5da85db1146076c50685670ac2009c0a2817102e60f8c28e8d3515b6062c48881411c0505166f88161142a117c5cd8a0b170a15b42b18599192a348421f831b0bc630742cf8bb50bb6228c0ed8a0d150a159c2b08027095e187c25f87cb1c06051469a8adb028224442f68c0b0d0e1b3c3a48689031a284c109868b09261ac20c6c11701f62da428e812f05320f8a0a2ca151c060eec0b0845f1736282c50984d5170a15b42b18599192a348421f831b0bc630742cf8bb50bb631ac506856b1b5e009c2e48377109a1aac37586f9186206343c082bf181618bc2f68baf0289063650a8e03142613545c2856d02c2158c2cc8c95087e178c60e859f176a176c2b58daf004e17244e18b690d5e1fbc69a835915b621bc5768d851b36089a0c5cb9b14162e142f18c1d192a28542f68c0b031a1b3c17286890626045a0a0c5c915da37c450a856b1b5e009c5cb855106c60d0a078c1610f3a1ddc07888cd0bf62d9c22b8763104e285450988a314221cbc39881d305ca0c5c32680e90c961b540a38a0b0f1a05044ae40e99396284c3ec80e916d103c650a84af0f3a284c0c58d7101ca28542578b0502c22844509852f09aa2e1416a8c1d0d92302c30a8df10efa1b545588e030bc617242b68c950ac62da429d859f0fde02945da8d21019a176c07886350b96026c1318a0b12d231ac509852f09aa1b246058aa51c062e145cc8273181215dc10586e70ae230c43ba85811b0a066a0c5ca0d127a1ce435689e50f2a1ca43d988550cde2c143be87ef0eb9026e6d7809a81e3284c61888f90dce144a072cb8505aa178c60e879d0f2a167c0b087771c0628541108d71095e17242b68a13192a19dc451845f0f1a14ec5da8a110e5e1cc45058b9b0f7637c426a821b028236bc0788d210bb603940b983e30a3a34d456d8235122217b4605818d03161b3c17286890626304408b40e5970a0b542f1856d0f3a1e5464a853b183a167c5da81610eee1e3450a86771422228c397873108be282c0a080f11a42176c0668daf0f76086c50984d51be22e6c70184af0b920c1424b84c7077619ec5918d3515b608d448885ed1816096424186cf0d1203ec08b80230a8203920a0ca150442284c1998263040212d415783ff05260ad437e86f902821eb216ac31b02c10abe5098801012d066e453873f03350a2e3ce85f51426234c59f886484eb282c3db880884e70bcc50541d38bf61e744668b671396284c0e988d70ec103a63f0893a81cb31ac5c28a1508c217c44168bad09ba266407480e509dd098e50a822106660eb410083ff036e0f7a0a2c5810289095609c81370a9e2dea106ca1311fa23fc3ec8ad713860592100c3330db907ee509849b02821f2c0c0c1fb142505861f98a168087010c2b18a0c828b17e457685830e7e039e2a887e70401010e50a820d008600b4505872f14221cc4509864b012d010e0168043142208345058273142602941bc4043805a2844021820d14161edc47480e70cf6284c0a280a504c620fc2f588670c16175c16d87550c31039e016820d141e282c4748a1100861edc13a864b158a207c3c7848d0ad60ccc2598a1301ce0f7412a80a510ca219c305818105b605843a5874d124e1bcc37485930db210aa131ca11088e010c50587b70ffa0a443c885c50e9e1d4c27d8618841b2844131802d0fd6083436a86d3012e284a106c263005a08345078827119221a43a387510f21098e50882630daa00b450980a516d1099e137834484c71204078802c84ab111c04b4253973e094a125c8610d6a0342106c20d142103461aa80d0841b092c5078827005a232450987b90f5e2a94223804306321fac3f489cb10d2025c25a847906ce083416a83f112a61a8c34d86250e961d142ee42538b92188a125c481005a2a94078423b8b921bc2113c8a714ba2bdc3bf86ff059a1c043b483630b920e1a10dc56709921a92078c45908ce201c1f440d99416170c5a382f08153285407b80a9107100b601683f3142d00b62b18227005a036453d8a4906ae172450a876501b22a142578227005a29ec22f890d0072210447484fd0f8634d43708a131422135470182eb07761b24605864b1b5e14042b385610a0636143db8a0d1a42307464a8a0f1ae208ec1a38b99114636643168b8f0e621f8c2cf87d9176a01dc31a8c310dce302206ccdf1142236141138a15095e00e42e4802d06ae34843b28c1d192a08845098e0309aa210429780f118160b1c06c8a450b6a272c1298d351ade1b843f181e30b3e2ed456d8aed114e0d543b48771059a1bfc3bf8af714ba36bc35e83b5067a0cec1fa84ef05da0bfc0ef40d9805a03c46058a13142214bc42084d51c0628541108df1007228342e483571a421d9460e8c95141e35c41998339077e0cdc1f18daf00d61cac07b81df0ff2086c5cc867b039a34d45c787cb01b1078e60e88310bcd03c60f18a1114261d942238a150442089c3db802d15121cb442083e3141e29144e5882f160e2414078824a83c71b240f1425386a2274a113c02d142a283450582270ac2159c5428501047629ec2818a111be2284c26a8a0f1ade36bc6908357192a1d9460e8b9b0c5a167c5da85db0b9236142da87e31a6a0d8c56d8aed114e297406e8771059a1bfc3bf8af71c0508ee54484af00720ce41df833713a60f8c17287f9069e)) (q (ReplayFast.packedGroup 6 0x103c1ff85d9027e285450884af141e209c4668a1310460eec4c1877d03be292c04e853310f603cc447888b059102365c286891be2026c2da8d35192a284c50884d518aa1bec43a886101a236146c640659be2026c18d80e907a6285413381d90182283c2da8d6f192a2e142b68c55058a178c46f8bb50a720d9469a8c1d1c06284c50884d5119a209c04680c1141e209c46681d9063628545088a13095e019433d88fd11fe048c07080d707be24145ab824f09120b7415c4065942a03042578a0f104e23340ec80e91422284c03289e5027a1f74152895916461f2c1ac80d7092e10c41ff87f914762fbc1ea4065942a380c18d8b850bc6026c06084af0f6e283c41388cd090616d46b780e907a632542b68c55058a237c5da853906ca34d42e48a1118d6019444287df08c2088c324871501fa0584222881916ae2c8c3be878c82c3284c04d8a110fae307462a8a15170a06041ac88d916461a8c21886fb0efa13dc30a870d181502365cd84af07660504046867b0246038455a80d707be24145ab8d85097e2b343f181170d120ef432488a701a2363443a837d0df6194c605408d828207640618a15044212bc5078827119a284c41181d9142211144e8845310320ffc5ab85d9054a2c8c3e5898303be2fbc04e853307aa21ec04a82df11161f94164808c828b23e404d8a11119a16d464a8b850ada315416288df176a14e41b28d350b92284c26a86a70f6e199c47485c31816198c30a860f0c7a019437d82230c920f2c43a8715177a092a0a0ca0f104e233450880f1826e04e43ee40c3942628443eb8a1503020d641528b230f9610c406b8a3b07fe0f545f781de818328540748a1114260eb42968a4701860304295899908122c942228293056a283435680d70f5903a664a8b850ada026c62a82c50636178c46f8bb50a720d9469a8c1d14162e64139866112d20ef40748333141e35bc6c285b50c921dd4453816081d3051418d80e901e205020b0c333141e16d46c28d6f067a0cec19f85c91c06284c50884d5044203dc0ef83f51be219ec1dd87cb053203441f88d8d172e244469087e911b60f3431887d70bde1aac3548096829709d40c04145942628344f287391416218c1398a1111d209d42bf87d70fb210f451b41418136120c64a8b850ada315416285e311be2ed450589691732307433083bd1a6a35bc324853906ca16d43ba82731c06284450988e904ea1f5c07e8aef0fb631ac4f280b50d5a183c09e84bd0afe2b341be8c0b098a10ec2a787a108f61a643ad862481fb37c46b785b51a6a284c50884d510ea21840688d851b1903c650780e9941609cc5088a1311d209d43eb80e904e6284c04d8a11141609d43eb88e90a5a0ecc50a81d908922c942f085470cf60ffc2dc818108620a943e5817903be0c2c160839b084610d2074ca0d0e722794356857f0d2a1f6421e40e5942a2a0c590409b813603a42fa8a0f11222334413851b1421026e0748161142a026c2b58a1101fa380c07880e9142a058404d856b14221b24072814081e3302c509879d01d228540b0809b150a15ac078831b11461cbc32a8a1109aa2e142f1856d192a158c29d8c1d037a1cf45da8d210bb6208c13a8daf004e04dc09484a50b9235c40a08a25154a1b543fe83bb041a1fbc69a8adb15da1dd40a28a130cca216c47482550de61ba432e8450828b2e6c2f68d8500ed039607880e51122209c20284ff122e084c5b440e58206049c20e409b81d2058413a88a30e5e2844145826301fa058418d80e9025204dc50981390a0a28343ce82750cee28445c285e30ada325429d85c9183a228c397828b1a4207341318df109aa06f439e8bb51c0635c407286c9154a302c30a8d3515b6026c2f68635173630c447486e904a903f644888cd104e1d8c48b8377028e1c2a078c83f0bd503a650880e90ac6283445187310f3a283c46585fb08ae1d8c41388cd142a12bc1d5882f139616245b487fd1066023457a864b028e1e34152830f071a0ddc3dd8b7d01f903a60b08a1501e215ac45187310e5e19543ce81450bf623343b1845716ce0ddc0a38a111426285417283170c9a03a20a2ca111ae22e142b68161142a03c42b18599192a15ac45187310e5e1954690843f0636178c60e859f176a176c6d78a85004e172450984d502821b2451286d518160eec3ec86151c0634d456d8145142630c447c86e70851051631a89111be2039e5768b9701cd05066b88161142a15ac45187310e5e195450988230f3a05143ec8e0302c2285464a8b850636178c2b18c1d0b3e2ed46908d3515b60a6422f856d0b3210fc2ed88a303b628342b38561004e052c0a0817112220f8c28e818a82970a640b08a1508be2e6c5058a13170a15b42b18599192a348421f831b0bc630742cf8bb50bb6228c0ed8a0d150a159c2b08027095e187c1dd84bf031a052c69a8adb028224442f68c0b0d9e156c34480fb022e04bc1f1851c831b285425f816108be2e6c505878d170a15b42b18599192a348421f831b0bc630742cf8bb50bb603346358a0d0ace15842b584af06ee1f0c46a8bab047234d456d8141122217b42308c0b105a1a1c3c085ab022e1bb437282ab12ea0c020a2c161142a1e743c687af142635c42b588a30e621cbc32a882302c2285422f8b850ada158c2cc8c951a4210fc18d85e3183a) (ReplayFast.packedGroup 6 0x361443a82f70d6a0304453873482a31ebc5098823107a275c50888fb1186238c1fd845513061aac59186f902960602004c56b001100f604d8a1114260eec264882302e215ac1c8839f07321594247848b035a139450b854302d205440b0883d07161f2c50789d703b61d0c0c084390ffa02ac08882a10aaa26cc19a803d104605e201ec78d02d61ebc0c48299095e00f42d684f9036e060a0c4c8350ece1be40c441719426208c04d84c9077628440048a170be6150c0b488fb13ae20f450781db0e821d0c3e585fd03ba0eb42aa89b3011e04441e981510302129409c856f02c210e43fe81791426284400485f31ae2026c62a8b850ada0b142f188df192a2ed429c816909060794635888508c206e450b8543087234d432487750e861ff441e89d711f617f44d987ab1046380c2e48c1d0f1a2bfc3d78b9b08da2bbc5cf8875163205ac0c588d3118e21346908bbd0af61aac17b86b50df20f24429878102e1062e6b88a13142e34d404d8b850bc63154442846108da2bbc43a8b9f0ada0b1446f8bb50c92284441e89d711f617f44d987ab0b9230743b388c30b5a16ac4718d21177a302c2bd8df105ee1ad41aa82bb10a506264268574830704bc144417984b61e640fb838111a612d445088c300a6238c184845508620d620b8cc0b057505ae45681470ecd0586509809b077628440b485f3141e150c0ed8a17107a275c47d85fd0aaa023c4d983ad03ba1d0c3a08823099212bc08680a50fde2eac1c085bb0d9a0d640acc25b174a2b8c26b80950c890546509809b077628440b485f3141e150c0ed8a17107a275c47d85fd0aaa023c1d681dd099212bc0a88a171422284c2a187430e82029413b809682a32eac1c085bb04b62e9404a8b6702a222b40a587ef0d9a0f1a0a5c7430e8210e42d3883482232844139814a809b282c4748111013612bc5088a1304e601342b58391035a285c2f98543107a0e2c4eb8821141e076c3a180ab101a2eac57e8555011e0a541528180809b28440268a11142602941128009142e10e42a1404d82b2026c47484af1422284c0048161142e17cc026883d141e02ac0b38555011e0e040c4849682c323a42578a111426002450b85f30a8620f450780ab02ce2eac57e855505d6136c42f82930112077a0acca0d001207920a9c35d1425053650783e3031d032654a80c90a6d02e606480b8828b20f450b4141907a02aa09fc2a1089605aa09ec8e90b86183c3314123941a20f4307819281cb0534508897b104e039452282d881fb035c0df40f38c660982077c129028103ae50b89db050d009650b8025015503a650b884b0e861842072c6cb012d0276506848318d6315425c82c509d20272039c4af00e5038607087c91425038650a87b30e76276c07780e501c202444ed873b01de095c09d8a9303de09242b98a1281cb026c412883d157e009c3ff8829095e068c248849481c31cec4ed8043072a26fc30988491096106c3ab87fd0ba1030e69085c908161b82040c2c511be161404085e6813b0ac40a9408d826a215c0714065895e00e40cc404f84ae00e425780990306067a004c06506360234508800304e6030c50789b7105628542578a13063a23342948a0d00121b5c3648ab1092e013c16f80e0801309cc1e98a151422284c00180c3141e0c7450682670a521d0c3a081db119a208c415809d04420ecc2578133025623ec4eb80e5012a038406b83df092a12fc074800117be169c2e088351166002452383a9106e217c271854913da027c15e80eb11061aac1a4888b170103a646280f681cb283c5088a1316ce146c3cc87a70f0a16344c18158811b0194046833b067a141c07b40e187a62854133809d04420ecc1ff84eb0bb20e9c1d48a1510be14cc41b84bf03bd030e04d809d142a08842578a13142223ec1d686dd07fe0a4c14783311562035c1ef849505f207a417a81d9182502360328a110186283c4db8a1311f6275c41181410e0e1f5c0c0874306b22c8c35187ef13062f7c3fe808d14160cac57f866b0c56067416440c39426284403288fb142a030c3d98639156212bc11083ff0efa080430140c39426208c032883d075a284447d89d7142a28340ec84af0442038413186dd0af2234c1ff829306620ad406183df05f20d640b587a909ae238c01e8b810c85038604d852d03b2023c50a84af1422284c505827511d207ec3eb818107fe16e415287cb08620f540ef830b058202241cd85f70869030604d8a0d090631ac2e48c1d18aa2e141ce87590575019603280e9013b088407240658636019450687b314261ab44f28739018235bc50780e9170a178c60e8e03142202746f88145173604fc04d85c9192a2e142b68c55058a178c46f8bb50a720d9469a8361044616d43248715142a28442578a0d142613543be80e10f66284c35687a10a210386186887510c203446c28d8c813b283c4668a0d0f66284c35689e50e72285450881410fae12bc046867b11fa048c06b83df02aa1eb4384852306421c3410382cf08b60a8c4398478811b284c50887d707a6285406185750fe2078443580d680cb030450785b51ade026c18d80e9192a2e142b68c55058a178c46f8bb50a720d9469a85c9183a380c6f880650abe23e40a28b9b0d1218a411186490e2a023450a8a11044212bc0ec8a0f1426279405a86ad0f66)))) (q (q (q (ReplayFast.packedGroup 6 0x79450840c984ae073c50b883d08e2228c2ee80f30aaa097c09d829501922842079c46b142503060608391009e285c00480bb007203cc07e81db0e66251452981ce81fb02ec01c85dd04b6073a079ca11001203041c880bb009e03cc12b8091007212bc50b80670a6a08a42a18a1281e7013c50785f3142503b612680e28183284c0278a17107a002454480c103b62844012c4e5004a0702060c5431421013e02780c10dae1ecc3c6800901e6030454181570011030650880090ad6030405d83b507a60e94544833b067a128407b40c1809e282c474810b018228dc0148a12818300240278a0b11d2105c029812f02161a8425e80c10f66010c2b58a13005210cc4f284c10056061c50787d7104e101c23281ff085e0a4414e88670a5603b42ff40c1809e1ecc39d89db01fa013c50880c1141e0c7450940fd941612f435088e9064e064409084168183002405d856b06660f4c496404f806e3074004804318aa0bec274800b192a2ed41b78a0d03b215ac0278445069603f40608b991a6a0d945098e03142237c44eb85e108ca13545078d6f111a22444458122825f05cc05f89288183002407e8a0d03b2013c222834b0ad600dc2408a89018204bc507832315060fd407683df053e04b45088a130776075c15e80a50aaa09f41488b170a2903f60278a0d0012282c54480c1025e2a0c1fa80091416010c544832307a615ac133848103b211141a58257026a04b40eb855514221f9404a830503f2069c0fe80fc825f00242b5810d05a103f6101897c818300245068a89064602ec0ec82570ad612bc1da80390e5a030417681cf025e0f52060c4450ad62a0c22989d71425013e0608009009e282c19e833b0ad61afc20080f6809f03041998a0f00120cf419d8a83072e210450681d90f6e23a443e88830862224c0a080c1108223a42088333141e242402785070666283c19e838f0ad6002405480e91421013e0608841066600dc19e833b15060e3c004856b11d21edc02789270b86056c35f812d08020af406b8702809f283c47488831116224c447841112121edc6b78043141a0fc40278c1d18aa0bec274800b192a2ed41b7864f173234d41b28136809f154c35f8949025a100450982bd01ae208c16e80fd0e0606ec027889517ce23240768a11138a24040d94141889e198c35f894900a6100409783d50611030601b8c1d0012010c62a82fb09d2002c64a8bb506de28340608a0b17321edc4748d3506ca177c49385e50216050447487b7107a21f44418191024210e43f78a12828300ac6b78a0f104e220c20881379426064423482791c0637c4091cacd141a120c64a8c6b0c5a22142308c1d05f613a45da86491046088c6c285b5111e08ec45380d11b1a21d437d8b8f1816048c4e4402b83b2095c2b583b110e214b4015803d0a55048e3af82dc82431e2437986f514222682086c3b5001103a600482370ad6284c070c52911f602943a1843907be1ff43e582968183055c00440b384ae05bc29e81208107283c1d8815e805702fc015825701220f1201bc0370636285a01bca1100120304505816d016620f401b8a0d0eca079403a856b0d6602ec33d850909d608dc250852b1436283c04183b1019200c2060c0b3006e283439d89db107a002447481c51786129c0d8863b08422032059c037141a1cec4ed80b314161a8447487b5024502ce2578009076a00e42ce825702de02ec0e781b5034a04ec27c4037942200dc0ec81db0a86284a01bc009006e030450940378996282c34680bb0166014413580370291030607080c114210386004876504ae2844026800900720ed425780e100ce283c18d85f281c305bc0da84a3033d03062aa80850a5a283c3d840858282285a026c019003e008402e403d942e021419e80bd00fa07d410484148013284c04d8a11095e002450b88fb13ae20f401e85f303ca150c1c580e9064a283c50681db0aaa0eb4047804d09960f4c05989fd00a209ac18a8148809b282c474880d05522eac14a82a5022100f6508800903ca283450985f3141e026c2a181db142e275c41e88fb0bfa155404789b3075a1d0c3a08823095e00f408680a50fde0aa45d583810d9a0d6426d8158807b284400481e5141a284c2f98a0f0136150c0ed8a1713ae20f447d85fd0aaa023c1d68743007a10e43fe804d01820f4c12d853f07020f5414188a08183284c0048a171422150c21c8d3501360794506848318aa2e142b682c50bc6237c6358885086e17cc6b8803d009a325423086490d8a0dbc1b287430ffa380c4eb883d11f617f44d98555141e0eb43d581db1046172460e84af0182026c3e188d3055212bc4668a0f1756284400481e5141a284c2a181db115602ac2aa808f052a0a944568a1713ae23ec0a38137027215bc04d87c311a60aa425788cd141e2eac1508295039204a4252803d0daa01341e98c55170a15b416285e311be1b1469086db0b9234d43708b4d1ae222b45098823183a284447d89d701c231ac4428c950f1a2bfc21b84610f5e2e6c2b88911109a11b43ba8b9706b22bbc58c8431177a0c0c17b86b500a60f243c08c0b057600240a94147830217040a540c18f1a2bfc5cd80c1011e201c0a382a917560e0422686408183230c0a888e3026e04a409c87670af612942b785ad0b561dd42368d2118162bbc4888b3306a6) (ReplayFast.packedGroup 6 0x27f4316888508c224445cb8b1914ba361402740419426284426a8e031be236bc64a8025005a31545cd84b9058a13a45da848318d61b0c1b78a0f06ca14a43a187410952172469a8d2115b616d46b78aed0e2a0d8c3b48d85114e29740208daf1ade28445098a0f0a521d0c3a084a90b9234d464a8025005a31545cd84b9058a13a45da8d2115b62bb42da88a714ba13547018df1090631ac361836f06ca1c541b18769004e13ac266862d110a11844888b971b1a28bc069404180860102027c7430e8212a42e48d211a6a2e6c31684d91b5e13546c68a2f01a5010e2e48d211a6a2e6c50584d5061e27f4316888508c224445cb8d8d145e034a020c1d900b900f60ec8315061e017201bc28905321494148402d8e761ecc3c440258086026a004c1d903b6150c5094001942600045088543004a00241da82a9005a1674000803d1422074450681db11da155404240259422000450b8a1311f60094505804f071621b436a80ec8057095c09d82290faa2a4a011c74108e90006508856b004a282c027803700e6058c000829f025a100415e80231336284c06b827d0f5a1fbc1484023804615540048043000210b450783f9026a01cc0ed8257007a00ac0048023000210040968013009e01cc0b1856b004a282c01e860f0c0a2a6c506820508a60e3c04680a8805707e44668092804700042008009008610b4096813500e6076c12b80251416013c213802301fe083c3424023812a283c01e8009119a0c7a000c04f00e6058c0ed856b006e009450587b70012008c05e80bf0742215c295800104da1ff43028a9b00560094505804f00e6002401180bd017e0e8442b860502c600dc00087fd0ad614ac13687b7007a14b45078a1301ae036423e86a309121312015ca6f133e2bc406b82468047013c039816303b600940048a0b007a181454d8075011a01cc0ed8075009e058c00482570ad60094505809f004601041fa807d00aa29bc05d8a0e804701cc0ed8075004a282c027860f141a2a6c30280090086095c2b587b700ba008c010800503d62cbc2cd8099066600ac0418a13046e038205dc7410c3901060b980408133325401b8025173218b460e87930012010c62a88df176a14e4505804f0c1e28342418c6b110a11840dc86051b0a01cc0b18df10f6e283c6b780e90fc6284c7018d350c92229c0688d8d10ea1bec5c78c0b01aa1b2c3ec80e4811b282c3db85550a5a0e4c3f28a0f109e18dc5098823014a1ff42ab8b170fb211dc4bb82db0cad01d60128a0b009e183c5068a9b0012010c12b856b0f6e00f458d859d095e0ed401c84ab01aa0a8c15482ed168a0c441898a0f00ba155428f8899011a0fc41528295023a046c2be8a2100a60f44097837e80bb136c12b821f00b901ce004804304ae009450587b7009e284c039867b00ea1b5c364860b0ffa181443180a503b22c6c2ce84af076a00e406a82a301320b2c15487d70cae155402e4075804a282c3db878880e7009450587b70cd21e2202ac00907620244079800901220094505803d009e027c02a80251416013c04f8009008601f4216852d0a560a240008a1100e601d400483f9008600dc0128a0b0f6e00f402789b7017628345ff8a13148a032c06b8bdf0daa036203aca6f164a076c03a8a0c80e70024027809f00fa010c2168289076209fa02ac0c10cf603ac506854b142628442738055004a013c00486d70d9201cc36a86d310da282a039cb1b00e6268a02ac0ed00a9030625780090122013c01e80c1141a027c2a5892d0ff6032458d803905260b5c17e849c81e700e407140ed8c160e2c04b84b50b5a24ba02acb1b0b3a12bc01c829305ae15341448055026a09c2064ca17004a282c2c88741009e058c004803d125a0f6440640c1942e1cec4ed8403142102ee39d80758c121802012c009004a285c2b582210ad62a24396402580ea009450885f3142502360048b1b007203b203ac08d0a0e0cf41c780090ad600940548a110a0e13b4285833d06760ccc004804304ae15ac02789b707f2148403a825102ba07c44f18aab07ea0a643e2408d801215ac08682d0804b00245078481007a0024046839f1422284c2a181db15120092046c08d007a1cec4ed8403142102361f98a0f001202ec12b83b1012211c45068a11011a076c2938555010a284a046ca0d0012283c01c800901760ec404880c8807b20f4004803d0176210450b856b104e283c1e9892c807b00f450587b70f4a11d44e1403d94161edc45888410012076c41e8a17008600f414f8737141a00ac4138a0e807b270c0048a0b0f6e22c436a85c50f1a18cc2be402b84ae285c2b58a0b0a5a21c4015803d07fe15f453787f910ae19f2027c04f142e03040798741011a22c4085841a811b2844004804f142e03cc3998257011a08a404a81210276076c39d8a0d0456133c2aa858b054a283c3a180c114161edc1fc831f115a22a408589270bca10e43e2819104ca196a046c121011a283a065c14301950236004804f142e03cc39982570e7628343a1874103b6030450587b711d2187408585e5087212bc1da8039000213e40458945023a0232090c0f30012013c50b8a110e661cec50681db04ae0ec43a180c1141623a408584390f8a284c10a80a50aaa03f6047838081e7030450587b7001223a42f286330bb9030602780c1141a)) (q (ReplayFast.packedGroup 6 0x36bc69a811f01e20d8c06b810114b9032e6c28120812712bc0978257007212ac0658a11012a022c04987e50546127c2c782ef02120f54119832c825f00940ec8a110a3e08bc01e8ba5012a024c3f28b14824b283439c8124825b1ec42f1412b804a10b439541298ffa13c2092c1251421049e2e48846824b11cc04b41239a6a1922090cd350236009462a82c7058a0ac446f8df11b5e2ed405f87e306c6035c52e88a70c9218f45c7831b183901fe62a888500fe18f463f8c81030a23e4146411f9a420faa059c1b50165047631687b0805300a451b411b80022852074c2c7097203a460540b5858e179c64a80b501b504466348a0d183a08f42c285cd0bcd04363648c1d0cbe1bdc2e7410b87aa27aa083c82707f622f2080c5b517ed03fe2b8877481cf361407340fd8c46211207ac89312920f52079c52d039503c62da877481df2bbc43a40ed820e047c25e409d98aa0dec04e40e381220efc07140eb9be229741aa80d681d3128c5cd40d79c06284c5088df109aa035a073c6f1070e16d437140e5800236ba070cd711b0a118a06dca0d18d61b7a06cc88500fd011e18a8046803b283c21683e3003a0a2205bc3d91386175203fcc9508c101ee12b813500f501ae1df809104ae00e4216813b00d6008a018c03904ae283c0088091077e10b410c401d83c201fc05b80890a5a007401840a39ae2028a06bc7690da20262058c77f013100ae048802b142d0046008801702990236058808d0d75026605880990d8d0356469870481a71efc09e40d18bd22852037c06f141d033e09480f0819709bc10d40c98136036a060c0250a5e285a00dc33900361f3a05fc53906c900de01b8a12817b307434483bc816302c416640bb813631545c2856d058902e650984d5142102c635c801b0dfd02a600d822680ef006c03b40a38036039a04fc01b0cd9026600d8770811b006c380408780361052041c55d142d01f629b8a1680eb2c4450b4073957a285a036c94b142d017e46e8a1680bb04c450b405591f6285a027c01b0a1d010e3a08a16808318b45cd80b1083d00de2f98a108037006c50a402d9b0a16d45c54027933a01b2011c28507d9007605c83748037006c50687b313b6009c50984af0d5a1ce43f9863880370004012848318aa36bc5098a1109aa3254701802700362e142b685c9107a0b14021883d004a07645098a1111f6009c296808f095e088401b8003003a0a7407a81250e86290442185dd1366096c29f8b4507aa0a6c0118799104620f42ea89d51026238c1fd8b810559008e5e283e30a562fd200eca13104620f44eb8a1111f6007405285d511a61fd404b803b1482238c42185dd10160f0200eca13003a00dc1398003095e009c12c883d1426275c0ec86d70da61b54558877d069a125c18285a109ea0b4c15e84c9009d00760168c6b003600dc2af88f9026604ac0138a110ad2307441e8b8511f6325400e8103024e1104011874114822f7c6058b9b108617743c48ae91366160410880408087283c6b780ef136e0e0c46685b50a520f0c0f18c6b09d234d401d8539110a2ed43708d2108c215c44888775172e218452e83c90ed2283c2da8daf1b0a363451780d31be100de0138221095e096441e8a1313ae076450888fb00aa1b5c36986d515621df424b830509ea0ffc59184c902220604021883d014a025c14e803680870334021834d05a60af40274055804e284c5088025003615a4411883d13ae120c62a88fb192a00b46358055095e009429681d9011e20f450989d7142223ec3a1874115e21684066801d054a25643e583d5052a0d645d584311405015629488430ce609a42ee878b0f122ba45cd89b30422302c3f68aef008217544ea8813101e238c1fd8b81130619642ba404f93da136c41b83b91755010e3a18164808335c400d85c9192a00942418c55170a009c5098a1103b214b42b485e3110a11842b682c511be2ed42fc8aed0a7206e40478c1d104620f46d788fb09aa380c69080cd0702160c39f8b4502ce15443f3800511c60fec69a8bbd14ba15ec4c184990d6a0f245918597178215bc0f3401d992a009462a801b170a15b41628027142628440ec852d0ad2178c46f8bb5090600b4635888508c220f42d08d210b96172469a89110c4614e40dc8551095e023c60e8daf09aa380c2b78041107a1684690802d0b92009462a8daf09aa32542e984a317361a2437d8bbd0d061f9c52e83c90ed2361400e8df08083302c30a804118d62bbc37d869d03922e6c5d588e902cd01065de86830fce29741e48d850ed234d469080a31be1006e013801b0082282c5448ab10a0e0b8a020c02503b20104296894b007f0efc01f404180361b54369841b141e233447488bc803720f400d88e9083e18fc45e401b907a00940ec8a0b008214b400d83d911ba22f43e1803e8037282c0208087004a14b40ec801b085a095c15b8b4515120f8c1ff828e807f095c07e401d9b5e135469a80a28037009c01280411416021c29681d90032006c00e8045020e145c01f852b0086282c0128041010e14b40ec805f056d010e28c80f9019e19d2020cc95004a284c0168c55173612e416284e9176a120c63586c306de282c6f88daf142213547018a0f1ade16d42948d3506ca1d0c3a084a91a42172456d8aed0e2a0d8c3b4804107b20402020c041062a) (ReplayFast.packedGroup 6 0x284c50a8c95004a315418d8c1d05f6237c5da80bf005e05cc14c804f0ac2159c2e48d3500a6283c05284d51c0614b46b88daf0036025c2468a0b1736012c3108d85170a019463580db0446192405180a9173e0e8c1c487590d120912032c7390f661ab44f28a370169006e64a811b004a315418d8c1d05f6237c5da8a11142613547018daf021e23fc34f8129141a036c11186491b0a02a41d1838917da12ea003c11b00a6283c50a8a11142602944118e031ae219ec54283ff080237c404e801b03be0eec59180070d521aac03280950122234c22c8815019501960128a1109aa14b450a8ba5035210bc39b8a0d045612ec08d80251b0a31546d78d35063630740628c9505f6237c05f80db176a03da003c0650236285400d852b005e0a645088a13150a0ffc0ef87f9014a02740128053141e0964257852d012e12344e187391416175402583d9060a132403380f11422046c50980a5142a2a141ff809d00a6283c012852d003614ac14c80970e72023c03284af005e019c0e481df09921fe4182848d1416116440a8c951b0a012c3108b9b0cf60eec5918259104635c404a80790826302c3d38007024103c65d288370486136c17a83e102260d1c07c808680cb046c50a801b0a560a645088a13150a0ffc0ef87f9014a02740128053141e096433d88230a5a0efc3e183b906ee204c40a8811060a1324078811b00a6283c3e18377102a0efc5088a13142a2a1400d83ff03be0eec33d88230d521aac03280950195019608d8a1114262854542801b07fe077c0298a0f09921fe418280250f860ddc1dc80a5013a09642968ba5035220dc03240f1812e270c39c85d5106e238c5d280ad012a050c2098b810c35032e2098b510c8d006e508811b1426029450a8a8507fe02740128053141e096433d84af0a5a0a7400d8089174a032c3e183b905c20ddc32a8813102206a430d806512b6151c41b84bf060a137c0be817b065d032e64a811b142a014c50783ff1422284c052829d004a2a1418d809d01ea022429681a9085e1cdc50680cb174a08ac62a8c1d05f613a4354833906e20a8c33d8d3506e636143fe8df109aa380c6b88daf01e225dc30d8959176a12ec05f80db01ef088c32480a881eb046c14e865481e30c6c2e480250a5a2e944118a15020603543d98a37154e2d8c5ed40d58236009462a8c1d05f6002c50884d51b5e2834274822b04622ed41b786e10196036c11186490152366c25d889d112e2564348883a819718b42f18b9902562e12003c4a51036001a062c62d0bc62e6435f8b84816b00944d3860d012a1dcc1188ba4813b28542578a131422076c0ec81e1141a1ce43fc87b30d5a1ff40aa8496809f014c507852d009e0cdc19c80f680a7046c22c811b004a014c18d80b511d2285462a8b9b09720b1408e88e71a6a16d44098807102a0314241803d1b0a32543e980bf18d6036c701811b004a315425c82c5142a047446f8bb5044602e45098a1108ba36bc6f8809d01521e844018252818b046c3e98a0c816b046c1ed409d94221fa446484c316ca190c3ec885d0c2d019640288071422283439c86ad096e08fa029c11b1192209c45e8065142603d4617802518aa0c6c60e82fb142a2e1409688df142211740058053063235bc4748aad173603546058b8f0c4e02741b78365024603c2032c0530236284418c88c9104e284c41180650e1a1c4c388870f07e20e4c28d89c503e62ab41fb880f054e05fc3264065942628443f48c0b00ca050c0628c95142603d4617811b00a635bc50885b50e3a1c5c06580530e3a32540128c550636307417d82c7142603d461785e711be2ed405f8d6f027202d2065c64d101e1dbc5cd80ca818b03144bb88170502164a062ca1301ea32540128c550636307417d8c0b058e30bc2f388df176a02fc0298d6f1422031413d87190e42193409c80b4818b046c50883191192041a05ac1090236009462a8c9501b6284405288c9104e18f405a8b8f0ffa2e6c1d788e9018a134c3ee84b70fb21a4455340f58236208c0298a1106322324413871b0e461c7c39283f10726146c4e283fb07ee203c326817f09a1019608d825700a6284418c88c9104e2854032871b0e461c7c39283f1072627140834053804a31540298c0b058e0b1450a80f511d22e6c08e88df186235bc18d8c1d171e189c2de8125024632542d94125804a31540298c0b058e0b143628a1501ea23a45cd811d11be0c6c60e8b8f1862189c2de836f06ca35bc07840f582360f6a06acc0b058e30742f3802518aa2e1430a8627192a16ca029c11b1192209c3648a1301ea046c5088a130d92209c1ec88e900a600f421285ef0f4216dc34980d481eb23044038125025e03d401e412f9422046c21285ef0f4216dc34984e080a728444bd86c9142a1ec43f488c9141a04943d986ad100e11fc2d7870900a61a5c40e4109824603c6078809281eb046c2ac4093823636bc6f8836301ae040452e403d942a00f450a8a0b007212bc0498d6f077e1ea409540939be2285408d802518aa2e6c25c82c5023a237c64a8bb50a720d942da8daf1b0a1f8c1b180d714ba040409180db1a6a1f4c08f403d94162334413802504ae0764508830f062a00f45a285550212024c1c981af01e9042608d8a15004a31545cd84b9058a047464a853911be2ed41b28d6f1be2))) (q (q (ReplayFast.packedGroup 6 0x244024826b0eca00dc0a781d50a622d240104037800e003c26580150eca0f9402d804b0012169401280a1045a042c2ea402187aa006c4fe400d800e284401e8058800f001c0008a14800f28446d780371a6a172404d8c5501761e0c0068d21007613a436d86e11ae2001c5068483086e00bc0708c9508c224445cb87e701d500360098a131422003c02d8053004200345134005800a051202dc00507f900de0028036805700140154059800a021202ac00503a1014e0028680809f0014041404b800a02aa021c0050a8501060028194807b001403e403b800a079201ac00500b6285a018c005032d00b600287f6805300142724027800a01d2012c00500e500860028abe803f0014036401d800a00ec50b401b800a017a00bc00500b9005600282e6802700140a24011800a1062007c00500a900360028042801700143934007800e2e6c04d8c550016302c006800517360ba4635400d8b0e2212005c09b18aa2e141a08885000a284c508805507fa31ac20c86810d1e037a003c0051422003400580071416003c002826b142a284c2af8a11175e2eb433c87d70232257c02a83fd099601440a4830f060e0d62007c0051422026c62a862d110a0794635400d83ca2832005c005013631545088b8502ea22140f28c6a800f026c62a8b8512d2085c2518c0a800b046c002800b1492282a002c00b1416284c0098005004a283c29688e9142a001c01f8a0d10c615fc0144005941e046c0128c5500162e6425c82c50d8a001c6908b85141625a40ba88df0db635c46c28005142a36bc64a85c904e62ed400680cd0ae2082c6f888a706c6297406b400b8636002a006c5db0b96039a005c005000e348469a8911001a172408d802518aa307400582fb170a178c46f86db192a07345da85cb0c4600446d7800f14ba0f2406b400f9b0a049a006c00d142a2a24007400d8236209c00688e9119a22f2009c1db03b2218a006cc95004a315460e82fb173618b446f8bb50019004642280e0801b001c69080050b96102c2ed8a151422046c6d78d350b922a244888623001e03f4006801503c237c4080836314ba00440128034802335bc5978b9701ba00b43c3877f011900365088a1309aa380c003800d0b92348420585db000a34d448885cb01fa16d450a811b04ae36bc01e8a0d00c60f9c6b78d8500ed003e0128a0f00220efc00e400d800e00940028a331a42102c2ed800d1ade03fc2b881050062024a006c0250116008400f80070072095c50a83bf085a181c01140059422009462a800514162e6c0068c0b001e0ac40098a0f104e005c64a831b183a2e3c31e817711f2236400d8257119a033c5ab859b0aaa013200dcb8501f602f200bc0051736003460582b1004a28545058007095e31545068c69110a325403f846101922e3c4b88039183a02cc0b7819f0356029a009c0051736003460582b1004a0c6c60e8b8f0026005c0028b9b001a302c18d8c1d171e282c01280070a5a0ac40078a1518aa023c64a863d02ee23640e480fb053602f44e98b84802f31a464a807e802731545068c6b09060362006c31b004a31540028b9b192a18b403180da800b004c0068005000e348400b85db0036380a00bc0071a42102a009c11b149235c2006c00d170a16d45078a15000e009462a80cd0416009c64a801301b500363db85b5000e00940088a0f142a10b400685b5141e0094003852d1b3636641618a1503b2005a006ca0d001a0a141db80cd0415003601c82570b6a283c071802701da082a002c0050082046c0ec800d1492283a002c02518aa31a464a8bb501d20c6c1628c1d022200140404041804a31545c280bb0026237c64a8bb4803702e400d8df0806b01ac079402f9a6a047a00dc007023636bc69a811f0eea0d8c3b4801a804f199c069401b823636bc04c877f15ee29746c288a6802f024412b80cd004d004e18d85e2801b285400380250a5a00fa003ca111426029400381db03b2283439c8012800f046c0128c551422284c18d8c1d05f6001c50a8c951a6a014c50784af014a1354701852d1ae236bc02785670ac20034008833705262e146c28087056a234c22c85e3088a201c40a88df017e2ed400b810f0d5223fc2df81290ca2283406d895912b6088c3248df1015212ec00d8313038d006e1d184bb106e04ec05640178236014c012800d0022116440a8807141e14b419b806f142a0a4c0038bf30392234c6c2804f0ac2159c5098c951ae21954246873914162e6c05b801b002e0054257824109b608ac02c8035097e06843d4401b974a02b404a807914a6191c6058b45022a0484001804500d1004e4df8128801b046c50a8007009e15842b3802518aa2844509831b183a0bec64a8d3500a6283c05284d51c0614b46b88daf001a0a7c009842d026a03445c284bf11a6116432a85e3100e205439c806511be02fc24680ad090608bc41b8c6b01b62ed45058b9b1b0a0e8c32481170fc6027c23680ee801b046c0068289053a195408d8a111426285464a802518aa0c6c60e82fb014a0034144829d0ffa010446f8bb500a6283c29683e301120dcc6c280bf174a172469a882309aa380c6b88daf02061aa447f81a90252283406d822b044619246f880d5015223444bb84bb06ee2564408861a801b001c50a831b001a034406283bb097e37c4003811b1422) (ReplayFast.packedGroup 4 0xe50880070eca000c505800903b6285400087b1141e004c00f803f006a155401640039426001c0068a0f077e000a006ca1300522842004ca1300862842002c009000e285441c800111a628440218005003900265088007001e004c0608029141e00ac0038a150052283c149829b0026012c0138017001e000c50a8009001a00a4507801300960a6c14980c10aaa361460e803109e6315417d84e9192a2ed41b783651ae2172469a86c9021a036c111864901ce2b4c00387bb0f6e005426d8295043a133c03080710509005e03d803904ae008a00ac007142a1a346d780150036033200ac0070566015c022805b142a27cc07586a30f7900360ed854d00820a4c5074009800e05cc55b4003801a001c50a8a110996031c02482a300260154014804b0086283c2aa82930012005c001800704d600644a4821d068e053c2424003802a09740038a110012004c02580270aaa00a4507805b001e132c0288765004a1694026899d09b6008408581ed000600cc09f87d705ae12c40274015800e28440048013009615540148a0f00b6003c26580510eca0a541ea80210216000c1598033008e070c09f87d705ae0f3c1eb80af0cfd003650a8a11000e00343d88a0f002a274a00bc00704d608ac20680171805005600387b1141e095c003801500aa)) (q (ReplayFast.packedGroup 2 0x95c0088a0d0a7e35c40728003183a315417d84e9090631ac6f88d35018600fc27c855506b628cc4a48b990cbe221421b802f01c20d8c6f88a111b0a01644538e0514ba2bdc3b687c7016100260028a1500022922002c007002228345058a13000a284c0148a10800b283c1df80048007000c506803b1421) (ReplayFast.packedGroup 1 0x8a110086284a000c005142a000400f80070012283c50a803913a60efc25781db0016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000400088040000800800024000000000000500040a4000420200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000400088040000800800024000000000000500040a4000420200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000400088040000800800024000000000000500040a4000420200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 58, 74, 77, 79, 86, 100, 102, 154, 157, 175, 187, 206, 215, 219, 234, 250] 0x4000400088040000800800024000000000000500040a4000420200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j17.mp hpred)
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j8.mp hpred)
