import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1c631461883)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1c22844f891) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e635469893)) (.fork (leaf 0x2022043c841) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1e62d4598a3) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1e61dc3a873) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023c4748b1)) (.fork (leaf 0x1da2f4568ab) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1be36c6585b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xda1ac1682b)) (.fork (leaf 0x17e2f45d89b) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1a232462889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x16e2a4538a3) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19e2444788b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x72064)) (.fork (leaf 0x1ee2dc59837) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf21dc39867) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x2023846f8a1)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x1ee35c5b897)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x19e324638c3)) (.fork (leaf 0xf21a432849) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1de39c71867)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ba3646a855)) (.fork (leaf 0x13623445883) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023fc78881)) (.fork (leaf 0x1722d44a835) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x19e32c6384f)) (.fork (leaf 0xfa1d439865) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f63cc71873)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ba3546685d)) (.fork (leaf 0x13225c4a889) (leaf 0x10de14266))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xbe16c2784b)) (.fork (leaf 0x1762cc5583b) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ba3346584d)) (.fork (leaf 0xe21bc35867) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1da394668ad)) (.fork (leaf 0x1d22a452889) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x16228448889) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x19222424809)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e2344668c9)) (.fork (leaf 0x1021e42c839) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1e22c457891) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1d2394718a5)) (.fork (leaf 0x13e26c4781f) (leaf 0x11862926c))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x1ea3946a8c5)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1aa334628c3)) (.fork (leaf 0xe21a433829) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1c629451883) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1e636c698c3)) (.fork (leaf 0x110a1f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x110a1f)) (.fork (leaf 0x1e62dc59893) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1de37c688cf)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x15a2944682d) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x16e27c4c897) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1f62f45d83b) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x19e3346588b)) (.fork (leaf 0xfa1b43584d) (leaf 0xc658523e))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1f23a472869)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x19e2bc4780f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1a233c66851)) (.fork (leaf 0x1ee1dc33837) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1622bc56891) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1e639c718c3)) (.fork (leaf 0x14227c4d81f) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x17a2ec568ab)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(conC h 7 (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xda1ac2582b) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ba3544a855)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb615429843) (leaf 0x20238460881)) (.fork (leaf 0x1722dc53897) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1de33c6384f)) (.fork (leaf 0xf21d432855) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1622bc4782f) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1b22844c889) (leaf 0x110619430))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x2023f44087d)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1da3346284d)) (.fork (leaf 0xfe1bc3582f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x15e2b45582b) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1c23646a899)) (.fork (leaf 0x16625c49883) (leaf 0x131832))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x13e25c0f817)) (.fork (leaf 0x1722dc4c839) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021fc3783f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1622b448831) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1da3a472865)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x1be36c6b8d3)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1c632c61883)) (.fork (leaf 0xd219c32849) (leaf 0x11a804))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1de3a4738e3)) (.fork (leaf 0x340380600a113c2704c020) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1b635c69853)) (.fork (leaf 0x18622c41803) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1762dc59893) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a233c6588f)) (.fork (leaf 0x1e61dc39853) (leaf 0x123896))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ee3d479873)) (.fork (leaf 0x1622b45282d) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1b634c4d85b)) (.fork (leaf 0x111195) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1622bc1882f)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d236464889)) (.fork (leaf 0xfa1b435865) (leaf 0xc4581300))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x15e27c4788b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xb215429845) (leaf 0x610a212422843084)) (.fork (leaf 0x16e29c4b837) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1a233c668c9)) (.fork (leaf 0xfe1dc39837) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ce394718c3)) (.fork (leaf 0x11219b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x1da394568a5)) (leaf 0x17a2ec5683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(low h 80 [79, 78, 76, 96, 112, 16] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(bitC h 12 1 2 (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ce33c648c7)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ce38c53867)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3646a895)) (.fork (leaf 0x19623c45883) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2023e478881)) (.fork (leaf 0x16a2944a835) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1de33c6588f)) (.fork (leaf 0xea1cc32835) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1e634c59873)) (.fork (leaf 0x1622bc5382f) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1422644a889) (leaf 0x134838))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xea1cc2a853)) (.fork (leaf 0x1f62ec5589b) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ba3446688d)) (.fork (leaf 0xde1ac3384f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1da3345686d)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1c23646b8c9)) (.fork (leaf 0x12e25449883) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1822e45b839) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e234466891)) (.fork (leaf 0x1021f43a86d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ea39471865)) (.fork (leaf 0x17e27c4781f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xee1a433827) (leaf 0x1a233c668cb)) (leaf 0x1fe2fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d21e434867) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1d239c63867)) (.fork (leaf 0x1662ac51883) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1aa34c62855)) (.fork (leaf 0x15226444809) (leaf 0x12c828))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17a2e45a835) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1de3446784f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f63dc79873)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xda19426845)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b633c658c3)) (.fork (leaf 0xda1942682d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1722a453889) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1a224447889) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x18620c21803)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e234467891)) (.fork (leaf 0x1021e43b869) (leaf 0x128820))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1181e3)) (.fork (leaf 0x13e26c4b88f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1ee3cc5b8b3)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(bitC h 48 1 5 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x19231c62889)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1d239c72869)) (.fork (leaf 0x10e1a5) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x19a2b44888d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x87)) (.fork (leaf 0x16e2cc53897) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1be33c4784f)) (.fork (leaf 0xfa1d432835) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1f23d4798e5)) (.fork (leaf 0x15e29c4782f) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1b627c4d893) (leaf 0x11161b434))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x1be33c4f88f)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xde19c2782f) (leaf 0x122814))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1762bc5588b) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1b23544c859)) (.fork (leaf 0x16a2644a893) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x15a29416825)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b6354698c3)) (.fork (leaf 0x2022043f861) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1ea39462865)) (.fork (leaf 0x1822844f899) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1ea3cc728e3)) (leaf 0x2023045c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c631c61883)) (.fork (leaf 0xe21a433865) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1822844f821) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x12622c41803) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1e62d459893) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1e61d439853) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1da2b45582d) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1be36c4d85b)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xde1ac1782b)) (.fork (leaf 0x17e2f45d83b) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1d232462889)) (.fork (leaf 0xe21b43584d) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1d239c54869)) (.fork (leaf 0x16e2bc548a7) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x19e27c4888f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x101153) (leaf 0x79072)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xf21dc33837) (leaf 0x12781e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x1f636c5d89b)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(filled h 56 (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d21a432849) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1b235462895)) (.fork (leaf 0x13623c45883) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x2023f478881)) (.fork (leaf 0x17a2d452895) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1be33c6588f)) (.fork (leaf 0xfa1d439835) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f63cc59873)) (.fork (leaf 0x1622bc5388f) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1722644b889) (leaf 0x10e615266))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1762cc4d83b) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x19a32c4684d)) (.fork (leaf 0xe21bc3582f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1da3945686d)) (.fork (leaf 0x1d22c454889) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1b235c6a899)) (.fork (leaf 0x1a22c448889) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xba1340e80d)) (.fork (leaf 0x1822e45b8a9) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1c234466891)) (.fork (leaf 0x102a03) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1e22c457831) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1da394718a5)) (.fork (leaf 0x1be27c4d81f) (leaf 0x13783e))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x1de39c678c7)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ca354628c3)) (.fork (leaf 0xf21a433849) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x16629c51883) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x15224444809) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1e62ec59893) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1be3446784f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x124818))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1da2f45682d) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x133836))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e2ec5589b) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1b6334658c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xc758723e))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1d239454869)) (.fork (leaf 0x15229c52889) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x14224447889) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xea15429815) (leaf 0x12620c09803)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c234467891)) (.fork (leaf 0x104177) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1622bc56831) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x3c43a8730e41c630851062)) (.fork (leaf 0x14227c4b81f) (leaf 0x13683c))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1722dc5a8b3)) (leaf 0x1822fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ce35c678c7)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ca2b452825) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1aa3144a855)) (.fork (leaf 0x19a2444688b) (leaf 0x12e82c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x85)) (.fork (leaf 0x1722dc53837) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1de37c6788f)) (.fork (leaf 0xf21d42a835) (leaf 0x12689c))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15e2ac5388f) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1be35c6789f)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x1da3345688d)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1da3746684d)) (.fork (leaf 0xfe1bc3384f) (leaf 0xced96242))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1de39c678af)) (.fork (leaf 0x1762b45588b) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1b235464859)) (.fork (leaf 0x1a626c49883) (leaf 0x105603262))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x7a0d416825)) (.fork (leaf 0x1822e45a8a9) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ae35469893)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1d239462865)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x1f63cc6d8d3)) (leaf 0x2023045e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x19a324628c3)) (.fork (leaf 0x1d21a433865) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1d239c71867)) (.fork (leaf 0x14e29451883) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e635c69893)) (.fork (leaf 0x18624c41803) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1762dc59833) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a233c6388f)) (.fork (leaf 0x1e61cc29833) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f63d479873)) (.fork (leaf 0x1da2f4588ad) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b632c4d85b)) (.fork (leaf 0x16e2644b893) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1f62f45d89b) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x19e334658c3)) (.fork (leaf 0xda1ac3282d) (leaf 0x11f80e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee3646b897)) (.fork (leaf 0x19e2bc4788b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xba15429845) (leaf 0x640a813024043084)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1e2344678cd)) (.fork (leaf 0x1ee1dc39867) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1622bc568a9) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1e6394718c3)) (.fork (leaf 0x14227c4d88f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x1de39c578a7)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ae33c638c3)) (.fork (leaf 0xde1b43584b) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ee39c53867)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b23544a855)) (.fork (leaf 0x19626c45883) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x2a03403805109c13024010) (leaf 0x2023c470881)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x19e32c4784f)) (.fork (leaf 0xea1cc2a835) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1de2fc588af) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1b22644a889) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x2023c440871)) (.fork (leaf 0x1f62ec5583b) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1da3446684d)) (.fork (leaf 0x1de1bc35867) (leaf 0x121892))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1e23bc738af)) (.fork (leaf 0x1762bc568ab) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1b235c4c859)) (.fork (leaf 0x16625449883) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xba1540e815)) (.fork (leaf 0x1722dc54839) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1a233448851)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x129822))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1822c456891) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ca38c62865)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x1ba36c6a8d3)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 56, 8, 104] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d21a433829) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1de39c718c7)) (.fork (leaf 0x1c62cc51883) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1922a444809) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1de33c658c7)) (.fork (leaf 0xf21d439855) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10d613266))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xde19c27847)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x19a32c6288d)) (.fork (leaf 0x10316d) (leaf 0x120810))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1622a452889) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x16224446889) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1322240c809)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1a233c48851)) (.fork (leaf 0x1021e434859) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1822c457891) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x13e26c4b81f) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1ba354668c5)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(bitC h 53 0 1 (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1b232463889)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1171a5) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x13e2444788b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x4f01e)) (.fork (leaf 0x16e2cc53837) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xea1942a835) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x105145) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1b627c4d88b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x1ea3545a895)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1021c436869) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x2023c4778e9)) (.fork (leaf 0x15e2ac4582b) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1f63746d85b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xde19c17827)) (.fork (leaf 0x3703e0600b91682a04c038) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b635469893)) (.fork (leaf 0x2022043c871) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x2023e4748b9)) (.fork (leaf 0x1762d459893) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x14227c4c821) (leaf 0x11f637270))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xb0d5a2b2)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 85 [87, 69, 21] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 92 [90, 96, 84, 76, 124, 28] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 0 2 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x19631c61883)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x14227c48821) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b635c698c3)) (.fork (leaf 0x20220430841) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x16a2cc51833) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xea1cc29833) (leaf 0xd259d338))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023c4688b1)) (.fork (leaf 0x15a2ac4682d) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1aa2d44a815) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b232462889)) (.fork (leaf 0xe21b435865) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1d239c64869)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x15e27c4888f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x7506a)) (.fork (leaf 0x17e2dc53897) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf21dc39837) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x2023846c8a1)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x17e2ec4f89b)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ae324638c3)) (.fork (leaf 0xf21a432829) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ee39c71867)) (.fork (leaf 0x16a2a4528a3) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x19623445883) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xc214427849) (leaf 0x2023fc60881)) (.fork (leaf 0x1ea2e45a835) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1de37c678cb)) (.fork (leaf 0xfa1d439855) (leaf 0x12581a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f63cc69873)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1422644b889) (leaf 0x10de14426))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xde1ac2784b)) (.fork (leaf 0x1f62ec5989b) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1da3346584d)) (.fork (leaf 0xe21bc3584f) (leaf 0xca58d240))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1da3946686d)) (.fork (leaf 0x1722c454889) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1a228448889) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1722dc5a839) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1a233464851)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1622bc48831) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1d239471865)) (.fork (leaf 0x17e27c4d81f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x1be35c678c7)) (leaf 0x17e2ec5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 103 [101, 111, 119] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d21c434867) (leaf 0xb6565234))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1de3a473867)) (.fork (leaf 0x15629c51883) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e636c69893)) (.fork (leaf 0x13224444809) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1be3446788f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ea3cc69873)) (.fork (leaf 0x17a2b44682d) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xee1cc1b833)) (.fork (leaf 0x17e2ec5989b) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x19e3346584b)) (.fork (leaf 0xfa1b43582d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1d239464869)) (.fork (leaf 0x16e2bc53827) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x12223c46889) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x11620c05803)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1a233c64851)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1e639c718a3)) (.fork (leaf 0x14227c4b88f) (leaf 0x115623444))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x17e2ec578ab)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ae31c61847)) (.fork (leaf 0xde1ac2582b) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ea35462855)) (.fork (leaf 0x15a2444688b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x5)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x19e31c4784f)) (.fork (leaf 0xf21d432835) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1de2c45782f) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1b22e44c889) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x2023fc4087f)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x19a3144684d)) (.fork (leaf 0xde1ac2782f) (leaf 0xce595242))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1762b4558a3) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1f23646a8c9)) (.fork (leaf 0x16626c49883) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x14227c1081f)) (.fork (leaf 0x1f22e45b839) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021fc2f83f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ea3a472865)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x138840))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x1ee3cc6b8d3)) (leaf 0x2023045e8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xd219c32829) (leaf 0xb4561234))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1d239c718a7)) (.fork (leaf 0x1101a1) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e635c698c3)) (.fork (leaf 0x14624c41803) (leaf 0x12b826))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1de344678c7)) (.fork (leaf 0x1e61dc39833) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f63d4798e3)) (.fork (leaf 0x17a2c45688d) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f636c6585b)) (.fork (leaf 0x13e2644b893) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x720dc1a833)) (.fork (leaf 0x17a2ec5983b) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xda1ac3284d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1e23a472869)) (.fork (leaf 0x16e2bc538a3) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b235c63897)) (.fork (leaf 0x19e27c4788b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x2402803004003004)) (.fork (leaf 0x1ee2dc53837) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1c2344678cd)) (.fork (leaf 0xee1cc33837) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x101147) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ce394718a3)) (.fork (leaf 0x14227c4d897) (leaf 0x114621440))) (.fork (.fork (leaf 0xda19422825) (leaf 0x17e2dc578a7)) (leaf 0x1822f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ce35c648c7)) (.fork (leaf 0x104169) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee39c63867)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ea3646a855)) (.fork (leaf 0x15626c45883) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2023e460881)) (.fork (leaf 0x1ea2d452835) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1de33c6584f)) (.fork (leaf 0x1ea1d439865) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17e2c45788f) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1722644a889) (leaf 0x1348b8))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x20238440861)) (.fork (leaf 0x1762ac4d83b) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba3446684d)) (.fork (leaf 0xde1ac3382f) (leaf 0x121812))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x15e2b4558a3) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1b235c64859)) (.fork (leaf 0x13625449883) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x7a0d40e815)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e234466851)) (.fork (leaf 0x1021f43685d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1622b454831) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1be27c4781f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x1b235c6a8d3)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ca354648c5)) (.fork (leaf 0x1d21a433849) (leaf 0xb8569236))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1d239c53867)) (.fork (leaf 0x1c62ac51883) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x19226444809) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1722d452895) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1a233c4784f)) (.fork (leaf 0xf21d439865) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xea1942a845)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b633c6588b)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xc8589310))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1d22a453889) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x14224446889) (leaf 0x130830))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x12222408809)) (.fork (leaf 0x1822e45b8b5) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e234467851)) (.fork (leaf 0x1021e43b859) (leaf 0x1288a0))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1622bc54831) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1be27c4d897) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1f63cc5d8b3)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1a232463889)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x10f1a5) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x19a2b44680d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xe615429813) (leaf 0x4e01c)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfa1d42a835) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x102145) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1de2bc5382f) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1be35c4f85f)) (.fork (leaf 0x17627c4d88b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x1de33c5788f)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x108a0f) (leaf 0x122894))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1de33c5786f)) (.fork (leaf 0x1762bc5582b) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1be3746d85b)) (.fork (leaf 0x1aa2644a893) (leaf 0x106605262))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xea1941a825)) (.fork (leaf 0x1f22e45a899) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x2022043e879) (leaf 0x12a824))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1762d4598a3) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1c22844f899) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1ee3cc738e3)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1a632c61883)) (.fork (leaf 0xf21a433865) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1c22844f821) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1b635c69893)) (.fork (leaf 0x14622c41803) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1762dc598a3) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1de344678cb)) (.fork (leaf 0xee1cc29833) (leaf 0x123816))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x17a2c4568a5) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f636c6985b)) (.fork (leaf 0x10f195) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1622b41882d)) (.fork (leaf 0x17a2ec5989b) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1b234464889)) (.fork (leaf 0xe21b43582d) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be3646b897)) (.fork (leaf 0x19e2bc4888f) (leaf 0x12f82e))) (.fork (.fork (leaf 0x108153) (leaf 0x2102202402803004)) (.fork (leaf 0x17e2dc4b837) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfe1dc39867) (leaf 0x12789e))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ea3cc72875)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1e639c728e3)) (.fork (leaf 0x3342e84f09c1362484501a) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xea1b432825) (leaf 0x17a2d4568a5)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 93 [94, 89, 77] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 93, 13] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d21a432829) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ce38c63867)) (.fork (leaf 0x16a2b4528a3) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b235462855)) (.fork (leaf 0x15623c45883) (leaf 0x12d82a))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023f460881)) (.fork (leaf 0x1ea2f45a835) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1be33c6584f)) (.fork (leaf 0xea1cc32855) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1e638c59873)) (.fork (leaf 0x1de2c4578a7) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1b22644b889) (leaf 0x10e615428))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xba16c2a853)) (.fork (leaf 0x1f62ec5983b) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1a23346284d)) (.fork (leaf 0xfe1bc35867) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1d22e454889) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1b235c6a859)) (.fork (leaf 0x340580a012223846010) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1822e45b899) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1c234466851)) (.fork (leaf 0x104a07) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1822c4568a9) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1da39471865)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1378be))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x1ee39c6b8c7)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1aa334648c5)) (.fork (leaf 0xf21a433829) (leaf 0x11b806))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ee3a473867)) (.fork (leaf 0x1c629c51883) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ba35469895)) (.fork (leaf 0x19224444809) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x2023f47d8bd)) (.fork (leaf 0x17a2d459895) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1de3446788f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x124898))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f63dc798e3)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x16e27c4b893) (leaf 0x10c611266))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x20230440841)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b63346588b)) (.fork (leaf 0xfa1b43282d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1622a453889) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x16224447889) (leaf 0x1005f925e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x14620c11803)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1c234467851)) (.fork (leaf 0x106a0b) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ea3545a875)) (.fork (leaf 0x1822c4578a9) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x10d1e3)) (.fork (leaf 0x1be2844f88f) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x17e2ec5b8b3)) (leaf 0x1822fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(bitC h 48 1 0 (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ae33c63847)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1d239c728a9)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x19a2b44688b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x7)) (.fork (leaf 0x17e2dc59897) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1de37c6784f)) (.fork (leaf 0xfa1d432855) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1de2bc558a7) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1be35c6785f)) (.fork (leaf 0x17627c4d893) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x17e2bc4f88f)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ba3344684d)) (.fork (leaf 0xfe1bc3382f) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1de39c5786f)) (.fork (leaf 0x1762bc558a3) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1f23646a899)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xda19416825)) (.fork (leaf 0x1822e45a899) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ae35469853)) (.fork (leaf 0x2022043f879) (leaf 0xeadce252))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x112a23)) (.fork (leaf 0x16e2d459893) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1d239452865)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x1d239c728e3)) (leaf 0x2023045c8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ca324628c3)) (.fork (leaf 0xe21a433849) (leaf 0xb5563234))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x16629451883) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1e635c69853)) (.fork (leaf 0x18628c41803) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x10ea1b)) (.fork (leaf 0x1e62dc598a3) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1a233c6384f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x17a2b45288d) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1ae2644b893) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xea1cc1a833)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b633c668cb)) (.fork (leaf 0x1da1b435865) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1be35c69897)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1a233c66891)) (.fork (leaf 0xfe1dc33837) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1822c4578ad) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1e6394718a3)) (.fork (leaf 0x1be2844f89b) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x1622bc568ab)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ce33c638c3)) (.fork (leaf 0xde1b43582b) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea3746a855)) (.fork (leaf 0x1962ac45883) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x107151) (leaf 0x2023c460881)) (.fork (leaf 0x1722dc598a7) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be33c6384f)) (.fork (leaf 0x1ea1d439835) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x17e2c45782f) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1be36c6789f)) (.fork (leaf 0x1722844c889) (leaf 0x110619268))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x2023e440879)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1a23344684d)) (.fork (leaf 0xfe1bc3584f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1e23bc678af)) (.fork (leaf 0x15e2b45588b) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1c23646a8c9)) (.fork (leaf 0x13625c49883) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1f22e45b899) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021fc3b83f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1e22c456891) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ca38c52865)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0x1ea3cc6a8d3)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1aa33462845)) (.fork (leaf 0xe21a432849) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1de39c718a7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ba3646a895)) (.fork (leaf 0x11e23445883) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1722d452835) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x19e32c6388f)) (.fork (leaf 0xf21d439835) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1f63cc718b3)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x10d613424))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xda1ac2684b)) (.fork (leaf 0x1762cc5589b) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ba3346588d)) (.fork (leaf 0x10616d) (leaf 0x120890))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1722a452889) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1a224446889) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x15222414809)) (.fork (leaf 0x1722dc5a899) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c2344668c9)) (.fork (leaf 0x1021e434839) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1822c457831) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1d2394718c5)) (.fork (leaf 0x1be27c4d88f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1da394668c5)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1d232463889)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x15e2a4538a3) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x15e2444788b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x5d03a)) (.fork (leaf 0x16e2cc4b837) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ea1d432835) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x2023846f8d9)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13583a))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x1be35c4f897)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd159b244))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023c4778d1)) (.fork (leaf 0x1622b45588d) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1aa25449815) (leaf 0x107607262))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xee19c1b827)) (.fork (leaf 0x1101b9) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e6354698c3)) (.fork (leaf 0x2022043c861) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xda17426845) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1822844f891) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xb155b2b4)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(bitC h 27 1 1 (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 0 3 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x125a19bc497171e123a19ac69b02b61a62198c4ad09250cbe5a284cb05b50c3e578830e865b1b3c36343298d9e1b4c5a843279e561034796432394f610d218fc8c51776230a18ec87b17d221e2189cf81040e3e0a187c6510e990c2e32581ee860f26a44ac4301919623345a842fd828207ca17dc699179e1a5a179c82d11750b96534843685b72d140d082da85c322f45f488ba85bf058416542db8952125216cc20709c50446088863516810b5e0f982cb104e230a033cb4107aa0f74033840903e1068e4a881a312ad0b5609083f885a7193435f42d190622542167c95917ce255a166c8bf17ca230a165c8cf119207ca164c539119e21fa15fc4cb091d0af64d189ab16a10ad64b082b48577265c4c98b5085730e5c1bf82b7867a0cfc0f64299853224f415ac96503e50ace361846d087d0ac63648bcd0d850aa626584cd0ea50a7e06d80dd03e10a7656b8494853723c447a81ee853324e40d4893c852b0cd419881ec85170cec19c81ec85130c7418f81f0850f3e8c7d9423b84763832142c23b1c150a0e11d8e08850308ec703427f8476381210bc2171a4909ee10b8d2284f3085c6904277842e347a13ac2171a3908a61148d1684e708a468a42638452344a130c2291a21097e1148d0e846708cc67c425d846633da12dc23319e909661198cf284af08cc678423f847e327a12ac23f1939094e11f8c9a84a308fc64c422d845a320211bc23718e1093e11b8c6e847308e4631422584723182110cc5304420894622424d84423102125c2df087d09263648bbb0d8d00f659d803d014d091e32386c6848b1b34316869e8487206451a884a8483034459e423b9c020004701423591ca23a45a8423399da07ec67742299a16194c686422399f62de467e421d9a4e19c469442179a3207fc68d400b9946002c11e823f19aa085c6488c9f195e002c66b8cb5197d085e6638cc5190e2dc4644400b8482090c11f8ca1047a324c11d8c85046e31dc11a821d044608a4119821700163ec47d78c068017002c60a4217842e308a119c233185908a61148c3a8447088c625421d843a316a11ac23518d1090e6518cb2848332d46614221844230bc0fa8c3084430884619423f992a07f464b423d845a08ec641422d847a08fc11682250442315462b8c4f1886311461f8c33017a30c211fc23918c908f611b8c72847708ec11c823518cd08ee11b8c74847331740018c5e846f31ac0fc8c6c846b08741168c58843b088c10e8c48844708a41118c38845308cc1148c2a846708cc11a8faf1f5a301211ac00b182508ce10b8c20845b08741128c46843b088c10e8c36844708a41118c28845308a41168fad1f56300a116c00b182108a610b8c1e844b08741108c34843b088c10e8c268447088c1128fab1f523002112c00b181d088e10b8c1c84430874612822104463e9c7d28bfc8447002c6054221842e306210ec21d04423ea47d38bfe8443002c606421d9836085e59b8c1680172ccc604400980122ecc005420b80122ec4005420780122ebc005420580122eb4005420380122eac005400780122e5c0054005800a2d8400341ff800a2d7c00341fd800a2d740034003800a2d6c003400180022d6400141fb80022d5c00141f980022d5400141f580022d4c00141f396722cd45a641f1966e2ccc5a541ef966a2ce45a441ed96662cdc5a341eb80162cbc00441db80162ca400441d580162c9c00441cf80162c9400441cb80162c8c00441c980162c8400441c5962e002a0decb15001506ee541800a836b29fc00541b39386002a0d8c849000d06ae42380068353210c00341a79082001a0d2c83f000d068e41e8006833720ec003417d9072001a0bbc807000505d6402800282e7200c00141718ffe000a0b7c7fb001505b6333800682d3199400341618cc6001a0afc661000d057632f800682b7197400341598cb6001a0abc659000d055632b800682a7195400341518c3a000a0a7c6170005053630a80028297183c00141498c1a000a0a2c5b3000d05062d88006827b16bc003413b8b5a001a09bc5ab000d04c62d48006825b169c003412b8b4a001a094c5a3000d049e2d08006824b15c400141238ada000a08cc56b0005042e2b480028207159400340ff8ac6001a07dc561000d03e62af800681ef157400340ef8ab6001a074c559000d03962ab800681b3155400340cd8aa6001a063c529000503162938002817f149400140bd8a3e000a05dc0070a3a001205cc0070a360012052c0070a320012051c0070a2e001204ec0070a2a001204bc0070a26001204ac0030a1e0002049c0030a1a0002048c0030a160002047c0030a120002046c0030a0e0002045c0030a0a0002044c4ef0011021e26c800881030b4c002407f85a2001203ac2cf000901ce166800480df0a6c000406d85320002034c12b0009019e094800480cb049c0024063824a001202fc0fb0001017604b800480b7025400240598126001202bc09100090156047800480a7023400240418116001201fc087000900ae02d8004805300ac000402780520002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xa1c23d82551f2d11ee11f8f9e86a30d447ac847b1e9d0d461a88f6288c7118c7ab847b1e99118e1a88f6088b7116c23e8ef088b7080c77e4285850a11f4777428584063bea141c28308fa3baa141c2031ded0a06140828308be38aa141c4811c710a0623f8e4684f309e4140845f1c510a062408e3684f311fc722427784ee09e422f8e2684f3120471a427788fe390a131c26304ee117c7124277890238ca131c47f1c8108ee11d8263097e37c2131c4851bfd09861428261097e37ba130c4851bf909661418259097e37b212cc4851bf509461408251097e37aa128c4851bf1093e12782790472340c131424f843a34ba126c24d04ee098412c8d00849b0874696422584a2116c231824f044a0934244451f9ea211b47a940fd83f6050c08d80fc89ab0e5426a44f583f215ec2bb444f8d9a113a035c1f900e201aa1e8cb3f0fbe12ca1d8c4f507620f4227ac97b070511be0fc808500d50d5e0fd8356870b26a44db83848487001412142bf857e2d1221ac435168500262378009075213d224ac4951689034606880d4813307f404c451d892a2d12247c48f1689125e24b8b44800f001c3fe451b8002202a102c205150914664ff8b40840f081c57f44ed800a212a105c20b09d9145e0558b3a8a2b1edc59f451383fa16d2150c00105411446001856687ab0f545a0450f83f603f2286c1ff0cd102be0578b3a814f029c59d40a981522cea056c0ad167500b60fa802c87bb0f745a043d787ae2d021edc3db168101860018060887b10f45a14437886e2d0a21cc4391685142e0fd861e852f001c14b4509887e2d0a283ca01168114165028b408a07002458f45018f722cfa27fc9fb1681033e0678b3c89fb12445a244fb8be62cf227cc1f90aed13de2f68b3c89e717d459e44f18bde2cf2277c7bb167d13ae2f88b3c89d31ed459f44e78f622cfa20ac00909e9096e2078415169d094e5a08a6107da0f1211cc25b04a6338c6728cdb19b232d459d80e3198a332c65c8ca30471094e1298cb51972328c11c42ef85de0bd40f644e5873626541c044e39ab61b546ae40d381a62cf2270c1f510a2153429844df9676038405442478d9a091a26ec2b102aa1b440f944db887a2d0a244c48918a111d623a8f7689b311d47ba425384a63342231c46318f9116e22d8c8a89af20744d0893889ab0e6c40e894080d3043403481e6864339c41908e7289a736a43b18daa89a32d0c226846d0879133675d89671d7913163ef85430d910666371819903e600140f844bf9bce122c6f244bb9b6e36a45ca8daa896f39c44688e72896b029c59d44b38b7e1ec2258c12107fd12be235843488670b2c21981f2886b10f45cf84348957258c4af8b50894723dc250c2bf1689127659d80af16ca02aa249c473026a1102246c53710f5122e3f18b3e875b0eac1d68b3d066f16742f6432b866e2d1211ec6510d7d08ce07780ff10f108b60fa8530845319243ae8750844723f447c81ee842f39c41958e728017088c2458217045208dc68482330016328c1168cab196a32f2005ccb5047a32fc669800b19d5122e10e8d32844735146a1848b044634d2245c2371a0a09cc13d825d843a34c211bc25d0916094c6698237047a3302245cce904a6333c6628cc719ce336c5b98cd884a708dc65a8cbc847308846534237844208b4656422184a6122c246823704721224110448d88c631fa245c45b191912266268551189d12166f980071be9120671680051c5d11fe71d88531c7911f623e8b3d1dce0ec4774447d9dce26ec774447b88f62d047a38a651e9111ee7a383b31e9111d67b983ed1ee109567c9820b1f2908fe7cd80091f3908f61168cb1047e116c11e8c90845b095423a8463045911d622d8c8e88c731e459d807d18f5117e70f88371c41117632887d90ea908c66d482311b55116e643859f1911115e40d8940889f191c362443b968206940be89fa8867205c441443190fa220c29c817d03e510be4cf899d16a110b61f6849688571d7c3ae82ca88532cf42c885ef027a1d4a211cf2b08263cb2210c6c302aa040c0f9441f968228045f08a0282832cf409681410bdd055635f81550d85100e3f3864b0d7d092e5a1846904950fde59e85bf07e71f7c2f643ed895e2d121f5c19d033e07b21f3c83512b50f965a18455027210da1f1cb41089a0f521ecc409081607c21e9c44708a62d3a1e8c9bb16790f3e47188ed03e50f2e49e8be1127d04a659e85f1025217b21e2c9fd16810f0610d81f0877b01ec05343b79e5628e479643b592ea25e40f941b383e615ec15a893e82df05bc0d98b5083c7078c5b581e68767113c5a143a183e6001414f439f8dde1bb45a8439d8e121c1c1c9c85503dd0e363b5876516a10e1e3b78b5086f328ec51f8b50805f00bc59d436f9ac235da10fcda9043e36aa1b6c9af13210dae2c8875286d3256c5df895481ab035459e4367967e19b43dd4365968611a41a94363906a29d4170436196860d76235835286b3256c5e0895886af18a430f4355886a2d0a1a9c43516850d467ad82051eb90b961728b42869f3cac7968a43148a07ca06bcb3d051a035a1a6c0d716790d2e0f988171281034659e8b6f01a10d2674a8ea684073bcc1018ef486873df41a14347903a2d021a2cba909290c4e1898f8686870c4c7c2433b946628c45a84339894e)) (q (ReplayFast.packedGroup 6 0x1c8e41a8a2e8e43298c1d942fb94c218cc17d43b387662d020d3c87d034e21ea162c2c5054100d601a802c82af055c3604719889a10da38bc6cd0c8a1b2238ac6cd0c8a0922335c2cb0cd519a633488828e2711b445f4711919e1a1a192c32503e11c3e366862d048a2ed4350470b88862d3a382c6cd03e504b64a8864d12b604b40f947038b3a2542380c3271e6504c6098812709e11bfe78f8f2e885736a43b68daa86d70b2c215836a844332d411043c387860ffa37cc53b014d1bd67288e648dd7356c3758d5c8de33cac52a8f2c8057145c01580a6831f356c0c78d5c8ddf0fec5ce83fe8ddb25942c989568dcb3c3c78f467d847a194433e46e39b02362236fc6450d8e05843ab46db8c8a1d540b086c68d7b043c0f046b78952126235ac0dd16791abe6d487711b550ed675d83b51d791ab608783da8d571d4c0ab874c8d53250409d89388d4f204428d46a5903e03e234ac8b114de12ac4ad468f81060262344c8bf17c62302343c53914d2183a30fcf1b064e159c7918f330c3d1a1676d89a11db9101e707881f1c2105162ca8957028a1d4a202c40708091a0e4ad812d12a11a0640e8a068cfb0394363465f8eb6197a337c817110606ac4a0466b83e610cc40b8669976a2202333c54f167916263ae85888ccb336c66c80eb01e207c2331c50b03dd198623284430881197e3b08b508cbb3acc761465b9d863b4a32cc59b03dd195e2348508858f0b1c150465581de0334278464d904e256c0d588c48c8318ec31fc2b512ad18f616581f3104e231231dcbc10b2a181a31cc39506fd18de34c80f70d3d18d653082c88c472f1c34d462187560df230fc52b08fa0c4c26c825d068608fa202c405169d187607480ff09e1186e29d831c8c331d7c0f946178ca60fe230ac38317420dfa309c66b0cde07ba308cd891b3916c62d88b428c1f21f45ee887e89f315f427c460d8a9e0d8a17ecb3d0b3a255c0d182fd09f5182e3af87528c131d7c2ca87528c0b2cf44da86048c0f0ad40f9882712b5181659e859d0a9e13da0afc3c502be1412300c6450eba1d522ffc16d02b21d522fdc81d01f321ec07c888286970a6415a8581069517e615a81f3102e24fa2fac4ad09f9124e22684928be72d0440e863304a517c63e183668bdf03ec34b45ed83de178411645eb837206dc2c545e98c62295427f45898c921d521aec13506b903d6165876b0b1103ce07a80f3169d14562738bd10a2917960d781ad0b15178e53a823c8bc319e433b81ee8bbf19ec21b45dd827207b22edca6f0da61b0a210c8bb117e066c21045d98cea19cc0f745d78a6e08b21dec0310779175608285d3823a143a2e7c105025e143a2e6c12b027a13ea2e5c67306ad172640e85848b8f07cc1658829118917164e489cb03dd16f622585b08b7307b41f580fc8b6b28d451b81f28b670b9c2d145b1886e2e1428443bd967609a41de45af806204cc016433986722d122d6c1b9036e07b22d5cb45095206b427e45a9967609a403880a68b4f0ab4150411b8236143a0c3c187031607c22d2c44b1681168e0198147005916862db84f88b170bdc17c81ec8b130c043b282ca8b0f20b428d4585932a24e22c1cb3f0cda1f0c280457f967e19e42e184e68af31a5434285008aef112c1254575967602bc5b680a880f301e428b45739e1a3c822b8cf0d1e390a0e7808edf050515be75f8ecc8adb3a6c75645299cee3a32293c2511cc114967268e60890b3934733447f890a11fa291cdaf1b8914866d78dca897f097c6cc44899b0a3662240cd851b3d09361268d76833306646a8447b9a72354223ac1991a95117e69c8d4a84ff098c25f8e7884c709442408e6284a3117c128826304fe385a22fc45f1c9d094623a82510a52377223ac2870a4e371a143c2750a4a36c213ac25f0a46366a12fc25f0a42361a12fc24d091235e2126c21d04ea358a10ec19904be35320ccc257043a34ea0cbc6db032e0662110c2211996093423d8ce084af088412b828719990d461a884748a5b0d44296452b8a5614b22b5cf271e7115a67948f368acf3c9c79b45659e0e3c622b1cf071e2d158676b845a8abf3ae4763455d9d6e3b1a2adce951d5115667368e828aaf39bc74145559cde3a122a9c2811cb108ee6e8823a8a8b374c11d453d9b4e36ea29acda51b7514c66d38dbc84f735fc6c8400b801635ba139c00b1ad908861398221195109ce6528cba847f3e2411f425d9f123e3a11bc2371aa9093e11b8d52801708dc0058d588473093c69e42378a62097413d8273047208dc6834531849e3502297c24f1a7d08fe7c6823e86273dfc18944759ede11d2296cf6d08e913667b484d886a33d141a8452b9e860d42231cf4108c511f679f846288b73b9422d42859dc60a12101cee1040611f4776420384063be225fce5f0903117c72542819c3a0a0213cce1b04f109de70c827688ff3854131445f84fe11fc2408e1308be388a240c4811c6111fe23f8e3e8477378c11d42619bc2098212ccddf04b112166ed825084ff14a413f84851bb212fc6f44485890a37da294cdc30a4f36b4292cd970a47360c290cd750913357c13acd4904bf087469b425799be093210ec47b043a09d412f8cff19ba095a10ec21d1a5511ee6648287994a32da112cc3f0449095661e8224847f0a1c11f82551f3108fe11f8fa0850f) (q (ReplayFast.packedGroup 6 0x7c23fdc5470ff52286578859b00a5227e32386d70d8d1b7e36f8bc10db51ff642d87fc913b209c4b0835882ab153c3ef8154912f39c446e8e728aff10742bf489592ca049c4ac46058c0a1f9c59e4891894a082a445c85b0a9a22ea2f8c6f3167e1f642c18bc50be122264b2812712ad0c963f386510eb1069e0d38704842f39c473982170649221e5a1865717020d9243ac6a110e32ed434f485f8da2092242ec6ed0c0d1b4e3e087c716a11b3e2a386d10d850af636786d30579212e00281f28aff106c2bf484980ee02c2031c1a908d2018c2004847856a20242ca82ce908b166427b401980ee00623ddc1210f75210e73883cf1ce5210659d80db0fe901a602a806903e120fe327850a88f311e40c645659bae09bc6ea42378aca08dc41e8d4e846f08dc6b4483d9ab635745c48d468c730ccc31c483b968218cc41cc81d0c0713fc5fb83c48bfb17f430181f2906706743c1482f932a220a412c59d0f9520862ce860a8e5f2cfc3ec867b09cd0b5616082a0831b132c16a4189827e1cba04cc5b70b7607ba02bc18d03122d3a029c95117d6254a01fc05300ae00fc04c480f8d9a18bc34f480d935a202e4db838090130ad40f9882b12b51e2e6d4822b1b5514f63ed84e68a6314f42988da91b5636845ca8d948ac70fb43e6451f9ce223ac73944078a3e101a22dc45b080d09de22d856284b3096413b424f849e35a22b2c2371ad5101e3c5856485031e2c78a420384063afc768427984f2101c1408e5a900f09e472b478f84f23952101c2030f1d0a1676a828484df09bc59d47c594f61422353c84d0d4d0d761ae8b428dfb17c459f46fb8dfa15f42d045d5825e17522d1c2eb0b4516f65a182e70b7910fe236843e8963132c258404180960102211cf2b1e5a108c3e245158a2a2cfa313c6fb0c4e19cc28545778aee2d0a23dc47f08f501e603c8b3a81072cf404180d2900b112c21b48039da60a12400c54f0d7d1ffe3ec84208ffb153421047fb8da21b123fcc04d01a91fde1d5838883cb2cf40698b6701a904ce28f8562808304cc393403f807e01040f247f5967601dc24e47f390b2216c34747f19d821fbe3c78ecf040506562e2841e80bb1a3c27340599ab606546ae405780ae01740f2405380a601640f247058da21c12347c7090e0e07ba00cc021003e00641e0868e8cb73acc32d82848fdb22dc72e456f9ce22e9473942838ade0a0a3f5cb3f0cda1f64280439390ae0e4a3c0cb3d135e13da0f3c75317961d420f0c781167501560f0805503cd1f966ca84d304af36746d9418b967632d412b416b806e062c0b5468f853e1a3a1e0c21907811f8e19984ad09310ffe1fc807507fd0ef659d8395077a2cea3ebcb410c5e0f123e9c6cd0c8a1b1a3e6cb450996068424a47cb8c161aac17e47c99206241c0f7425b81be038412d829e8e17112438544bb9b7212ec6ca8d9c885710ac35781f28f8b10645a747bd8f163c4a3ddc46b07f11ee623583fe8f6f170c2e081ee8f6b01ec03e85848ba7050c2e947b3822213fa3d8c9a912a11ebe3ed874c8a0b14145a047ad8092034203ec07d167515fe39b800303e114662bf8b3e8a0b14645e485048f57012406a47a780721d1a3d2c8310a351e864d483628f3b09a40f043e793520f9a3cdc03903e1160e2c18b3e8f2b166c2f046b58cda1a7a2bfc7d90afd1a162df86b51675160e3ec85828c3f12dc73d41ab910603e40d581f280cb078403281e487f7194c32883fa89d7153c275456181be03845a74115820204542874491968a129c248428b968a12b428e8497035a0a2a12bc22104ae1cd46624295852a18e22a5c5bb0cea152c2eb452f80be0fe212ac2550c3d147e342856085073bfc342828284071a14101447f8a3e14ba128c40708fd089628f8407044a09447334277880e09da143c51f044a0a1c6e54279880e09e22a9c4070aa5093e28f824e8473147c11c4199844a147c0cc42378a3e08da131c51f080e08941314527844a147c2038526897f147c11284be84eb147c112827484ff089428f840704fe3a3223ac2250a3e11d23c8c2250a3e0a1c6e2424d8a3e0894126421d8a3e089410e42578a3e089412b42218a3e0894110425f8a3e089412f8d9e84f7002c13d452b84aa14aa1a8c25506a114b612a852c88c70954231447d84aa11f22b2ceff0ac9158e77f8562850b1a14142445b8d0a3b6422d478f9dfe3c0a3c5ceff1e091e1659d80dd006e02ba3c1c11f0a1d1e060568b630a2d1a9e41786a68eff24ec5ee893c8efb1a845e4869a8ef72d0c239814706a51de659d83970066029a174cda9045e36aa171c2e305d207b23bbc59512a91dd6088863303d11dce79587371e591dbe112851f043a138c1b7476990b61d8e4d489908e9301ec03e89388e8f2cec0548b6b0159086e03b821b03d11d061908e651c92394239ec74f17aa1d32139c84d10a207ba005c51f04e61d046a3873f0e7a002a3a0c24f00151cfe0c78d348a3f33ec0888cfc84ab147c5a14225844a14ec12a473d847208da0d4c46907f1066e0cd81ab12b10116022802f005905f60d4817d12b11cde52a8a5303e517a62f48b408e6b336c0718cd88e630e541c446a5932a1a92397c04d0e4d1cae57a84968e5306ac0cd895a8e4f00c401640e581ca03ec278460b89f6036427b45918b22182a392c46b0881) (ReplayFast.packedGroup 6 0x1cb62df88411679189637983dd0e59142e312850a84bb0fb427e423f84ba08fa06cc0d903e518063ab8bc10c0129560b484fe8fcb1f9444846d999b617f466c46d78dae1b645a84a518b0216542894a4b87e2123a522c22108bd290e7348a419cfe24c21c8c33307220dfa51fc2b709410cc61998330947b16d43914a3980760e5c0534a35893e15824bdc4c112f528ce7848570925b36046c48481125928c634480cd0c1d28b64088940945712a43e64a258b82282250fc1ff053d09466c082750a4624bc1284a1b872a135a50cc4ad0f9910165de893e84cf099c202457f92ca2562063c0c70d1d08c6260849f0929089e6d48dab0462089a16cc2d9082e096a0cbc1971ab5156e795857f1e59154e2a186c28a8b0cf416242798a8a09e211dc23b04f10c4e11d855284bb0c4c12e449b8936156a50ac49b1d4924c624d8ea2849f093c4984237846e24c2130cdcf04c118666b386188d2b29e445b869485671c84159453d8a7a2cfa509c995136e26841c140ab84de02aa259c4b3167d161e47885868caf195c5a1434788aa1c842268347063922d645a8b42941f04d42268724921b24345a045f18be22cfa2a5c8510a95172e38389cb0c9e172a171c2e3057123ae19988ea941326543b14241967a15841208b4e913f1c242cd87d9061d1eb659e80dd0f591f463e8889e940b193c3d7466580e211ba097ccdb19b204bc3324a0386660e5430a47af8b3a1eba500c4a909f91e463ed860a89f3166c27c42518f2209424ffc2dd072e242a212c4251e5525b657a896c93df2bc43ec89ee92e72bb44b9411b82360ada4faceab1d5d0a1e15a85b513ea07ca12cc28704b127f625484fc918f233c2a388c68d7b12a435e49fb86de12024fcc9a9111527de2fe874693eb20ac40d84ec93e32bc42ce87e713df194439e49339cfa24ca4f6c29f03c909563de825493d7134c6d949e9998e08822c6ccdb19b21634332453d813214f2097c0050bf9046e097811a89671f6c259489785023c8a3b7ce711ce6225c3b7461f8c3e24ca4f3ce6513ad24b6496821f1b6527866e6826093bb3cac4518f2c80870f6402149d99aca18620cbc1971ab9275e73d89328b1b07fc2fe44f58b1a13d24eac1ad035e07b24e9c53b007621ea212c4251e5927461b78d8a939f1f7c40049cd86de1222219c6db0865271e73289c59d5e270e73d89331d3d270649a8005085524b66c58d950fca367449649bf9d5e1fc24dec8d91ca122466e4825888b30dbc6c58d9c84d709ac4484427968212a4087845907a91096212842703e126ee15a863d03e60b2c5f1881709d926e63ec871493633cac0a88f2c934f1b34317869c8b47012c2d149a38ac20d32120c27d0481046e0db811a933b164c16743a384da0e8c448499b92f215b237dcad3159e2d42294c5990df5149e29382630a520c84724427f84fe2d024c0c5f9177a0d2a105c399041525ee24f851c92f314942944977936e13924bac9650efd25ce3f0850292e30424287496f8c96142a42ec9b510b925b62cf805292d726dc4d6837c89bb091c0f9854309b90da641583688eef25943bb4969948613b24a2cd4708ea25124a6c54d045920564778640836706cc0f74587902a161a4a2c4e306dd24f635482ca9067041441949359b5208ac6d540fb820a143a06cc0d901f61b0a2facb45066617d2493c64f06ad055e0b08156805b00bc01649218a4e14a2469c54f08051dbe46981f28ddf20d44da84d98b3a2bc4029434389b20d0a2b2c92119461dba12ac92704a914a63778528844b2484651856504490a1e6518921050d156e377855a86931bbc1a4419999460662293cca31242149a25fcca3124212fa13acca3124209d223acca308e91e4665189210f210936651892104990876651821c8443328c110436f92420dba12fc9211946097a13dc92104f5002e490800b1afe364a189c92706250d0e493834292671bbc7484931924235f230cc9211af5126e3778e928087043c25483de805b010c0164497968a125c5c984fc87bb1d7430c4107820e143a13fc10f09520f52043cb41168a126c24b808707b9098e49086ef1946098c294856f04fd24be10f8d9482a3228c0fe87368297052c0a883c4925b36d46c08488844f089c5a745218a420962495c6530d7d24a640e88e28adf15bc72e49279ef22bd47bd46ef9d0e23dc74444bb9b4612ea117c65315ea28b4377422b845e08ac0f8411b820e046a490cd710e1a35ca48ccb4308aa16c2386c70d167d244e5a28333092124463de8f2290b7216442d81ee85770aec4a045dd827e1772291c52304a1243e5a08a350a09243625486ac92170eac1c0490599462cf466387350439146e0f787c90a3524061a0837c91ff167c06748fb821203f20c5cca3031523e62a789b5118d23ce3c78e6891db1f845a846ad9682113435648eb872a0e0a471c995128110e622a843891c301f403d893a91bf04dc1e548dd8286051c15b43a5874a0e3c1c048db827e04e415b48d984b236cc6e448d78eca143212cc56504b109462b2825084c3159413045458aca151211dc5650475098e2b282628a4f1594293427f8aca09fa389c4690e252356025802c8aeb2cec01b8574873b215c1ce48b585e211cc1aa43db9682043420583da8dc736dc25d84d30dc522a616584330a72183a451c41b083a)))) (q (q (ReplayFast.packedGroup 6 0x2aca063c0c7072e0bc41bf40c796760bc4163849308e610140638ab509520eb419e833f156511e641b8400875b0bc4310837d0656125c27e89b715ea1c343d787db0b3a1aac3a88ad712ae16dc2dd878d10220ad40f781490c6d0b1e59d847305e20b1c46e8352858f11cc1788405018e18841be832b136e2bd45a0881d0fb616740298837058e11e42e588d115910b1e5a0881d15ae1c343d1825d0c161d4c17e41a5858a296403740c7818e0d04178806d095213f41be81af136e1cac2ce8053058e2aca063cb3b0682031c178839706fd031e0d2834106562cec2ce87db05e211cc1a98b41103a2bd44788aaf068201b41be89b700a60b1c03781ab0c2a084c1cd883b0d1e1e8c29b83ad018e21ea41dc7af029e2b3a0d2c3410c420d0419588f1034a152c34741a5968206942e58ace834b2bd42ce834105e20df44db8053106e1f6c23c82a90d560d04178806d058a16743ed8b41103a23c42398aaf06fa26dc02981a504ba06bc55944f39682298441d403f878200fc0f844cf833a23ea246c4f3178613c21f5c1ed07d623ea20cc1210f71104e20c8413169d0e7e4af82b50a720e7a147c85709190026267828f001101b60368b4491a30b4404c4751936e0eac3e546ff91d212aa214cf1b064e1bfa202c7210a1101ce1a582b5080901be0a38ab080db0bc4039847300da2e64284406d80da01bc3a8406d88522cf403989ed132a12a427e81af00a2207c23983ab156601b44688bb5122927b62148b3d0c4201bc19f8ab2922b11cc18e87210a1101ce17880728ea30cfc559407380e601bc19f8ab28bab06b42ea41859e7611f208bc11703090e7e1cf869a80e701cc59d474f8e9e2f5c3a848d18636213c4688882835706bc035407388522cf4310832b1682014440f847305e20eac3fb8aaf00e626641cb888f103e2bd448a89a911de2cf44ad805312ca167c06781e509160a7c0ff8ac3131606aa48ac8ef167a26344c286a512b6014c15a859f03fe27b2310c2f10c4110a62148b3a8ea72b6c5a045cd8e1a13ba214c2f108520cfc19e8ab287530ea41c04429885212a456382f106560df424b84fd15ea26dc1d5870d0fb61674355875300a62454502882b1062173248ac47305e20df44db859d00a620dc3d7865307fa0eec284442985e210a419f833d1565141e32a80e50d3910a65638429072e1852214cac705e20cac57a859d06fa26dc02983ab099611cc5a08aaf0fb6207c56f8ac705e20df41d586ef06562bd42ce89b700a620dc265847316822abc3ed881f15c21c343d7865307fa2b3c314814f0a0e0f1448a84290a722b4a214c737116610a2570cac705e223c41958af506fa26dc1d584cb103e13f45658ae10b760264347814f0f5d2b862ce8053116625c256fc95715ae1c34383825d15b20ad456dc62f158a13fa56cc5390c3a182c307817301312b5e4ab86ab056a185429c861d073621e2569c61d10f12b3e2a5829a834b2d041e285050c5206942e6c0990c161732565cb4104a618a42a5829a8b9b17340f94ac98b3a182c5788b410dda0bf42da862f09fe0fb412e84970e1a1f2a01fc077007d2b1e17885bf103e11cc47789ad0fb6167456484a90b7a26541a9850915862374390898b0e56125c27e86ed12ae1c345634ac9935a1674178881f08e62d0456485bf135a16741788473072e0d4c46e832b0fee2bd44b888b300a52b264ca8a6106a623741958af5111e014a563c6ab03552b160ac816d0e9d2b0e28a839d132123f65f688fd04460e4c2464439826a10e2560c1ad035e0bba55fc26f014d2af65a0891d15770ad431784fe95731c343ed851484af362412b8890874711441d14ab788f6138c4ec49718fb60cda03fc143035a04744b8407380e601fc18d4aaf94ca142210cc219155d2ad63388352956711cc3bd83531563050c0f64aaf821a078a2d9c04f0b652ab62e982b683270a5c0c8c191032607c2041cb3d01b6020a555cdb304c1212e3b6884b04552aa60a483c4940b2bc45024a438f1e290a553c9b700a52a963e7875488db11b45a14aa3967632d4482449b9cfe126a550c52309a6094225fc251097e134c2914a9f903a09fa063c177018d2a7640e887a953720744424a999312261c273488f909e223c44149799cba12dc4bc41978d5e0ba40cb4a97872e0dfa4e9c9d3015d210e1c783a70705085e10b81fd1085271e2ce89568fd30ad437084aa8a8b26ac57787e90a050bb617685448f030bdc21b46678cce1e0225cce51138d10ae21580031269082e25c820a91ff255c5f189548303060447f89ee952b167c0f24a71859629c2300c7d90de61802549c853086d100e59e854f136a21143028403013111be0d082f908de162a548c8cf0d122a3e0668880951b165c27b47e383421f8a306c9b50c192a2e56a89749513134c2904a878a9e04a2422c7df0cee178404c8844950b177421b49758b0225d2098c14102621dfa541c14514d12a0635481ab128115ee4b2857b0efd06ce46481b286db16fc1b64a7f9d820a1253ec2e7123129ee4038e6888df0adc33241b9837211ba53bc26f0f0929c62a388c08c0319143ae860094d30b2c31e85470d11198e2f08662946b129451a4a6797821d5a531c13901f5297e57a8330906704e4419423d8bc208f40f74a5b836e0afa52cc1b9057d08f62a687d90479) (q (ReplayFast.packedGroup 6 0x243e17384388e4b04d439245f396820f6c5cc85f291db28045a247d18cda091c3e888ec862f07bc2a485ec849f26dc18b82e08307093c6ad8237047234d45c38d5c80f3102c03c418183060602162c2c516890966487825882970b740a5491b92362af2512c8f51449097e1d589b7106a0b82126c24d04bd223e037888e9413093450441a5834a2d124fec9fd1689299e04e8a70908b211459e4953909e214c1be483b9352254a3d2c1cb107505664e487a4809f0564027429385262d0a2f9c5f316810866477821892f725ec5a2497192e22cf221cc439168513e647a84f894b329645a2433186622d1252dca5b1689286653e8b4292e729cc4b9423184622d12425ca1916891dc60db8782868b2d141a2848e8ccb299c3aa45e78916179a246c48d16790bd63b8884a833f067c332418985ea0622515ca2b168914a647a852895a70e6c1d845758aea3aea1c8c2e7072109565a08f0b04a92b3e29d80a695972d0c1a98b810a112b2638683ed09f910b657a842c958f0a142668ec094db29b41024ac380de0d82381caf10e0512f65668ad116a1094e40e8252855b1c14124403f968a27542fa402b967600ac01f4271968212f45a082ad07c5099e2008b7f07f901e659d8409053e01e413882669573162c31c4953936e0e0a2bac9671d7906c60d8895287e72cf42a485bb07e501e62ba807907b10a9615282d4956b2bc42ca805289ef13dc07185f68ef31de40f64ab38cda203a558cb43089616c2532c2a103d90ece53283b295131c8421b4a398ce210da519c46108ce1582409caf5091d1e9640987a491f329d447c4999933200e22ffc5ff03e10a8e15182d481532d040f882af00cd00e659d803901ba02a250bca6f0d9d282612f889085e726a41ac42ef93520bca0a4c2ef02910aee25582ba87c72d0408783e293d7213c45446e39b12368c371425f831611fc6a789d91b16097c4f582588f032d0c09a844d0f011c3e336870e940b0e543fb49ed968a12a427e49c78cf60d4a4bcc8330b1525b650b8f1a925f2d0c23584da925b09cc2c3490f84ea2a2246ac0710a0d223e0f6858b11a921c659e8cc70e6a11d242bcb4107b21ab241dc76701e9206e5a1846b08791f5e724897882df0ca4336816f0da621c20b7c66d065205ba1cdc39b16751f2e4d689c68bcf167c2f380ce8a4332d459d8b3d198e1cd4128436f8e1a1faa12cc18b08fe353c4ec845f06de24b46c0827504b224bc290479d8e1a1452214c42914663cc23c5c5390ef91d4e3c5812e8c7f1aac31f449389262d02305ca611539002617880088bff0f641618400801300245a245f3821a102c1eb4219909e282201fc219007d082e224826d0415141e087879c8a0b04240f142c58962132c1dc851c80db20b4347400988e60d54004806d028e23741624151935a0542259cb411036243a004c0091689104e14f8746875b2cec1348a3885fb06846ca42ed86921572004c0091675086e1fa8f1a808b2d0431489cb078900260228b3d0012168c10d82938026005c559414b872e052a10dc39702970adc3fb40c785261052022c0090296086c06389950b7e26b402288571321086e03682ed075a004c55941518c160bf20a5c009072e0d04477837e8013002459d4149831207b2027c16d14ce17fa004cb45168229840048995103a01b423982ed111e0d4c55988dd13521f2a022c06d05da11cc55a88ef132a2d04530881d018e16fc4d6899106a62acc42a8ab911ba07e412e81ef029612ca004cb4508e6002431088dd06a5002600486ef16790026239800903420afc46e8352801311cc004862111ba0d4a004c06d05da2d04530881d167a16743ed8009008a0d9455988dd06560df412e861515ea26dc26a875315ae1f2c15a870715b101160d78ab280132cf4004834106562bd40228707159d011641d8b3c801301b41768473009e2d04530881d08e6158c00487cd096206841e28505094a17cc15f811111ba0cfc2dc8045074a228c20982650435013e027862111ba0d4a027cb3d0fb6167403682ed1682298440e804f02920d9455988dd06fa185412e89b709aa0f143eb87cb056a18a456c414980da0bb40d78ab2809f2cf43ed859d00da0bb43368b4114c2031c239834111e20cac1be8af5136e014c41b85070e1a06bc4ea87af0a7a01bc02780450ca605242d783fd02a2107a283cb3d09fa2d0440e8aca82a3141c0a84895912a25941e5469f8f8618cc34f4923968218bc51b841e8c4b160431248fd91fa2a0248ec9350a4524563e784aa91f723bc566896312510b165a282c503491b2e38286ca91a320743da877b86120c3425a40c7818e2d123a8c6d10d391a8648e89230cd1054e0a9869c82df1b4c35040c79676031c178898312fa11cc279835302de1d4455988dd0fee0e5c3bd88d1103a223c3e548d1834a2d023e5c32b12da06aa3a8c06d05d90e7e4b1839e82df0bc4239835302de2d0446e877b00da0bb40d2c9d5140105be23980c7130e0bc455a84f306a623744c1816f00da06920b7cb3d026a2f145858b050fb6167427d860b06562bd44ab87cb05fa258c3c4862f0d3e1ba40b740c785e2031c19e833f156516ce5788776818f031c3108b3c89e71c842844369856a0da40f9449395aa13ca1d6c2f10b660ae2063c0c716750b1e34787ae818f0bc4063833d067e) (ReplayFast.packedGroup 6 0x143255bc70d0b5a2ada560cd951399235e46b8b42956f2cfc542c7d90e99235e22a8a848dcf28dc37388d684830e3c120492d925a07ba110c22113b2186441e8a4494cf2a84589403d807a2d0a17dc4e313a1044e13d8ac0807b17c41cb81131b7e2d1445d82e7136e18e41bf834105f62a2c530847f0aca281c298889d0476278438587cd03ae07743e1803d0d450bee5a0832f05ce36fc50a82391a6a236c17d4a158aca281c298870b166d0666550819892633a0449848079d0228522aac8070aa929264038e6a8f1f1e3c2aa4a2f8f1e39aa130cdb504c122466da88908307060c6c64a258306363a005c183001508de11b8d8c940f08dc6c74565846e002a240c565090112262b2848888f715946c5418b831611ea23fc18b08fd0886110847a922b1c842368508830327c40c0485594c221520e7c66d15c107260e781c903d60c044278668862f24545a2423d8e121c1c11e405d80ba2cfa12cc099062d0936126825893d3213c512410182860402487cb0116850b7616e89e881f704e407d49039206292228ec51d168921ce05d8a2e8def243c5a14643811a2baa2d0c09714cd0c6623683188b2f165c38485a089f3272c3214055801e0152127c46d049d04a637b84f88227062c089411b968a046c48a411388fe2c4c5a182e70225036609480d890472584411835880e714e443b887300e5215631985b5103a2b5450346a38cda1c14351415990aa240c0ac4763909e1d8a42cc7c310b1044e55b81131a692b062988ac0966f278411d4ac1958208ea550c22108fd100e41684028e17365426989e6864b167457883248bff0084011801d15ea2bc42ff42d38cee1f7c169465b8e1616c213ac27515410956785855f0266196c12a4b359342145a535c30116a229ac462493f911224fa599c3c103c52cc63e387c109552cbe4db898511770e5c1738380825b22ec0964b2d94ea1b3c12381f28c9f193c3a64b2b8c422cf2594c2e705712c9e0528097108d235600a800d13aa2352592c99510f91056238841495c329d43ec8ae0964729d411e41078bba041a3c8c08107a91ade0d086b68a1f16c428485df08da19f221ccb3d01321e42089cb4308d610e2080c1010226143a365c0a3012e1f6432886ca964316744d68950963f14045e284ee9603113409a84da850b3aac7858ea11d5e3b1413b8255050a133476041779392161c0bb86a691772c0445d4b1d909e29a216ac2f7054e0b52518c15f150124ce4678a308cf719ec26d4499895a1262292c9d7126615bc29249e9872e1fda213c02f03d90cde59e89ad066d0aae5a089d50556109a34bc9e9156d0ec61cd83b0859b214c17882cc8b8f1a5c34e42cd85960b3453a85470b8d2c6e5a1813514e52a9607a8aa5060122fe430886b117d2c663678bcb0ff52af6047808b14c214dc55e4a71889a29c258bc54f0fce0e1a58ac39705ba242a424c0db10912c4e6a384e316112b0637189e0928b0e6c30a43198aa20c6417049158b5a12823eec6650fba2452466c46108ce2d3a445c9450911221e41a8a7511151ec605e8af88aaf20d43d8426785861024133451d895214722aac5550aae15bc73444eb89d62cf23d2c64b058d0bf66db82fd1b41117e0c5845e8bef2b0444343878b3a26d42fb40f5919a232c3d2838701e92c4617b82f913a9084657a821086730ccc19c4b0f9b0206846c48dbf1b2a367444889c11b652c362c5837c9613353c4ec4a8d967a026454681ee960f27846df4ad79282268456b4b0388da11ac33686c28c07180c5a04367967e1f7c1b34a4f91de2502524c9a9105a254239ec7e70b3a1cf24f3cda11b6d26765248a4f16a1265e2ca89569327397425b89e6866f2cf43f383368d9719b43654329932e264c19447af856a26740f942118ca608443d74b0181d223120a8cb3d0fb616740a84aff96860bc41b243dd83e60f742ca875895fb1f6c2ce86aa868b2d142658344947f28fc5a246438c86142a3e4c1ef07261f22351c6330d452bee236843c900b2bd428e44178172028c05d8af106d1104647b88ec85f720145a1425b8f860bea0aac25b0822105c2b040d982aa0362333cb3d0fbe16fc3334af98116023442d89a9117525be33883528c27184c4b748598c662af234bcbd10d2d042642c82ee80ab042400b89d509520152175cb3d136a25c202ec7d900b900d609f82eb006904ae3aa812b0e992bb65a182e715d92bde1ca86f895e714dc3054aed9686112c2844aeb81160e4c2eb453f8da214fc3624a6d8a861b4415848f9936a20d434189510596166413988f88dc323a43708a6c94a30f7415a8a5103e52ba62ca896512b9078e0d081e289f72cf42ce89ad0fb616fc27d44f1967a153c4da87e70b3a13c21d4c2dd075113661c089b709b12b9e413805295cb1c84236843c945f0ad441388ef05e520ae30482ca8f931f240ac430f861e165457886510dbe19f40f985b5105628ba016c2f90059215e02a885680830be40204aa9829e2aa2571c85306c124be390892e95c319443654107820e07b256fc99515392b6e5a182f1110d2b664da831e95af24ec03e80a6845b14cc2a0822c940315341b1467585e228022ebc6750bad2af62ec8698953f0b2c3148273153529f63ec836694e72d0c235843c94e3207c54f4a0591ba0d82500c33314090b4e2a78a7505a5))) (q (ReplayFast.packedGroup 6 0x18cc53087c30d61031603f80bf867e162c50240bd903a2d0c23586f716361c8456588530362243c2fa8ad5017a20745a1846b0dee2c6c3908acb10a606c448785f515aa01ac05f84cb0946063420c8a8b0efd02fe35c8b43103a11ac37b8b1b0e422b2c42981b108a6111c48785f5167615440b3816502c61c7c2e98b3d091e162c06384c100e2158448d40bd878a057c31582b50afa24b406280bd017e13823bfc8370e6e17a415a81f3059613b20d8c0e91041058e3908ad5103a13fc37985510fb62ee402781b1056a204c1a0871f02c62b5a0d8c7db0b3a2bf42c881f31032209c0d884fe8afb15f447a877e8e3f25bc55646b98de61f6435c871f0cc925be17c85ae92670a742ca82a8926304ac0f946b593f6087a292c5251d3d15066a785408cbf2bc42c441058cbe199207ec10501f91ac635886b4900f209c276447385e211ca3f7c9d7100d031e26383af018d0a1653d82848f8b39443e242ab96820aac476474593a227ea3a1c7430e8a25423f4c99b05051f1652487e88e8339444018a490fdd12be2578b428e331c645a1457f9366140a262c6d109890db62bf8f0e8053051c3388029167e23bc4278a75135220d446389b915e21902142ca410e8224c210fc21f11b100a60a386710052009459f8b4516820db414245db9b021a821b6c469095223bc4ca89b906da2cf42ed80970aee24ca2edc9a908d22cec32082b515ea1cac2ff835906e220dc3a38063053d0a160148025027e34d40a38d47167e36fc2718b4512de36542f88d81196a117c11c8b1313a21a8450384bb13c2397453d84b7001614c413c8555093619c45a0836d167a331c2908e531cca275c4038b3b0e6a26e47b384cd0abe3aac7598285096e39743eb892108961abc2ed42859e760a122edc7c509050db642784a911de1f644ca8b3b0b7e26d41b6854f1616176c58b859d0c0a038c3a3837109fa1cac2e68b3112ad25be1978b408a43138c6df8d350be21482499c40513d5203e26384c1169d1e2e530880f0e0a1e2c0f9426788d2099a48dc49d015e2cd429d8a9c92131c2c6c086e288e72d0c2398aca85272d0c17882928427394451740518aa20142106c20d0426033a460cb4513aa17d22e3c70503e614e42e3450194ee1402449c58b141d222646d8436907b19b44dc470f8f861c3a41cc721103516b61cd8380801f003c2d680fc8e0726d438144859ca61212410c0cd10fd09fe226827e8533025c444829889d72cf44d685bf0fb6208206ccb3d0a9e036427547fb85ce2a5a3fcc4e3148a27323f7cec31d661fa652089310ade39923eec7050d911eb659e83ab0f591ec63ef866d09b91e263fc8b3c8ed72d0c2c583608ed322ac44c88828c33049c09b874e8247048c0858a848317062c4ec8619107a117a1e3c9b7070107762ce83c683af075c0ee80a68b071bcc2c1476580f62bda350c9fb11b22244340c21f158115fe3f785751d8115064ec873f044114fe4e6873f091112662c9857e87e3298434043b193d619ac48a8b18866b16c41ae872110b22cfa028c0510d7d073e4b186d70fd101ae0358b3e83772984575406b8762166c5a1806b1442289c1788853076217142a688c1119216540e7406b8762166c0358b43144e28842e281bb08d227e20ddcacb1392272c0358b43168a126459f87b70b8a1a84557896f144e28a45118a2117ee002447787b115f226a442d8adf0a822314558832b07ce04b4265891b0c5e0cd41f887690b8e1f1c3c481bb0fb912662e28aaf12de01ac1d88a29144214fc2ca849910e607ca350cb43168a2abc4b7806b144e28a45118a211212281429f86a1135201aa350c683101212664d380bd089d01ae1d88499167e272c4e4808b00d62c8a24cc59b0b8901ae0fa8b43168a0ec42cf8a0506c216c41bf81430e420e6c19583f505fe0a8453289d500d62cea17fc81f05fe14dc18e43f18c5e058434e43c98996068424c43c7936a014a1d8cb1d07622d141e3833d144e288c02989b706f90f1e5a18b45163a0fc41d885090e422b2c1a9896f167e289c5148a23139628845fb87650ff60f1c0fa8053134a0a6c4d98955056a258c366844f101e1b4c4498204878f2d1440e89d516862d1458e83f107621424390835312de2cfc5138a29144628844e48053136e1a8441c84cb078e125431783c90ac6180a3b2caa70d4323741be43c7947e128c0a189550ff60ad21d8cb43168a0fc417b82f9076210f439086a1099616b41e38a3e8d432d0c5a283f1076210f439082e705f20bc417b8853167e289c5148a23144227245fb874f10721a845a182f905ee00fa350c81d13aa014c49989b314261dac3b2815d15760adc1a0807f12aa13fc56886a094272074178885313760ad409b85b30682097450989368d430c043504abb968a27540d2825d09fd0ec65a1881d05f20bc417b8853167e2d145138a29144628844e48bf713aa014c1d888390b420cbc2b184a312aa298455d43b196860b9c17b8853168a01bc46e81f907622bcc2e24839847a2a121e3c783092a04441e383ed10712c7651188ef0aad2c0622f89cc95d714dc42c4ab7903a26544414a4b920e155a241c9a916390fc659f8b4514960fc45148a230656120c19e8ab703ea17143e6889e94972d0c2358b3f0cda2d145258341144e288c4aa896512c21f645964ae18eda) (q (ReplayFast.packedGroup 6 0x6e443a87990f9e06944a3859b0aa205a437486fb056e175c10381fb03de10bc516408781fa003c12a88350b6604b45a28b4305ce0be44298087056e07ec12088a9133e20d42d982cb134a26cc3e18af1073e22a4307831717ba14e435381f309da28ec1bc8a0b0209090612a8838820b1f3c082408796860b9c5a088b5059626dc232885310762b4c1cc88a90cd20ecc572881f087a1a2404384710aa20902096c00f16822d0c17c82f7025a23dc0d2412d84aa22d45a182e701fa20d44298af10c022ad4165812d0c821a1c57d42c59686003c5a082c4862f0b2c1cf860f11fe14dc32c42c5968a17944894255968636fc6638aa1026a34d41108a070e16278450a80090aca095474c8349099a2cf439a8f3b1d96003c7858b410b7a39244908eab0abe19740998803058a3c3c3f88eaf1d3e264c72887e5196a097a162cf0b168214ac380847d068608fc1a88295864e14b212acb430286051c14a82f7007d06de787852a81fb003c12a81b716822d0c23583b9168a2d0c17b82f9058a03f418b43b9877214220dbce99168600240db45659cba12dc2ac42c588d62d142f582c487732d0c2358b4509620fc41dc84968a6b190415a89b717c62a544aa42039d82080a298c5711e610a0614085688a5b1ef42b4452b8f7a3c92281ceb51d8913967598ec4899f159429a400b801614d213dc27b0a6912be2b285308927002c298448184f614c223dcf670a5511ce7b3852c86873d9c1a142ab85562d1214cc0a505310f3e3e186a2871b025c31241cf92be073a19ccac316850bfe53e8b3e84ff0ce45a241eb84fe2d020ddc08b0375076e1d982fe8393076c0e441cb83d6072c4738767071a0f3a237c091012a184a1f8ca0516850f1e58f8b3e878b18bc32443c38b062cfa080c1ad02010e1e12f848081f706b407d4335814621ca154c5c30c850a1614286f684bf062c23d41b79b7e13345a085bd0d7234d411c8f3b0316397425b8e490aca134c6ca85350626156450383490e16278449081b684ab2d140078b41072a0ccc4898b4516862c441bf41bd861a1d1a0dccaf1078906de7b38ecb1d56095206bcb3d01ae07942a8825e801f003c5a141998332276208dc3490abd021641680bc809f0e6c1cb8af2801f021459e800f009e11cc0db404f801e11cc0428b3d001e11ac0278b45031a12c41ae8837026a2d1457189b508d625bc40e8ad505f20bdc2f5811b094617a424c82cb0e3e02f20dbc83514ea1c7c0b7c9b505c1003e0428b3d009e1f0c3198abd15aa14a400489b5001e171441a83f1125a189c38f8a1105c1003e5a281b711ba2814257800e81fb237440d40bd936a230a042cb45010a0d740b7408582de013c020828d05e206f405e80fd0b160adc04281b906c626dc4da883b0136034a0dec1bd009e003a0deca1902df2d14530881d02de1c7c02782a9092606f42678335067e0cf44478a750a76097c272831c866b124c26586b6855305bc027800f140a06da0dec493009e133c23741b783420afa007cad508d612c4265812114c2207442985eb05f20bdc16484a3057e0ccc15b8a8b001e1cdc1e187b282df05bc2de849282df00241cb82e702de298431987c3009e11ac336818d0d321c7c41b886f10ca230a0b7c9a9078d013e02786f30f861faa0b3c853109e0dfa0b2ca790a0503fe578865f1055013e00485f102ca013c2f88b450c720be417b88c0809f059c3d4878d0e3e013c1cb82e706fe2d141738a04809f207459e89b50b3a14a456a87db08d61bcc5a280ff10a6213413984f3066a0d74315869f0caa189402781f3104e1acc17040ff968a207456a8b3d0fb61bcc0b78135125e03fc318804e81ff2cf44da859d0fb6123407f86f3037a2bd416b8a8b11ee0caa0b7c81d15aa1f6c4da86f3036e18cc530804e81ff03fc0b741bd967a16744da859106d60b5c0b7c6550c1d059e38f82ea82cb2d140b7835d1636111c17b813515c624bc020846b018e059c0b285d50bca206415b84fd00e228d448d416f855226dc0b78853140a254a0b7c7c30c660aa456a899b14c220741648625134a26cc5f18601056a19ac0f982cb037a13b45238a4d02dd0aa63e1863314c226e445e8a8b0cda227431b860103e506de40e8ad514c218cc3e182c90c4a06da027c59d0eba013c15484ff065614742f28a04836f298431987c3017a1f6c16b8637036e1ea41c348bd94c21c7c56a87c30c662af414d86730d3e18dc312860103e60b2c41386b31179189605c8624937317c431c82f905ee00fa4cdc5f10ff62d141738a04820b1bcc08249718aa225c22f7c5bf0fb614520dbc5390bdd03f60db80fc92e32cf42df897092df1c8421e4829951217ea232c44308ca10f2121c8291192090a490ce491cba12dc5214821932a27aa40cc9d50ba607b2373cf2b1e5a1bc420e812e8c93192437343db968212a41ed80a88def397453d86f68c3f394c732861e87b72d0425483da8f7f12dc490476d9b561db46d4477f812e02743b7457d856a15f238fc0bd16891bde25b8a408d732d0c235890e8d6327443f28dbe81d303a454740bd8d6202f45a185e506b91ac63e1863314c21ac2270c34106550f1632f85e704510bf650382fd160d033607480cd10f103ae07584fa83632654527416395e2166c52540078f7e1f3c3ad800682bf1c8453940bd817a) (ReplayFast.packedGroup 6 0x236435089f11e3624442b5847b047e0d0c29a838d079d1a8e0518a610d4501ce2f88b3f0dae01cc12d43458c7217ac1a245918a72096a039cb3f0e1e17c43fd834100e508a67848b411cba1bdc32e88030dea270c75787f1036e08a423d8591047d1b5e1b687fa879f3cb47958a53079d1ace1938534842f24442b5847b047e0d0c29a81851e563cb437886e5083a085a1e7ca61079e14e43b9456f850a15bc520455f84ee1ba215dcd470d65081629f86e50abd073e40e88ef109e26a447d88e306020aec4af81cf14de295c102899d14d118de29f855f8abe1b5a21dcad5071909165a0863315aa091431b82b503e610ec1ac46e18f8a1bd432e89c310063abc37047039e360c9c37d470194fe3aac75746e18fe21b821b6c36d16851ba62b38a7f0dd1185e58186168c3f2c2c30f46e188b6225c14086e08df7159c374c9110dc311ec36ec5350daf0d0c11f46798cf21ff2076c0ed13b9164e59e85bf02a1050659e854f136a10842c9814111fd168624c873686f326ec0f9866b133e0de21eec9b7135222ea07fc6f314ea1944578883513de199407f81e70b421d6c3b0831f07ba26ec4d289b3129e28ec37d842f069516062c08965126d0e3631987c307191b1641e8a750cda1f6433e8af10de619441ee80b900d628f235cc75f126625d22f6c7b70bd9066e413819b01790ec636882b30c450c8e4ca884f07610b8659e89b50a9e2d0c1918a890e320b845a0882d104e207442280d9139e2aa404c46b79686111423085088d6b01f456745db93ba26642ed430f94ea01ac18746b39a6a1fe2353c9a91029154e36885528ad31f9c3e985688b230d0c29a8185076e3c6c37244e58a722a6a19dc33b0dc10ed645c8590810f3a643e286f51d32197427280870769188e29c86d10c461a1a1b5ca45043d02163f3854f06d6021234fc2031a8e11d434f46a38a720f3a350ccc714ce351c438869f89c61162344cb3d135e2a1a343c5390ea11a064d4884f132a04b441a8a75118e19aa196c7d5065919fe53a844f11f1197e4db82cc8cb31bd466388d904421842324c8a309fd190e2918572884f109c44745f79cba29ec2fb463189c6087a111c68f044607ba316c9110a69124e31284928c57060c2494627944a124a312c0e3144915062a08a24843f1d1410f8ac11121015602a81f08a07133432e42fb85f6140c7578ac68c3f26ac4b940d9967a26d406c46139352221a2fbc4b7091514962428524858b3974162444f889e2edc12345ef8dba073a2b9c4850a4a3aba2b8c6e50309157e79784628abb28ac48442758d1e15c2126cd81032e0e1a112c24d04ea394c11240e388fe038c101454194ce2a842a044739e6a11ca0c2cf350309118e79a84628a7f3ccc23945359e660612293cf111e3d12ee78785728937394c524447b9e7611ea245c49b0ab911de24d855e84bf097c25d444993a212ea17dc9d71d4105fe245817f089109062938240832f0bec0cb418f8de614d2082c2fb031d006e00d810483ab17bc59f41bb8a7e222a063c477018d023e04781ba839707540e542fb801e0bea2f4c2790ac9179e08985648a1b23bc48044298dae143206bcf1b1e223c7c79a842901ad176e796855b13be1aa20b4ca0902d1175e2368aca8b2322dc35f45718ae207ba007c00f0405063e2ed818f070d162673282271379160e2fb8b428ae3192c1ab45698aa60ad20f3c5950ebe079a29acaf10ca21f641ee452b864e3c22281c9f50a05056e0ad8a548987178454c447d8d1e1d62238c89910f90e2e1d3838a820b007c011810488cb07bc347864b0cc90e1e6c08d350316362410e8d8109c61a8202ccd810442362410e83870d42236402c822688931544364443d9682043c42b438b87160e221f5c8ad113621f21dcc9150d350ece2f38b2c862f351c18b42178fe2085c4e2439f82ee17841cf41178fe2045c78780d71e3e14c425b87e8873f1f64035823d061d0db622a82e711110d5636d89308447088c27a4351963219021a4caab0d02098218bcd3509c62c02162c61f1d3d09566c084e30ee627343578522822f3ccc1db8116832f065c27186b4848339743df42298a5a15ac1db8f1a82a71b340a986c4841b28e458c420781ea19920cbcd951b3a23640cb86a0840711fc58941b9967a331c39a8386825b23bc578812c83331d1c3fa879a81c7038c0c54187872e18520c0c3ed09f9035e231847301ad05a6142865c825b20d44d48ae8825315b410141179e363cd41b68f1e800f001c2f84105830e045c0f840fd906a1c0a071c73f1611035e1a1823e810f3abc3bf89c2801f088439f8198800f001c07e8b4300121832003cb45001e2d045a18007010e2d0c17c82f7000e003c5a081a5067e0faa043c087136e0df419f833d167a0b6c1f5804b0419021e5a1800f168216c42248443000e2cf407e8af1106a014c2cf82db098613242b08a7501ad001e07e89f107862d0c12a800708d60d52003c007001e2d045a182f905ee23dc0d24007825a26dc0078b4101fa001c0c0890e800f03f441a85b3025a26944d98b4305ce214c59e8af10de6021c3d487970252197c07f85d904822044454860f0592267c33f81f3056a14d427680e3000e0de2043c00f168204b44d289b3136e2d0c5a282c50f860be417b8853167a03f457886f3010e18b42c4875d0452))))) (q (q (q (ReplayFast.packedGroup 6 0x26a442782b706562bd41f0881d15220d74265864d0fb2190405286450cf21a3c31f879506a90f860088b45002e0adc19583e11219040e57a863d056a16544ae40f7819a1b0408180f684e7224446c8273091115fe33681f30e0a151c30b8248825b04b4596457d808a07ba01dc53b00762b7a2b9c07d123510e659e859d08721a3c31f450f868223bc30a44ed812a1e92270c82d03b9133e165880689933c6c4b6806b083d129e2ce87cb1016255a23cc2b50a76269a167c2cf08f22562250cb3d0b3a12841f9830a89432cf42ce83f3058d124e0048b3e85631b3415844918c8a1d5c0b086c888df11b448a8acb156503de07b8878868f0d1c21b445d8b6a1c140f9864715c111667578f090abd10be4ca894488531b4406682b0882b2d0440e8a610c06011431781ef053615ec14344039682298430180450c5e23f2106c66b014622a40f98721122a08321d9c7c10f150d266c08d350472138c584834908be1d121a4cd81030634d411c84e316121b8c22f834886f32bd428e432d8fa60ad441a86510b660d6419683b5134a26cc1bc43a1935220d42ab86830765034e2cf85950742034a1a8c51d15ea1f6438a8350879f11b41a943b18d6a21a41e5438d95de15fa1b5c51d16810d161d784c90829084610883fc85d709bc3f54007800e2cea16bc2211a8e138c1b542579e563cb42718a53161210ac12b42cd846e1b8c2718b08840b0e6c1ca820484ff331459e8d81043e236423a82738eda1d4a12cc76d0d5e19aa127cd8109c60d22122c93d0cd108165a0881d146102f60c5861108b2360405e845e83af133c25784d31b0208da01bc0dd006e09a43c2874707361d220c7c07701b6145a0b4ce490ae503d632288cb13b629744f280f50851059e1ca851681df2cf439a8905198e093450480bd800e351a042c4a911a90206486808103d5001e0038b3e80f312a424b40739222081201eceab096e39742f88ecb167e001c6a38dbf007a2cf4662860d136a2a8453385411e3601cc6ca8601142a1c2c269859d0ab2278465a8079064e059c72480bd167e17c459e854f05d616ec3798601136a1f7c31c827f10a62bd439e80850c962a3205ece99099a0bb437088d90d3e1b64254889d079e2b9a03ccb3f000e17c401e8073196a36fc6a38cc50a821c2c4f084b71cba2a845338a150ab2134c3008d95167a183478d8eab1d962d0478480790be218e417b82f9118101e674c8079099a248472482ed0cba04cc4018229122223642b5869f08f61b9c36e4073967e001c41e8a2b007a2cfc0038b3d00e6153c17585b709e2132c4da87df16822b540c7816906820cfc46d8975113a0b8416581f310a6162c05e80ef03f620b412c418f96822b5433687c314c20e34270824482cf2cfc0038b3d0a9e17c45768167117505a659f8007167a153c2f882bf14b629642f58b0d1596059e127846d080503fe5a08f090de21bea03ccad5167e2cf429480070a9e26d43ef85f1072e0b9c03c80ff02620d041bf40ff936a07cc16b882710c62194426816f0bae216203cc66d05ce2cf42a787df07620db41bf40738be20d1201ecb3f000e351c26980791b2a002c30080731e162d0426686f31d5612dc72e85f11d9636fc01e8e490626156407f80970172079c0c78af504fe3a6417681330e06200c32e892113c2189438540ff807a2cfc00380790c021f6437985f1059605a45788a75106a227c22e80ff0c72197c47540ff81fe213413985e10cfa178c15a81f3114a0d6440b84ed068228340b3883f13421c7438d893682d312dc72e8b3f000e351c26980791b2a002c6df8e49062615640398f0b1682133475585f11d9605a40398b410be218e419985e5092105a674c82ed02661c0c401865d12422784312870a807b2cfc00380790c0201cc5a08f0b099a1f6437984d30be21cd475584b71cba3b2c6a38dbf007a2bb41ee87fb07221b5c33681d70ab211b41a08e991a6a0bb444e84e30dfa2c6411c813303e6294458987030d72174440182fd196a331c0b441d7906a2bc41ee82e708961fec55a850f0682202203cc073168228aa039cb3f0de6075c03981d7145501ce6ca860100e62cfc0038601103a1f6437985f1072218e447583950666129c42989b7075e0e9c3958609059629a4166831f08da2eec53c8a6f106e0b5c2c8844d00f219ec1fe86530cca09243b0875b01ee10bc440407380e63924254846f03ce0f3c545446f9b7e2cfc0038d470c4a17c4101855d13c23b2c1658eab099a3a6425b8e5d167e001c6a384d3001636fc189855905da32d41938ad5103a1bcc31986c50d463c6c15a81f30afa1b8441384ed11b2278c350846f04e62b621e7c3410e55096e44f81771645075e59f8007107a3c2456a8b3f000e13342698eab096e39742f88ecb1a8e36fc1e78ad5103a17c41a281d7151616041a084a3134217ac1bf41d783ae17c47658f091d56133459f8007068a3a6425b8e5d1a8e124c6df80731c920c4c2ac82ed0266080c23f8ad509a60b2c12d86a3167d096e14381f30ee63c6c2b3847b047e0d0c29a89111006197449082fd0942128c19f889d069620cc2c5897683af2cfc56a825b0b2214ec15a81a10f9a128c26a81d6879f365400583cf0be218e417b82f911810f3e74c8073196a392431283130e1615644f082ed124204cc32e82291006) (q (ReplayFast.packedGroup 6 0x3aac2668e49007634d459f85bf154632d466382390be2360411b8b3d0e6a097c0dc824f1b7e0e1c74c87c50cba36542448989130a227410984b7095e0c4c2aa848b0b8617044c6897f0ce6192c074864b167e19cc2df8b3d0656131c260820b11da17943ec8a850b02167c2d88361088605e40bd89a281d32d04784860b103a0d5c2e285390bd63c6c12c86f10c86157a058c7d705f502a674c84cd025102262df8b3d072e1cb402acb41007217cc054403b967e005e02a8017167a1f7c2df803b01d22b6c3448599006e153c4d787df0b7e02242a786770bc2216c1774089884220044c5885b029a139a01bc46d1595005e3368b45002e2cec1b8826b067a0ddc081803707da00ec2cf80e900aa16740448551016207d40c483cf02120c2a058c0e9168a00dc1f68017067a0adc4ea80fb092a0fbc5654089968a145c06a80cf13aa037c07084950462233404483d30881005e59d8b450076167c0d5803707da097424b842d1592005c5a28b3b035a040c074800113aa05243938551079e042200bc0170b36178200bc0550fb22d1408180b1103a03a408580550fb22d1459d81ad020603a4325812b002e01543ec812b168a00dc0588ad101d2263c07a401789ce260c4c580170b522b2c0a4872708da15443ff410b8f6e139c4be898b002e16a45658a8911ae07d423680f9044610ca081c03701622b4459d83ed168a00ec2cf80e900aa19c446d81ab0bba13f40008017092e10b456487d90e5e1edc325812b01eb2b2c2c1846d071a0f82058c03716762d142f880e91682113404285df03d6207c058813f11b617741558ac9002e26543ec872f078e26342bc838e81632d040748718806f03a401b8b410e3200dc59d8b450be22d040f5881f095217bc074844d0bbe043c042826911de00ec46d85dd13fa125c000801704e21c342c287b50a321f6408581df08ca1404115403796762d1401d859f01d200dc00b80b111b606ac2ee40b181d22d1401b8acb08c22cec477897d131620743a48269068e10dc54484530162037c070880f06560dc419986b50b0902c629d80b10ae6286a01bcadb167604947558b451e3603d447785f1103a1ed44ca84cd00aa351c6c0818304d236fc39a803b01d239744d48219096e27a442785bf0b86331c65a8037075a299c5658871032e392437185e708da118437a89e11522084c2fb89b10fde1974093894b0632056c02a867703f60254236884f13522d1459d88ef01d20c6428b82b706562bd426581030c960b7c285415b8a2e07bc00088c113aa3a6435e89c308b1049e59d8b4511de03a426a892904d60784199838b077a0a2c06f880e824b03d44ca881d11de00ec0ac8adb0c2626a453a883513d2213c46387c9118a178427c88c903e60ad4093894281eb2cec5a285f111de20743da82690e1a1af401d8125132a03a402a87d90e0e1ce41ce85950bea24a447d894b128e26442e1879f0a362b6c565831f08da0924165854501ea056a1c7c69310f5081e50f8746824709bc424403b968a03a402a8b3b007619c409f8b8111b6048c4c3897d13062c1458580170b5217743338207033e13f42fa8adb087e0fb414c890307c1048e091821882c31f643228ac50e9e05840ae86c7122a13fa091c03b11b6170c103812312061a3a091c03b11b6048c542864b12061eda103caf5065500ee07485ed007611540748436807700ec59d86670fb203a41038333095a19d439889b707920f3c39589030d56120c0a289070985081e4ca8b3b103a00ec33387d904d203a44278829086e2a241a3844708a620bc10386b50ae60dc41c780df0b5d081e4d4899511de17241e58ad10ac60ad431f864515de081a2f6c719168116be407832a80772cec333826901d21c343f9897b11de10dc5448acb08a600ec51985730c0e0dc43a34517827e1c9a091c1a1057d03a65a28b3b0bca16bc333837b01d207ec383864b0b16067c4098a8481d303a43ec8b451676179413485af0cce0dcc1bd88530a2e27b44098b4111de181c3a689030d6a048c34787b70bc22532074cb451676179413485af05ce0dcc1bd88530ca6191407d858b13da07e44098b41132a207447786070d4e240c35a80e90bd916be3ec866d168a2f042cf837b00aa2cec0d585e50b16298c32985808a2f067c4bc42df8fb226143db831f029e1d5409582df049109ae229826a80ab2cec0038269026a2d1428b8b41021e1134254816b0bde26a42d78609056e040402a46098a2e2d044d485af0f020692303c5f504ba172228bcb450a2e260c2d785a90c0e262c4c38b3b04d204d440e860906e60604053815f0075182609a83608c0f0dec1f845af96760be402089710b5d06060c087b48b53179400b89d48a2f23bc28b89950ec5145e59d898d168a04d42ea892f00761dac1b083730b51016e02d896709aa145a2f7cb41089a043c3c886ac8bd70ad449f81f2801f2cf46638735001d04ee1f684ad0b9204ec49445d7959e21fa054c44b0151174653088208b031c5442f86a686bb1c3417f4017967e2b2c5858b05002e11a45a2833d168a246422a85df159611b4000832b15ea23bc1ae84cb07c323bc4d487d90cf21a3c36d86070a8e0c2c36185ef11fd0c2e3ec859b06161afa1aecaf512ca165447f4017968a004459f8acb08da005c000899511de0d742348aca86bb) (ReplayFast.packedGroup 6 0x13344df414d904a2cf20a4c00700fe0214449412994c204a2091cb3d0b7e048a0a3c9b713520df2094c5390639049e4d382b482170cfc0cf40ff83120ada009cb3b001a004c59440e981d22cf2070cb4108960f6a02ac84100a901b60358922807f03845a28dbf000e2cfc6c0803b109e042c78d832b15ea132c47780ff05ce0be417b82f10bca00fc0d284fd1d322d0478483ed132a133440e806d048903fe0038b45167e0384085846b11de0cac26584c709822bd478d8dbf1b0200bc01d840501fe2d142358405167e038442788ef0656132c57a89a9005e0e54256807b0bea1c340d781ad024626543b585b10672051c152812706be207c18282c9063a190429d820681ff3a6400484cd06c216c40a380ff072e0e8c2de86b7061a2d04784806d0b2615843a340ff9b7e213c4d4832b15ea2d142658d951d32265426681291cba3aac78d84b71a6a08e46c08237095e207c1828e4905920c4c32082590ab21bac4f380bd05da278446c89210dea19744e18eaf14fe116c07f8703079a3c2a094ce5d1d563c6c25b8d350472360411b84af1c921c44189864104b215644f382ed13c2248432e8129103a2d04785832713da157c3868eaf15fa19644e141298dd6392410c8b0b160a13344ca8e99168a19b419584cb1b2a2bd44d48eab1e36213c25b8dbf1a6a19a40e488cb017a236437a89c31d5e29fc22d80ff0e0627b40d28f0b0e1a0a8447d8837154a1b4c3a184ee80db36547558d35047208dc257876d0dd61bc44f389e10bd20bb409488d90dee19742af8eaf058a148c4e68aa30a962c840368afc82531bac69a80bc824f0d6c4b38a65106e0bca091cb3d15fa0542085cb3f005e26a441a812316820564477800906b2258c085412594c20b2c2728286824723bc07088ed15e22cfc01783e7092620d44d4884f0432258c4af8b05161629ac3e087cf0cda1732085c83504322c2c582884f1352058c57885cb06b217640f7855712be08b431d83c514d503865a2837b07e100be017870d02162cfc2df85c30d1e2cf45a2820b095223b424a837b06ee2bd409189030b3e079406f80e10b62110c4074123805e2cfc386810b168a12a424a8af50b861a3c3cf879301621602085cb3f0076170c017868f0f3e1e1c5a08989130a208c416835912ca1e2a058c7390e76240a054c96108ad02263418a5f112900be0448e4901622bd44c4898d131e25fc01d8d3504723aac0178b45007625fc044810b168226340d080b115ea0cc4305853b103a2cfc53089890f9a0afc2b1813b06e219bc3a4866d157e1e2a017cd9515de075c5a285f1167e36fc0ea8d8102060cac1898b3d198e2a8c11b8e9906f60dc419e833f196a1cd41c381bb099a19b40dc825f04c21e3c3e282ed0cba02a45a286850e8e14ec017860b13aa0daa054c0a914c2182c55b85fb06721fac17587d90f821f1c1d882b5095606d43e940a98e6a2d146df803b0be20e1c57a8af106560cf41bd81031b023c6c69a8b411e160de4254832704ee27542b3802905ca02a46d482e9138206fc1ec86a507ad02a626687351d3236fc72485230a4a1c04757807301521f5c2498d4709c6098a085c0b115ea0b6a084c19d0a0902265a285f1167e16fc59e803b1a6a2a8c65a8cc70472360411b873504be06e41278dbf0442044c1c385551d56170c2e082e701622bd44c4898f12fe040c74c84cd05da022408485c506563c6c1f88d470a42126c2b7865d02160fb42548f0905d617042e185c51e363a642df8b3d0e5a176c2af8eaf058a234432b410b85ce0cac1f884e31a8e0cf42668e99072e03d47558735196a0e8c6df84950f9a27541b78d95006609bc55f87470246137c03e81c113ba0f2c6d48967044a042c5768f090abe3abc4e183210589022659f898f168212a417580888217037c23382d91199042659f866d131a17042e1858704e9040e25683330e5502c60588b4481eb03743d340b181ea2d0425480b1167e263c175808881eb263459f85c10b8619b40848b3f0b82170c08181ef029e03d433687d90b0104262c382748207263c4c48b3f01ea26140ba895b0fd61f043e380fb8fb219b441e864102ca2c6453784aa81eb02c41738361167e16fc59e8147028602c41cb82e7168a0e8c1f880c7071216c435b83a706561304407856104fa099424e87470e5a0c0c07a807103a2299403782970582064207ac27d01ea0a8c27e81c1032503d64ea84fc816302c45a240e981ba1eaa058cb3f131226344bf8985007602c40d087cd065e212c15f83ed16820dc414c85c90c1629842e886b504de2aca058cb3f131a25fc058837b07e220f410680970d4d02c659f85bf198e2cf439a85f11b0232d401d8d351b2a12247248aa3047208dc12f81b9049e36fc1c38213099a12dc25783130aaa3aac24585c30b8226344bf832b0982131c0588b3f131226344bf8001120620442cf85950cd206ac165883d067201bc17c83730bca162c53981a5030213f42e987211682074c5678a9c81631edc2ec864b01d217d433a85e5035e39741c586f50fde140c05880f5167e26344bf860b103a18d43b286a704ca196c41e40f59e1609dc07a84b70eda20f429183390fae169c17d83f50e0503d635380970e2216c410640b1896e3aac2818b411e1220741ab85c50c6a09dc78d82590d4e03fc29180b081d3))) (q (ReplayFast.packedGroup 6 0x27840828228809f18840278383136e2802087c7fb13fe039c0c0401580d221440fa8b3b007e14dc530810f002a0cf440e81ce821f069403f82b680d307d459d8007168212a40ea8269026a24342268781021e17bc0b589d500d107565a081f503aa01fc15b41d59b7e001c6c081b9198e2a8411b8d3504421b8c4f084b7167a2d042498e5d090216f472483130ab22cec105885103ea00fc76588430b5623b403c832b035e17946ca8ab9161a16c41bf86111d563a644db83af08861c444d08835099a0bb455a822703b60d3c46c8a6504361b820e7cb3b0ff616ac43d858b07360dfa0dcc54b167d06d619984ad035a13f20a4c149167500f65a1803d167503b60768472836703b429f419f81da11ea0cec9950b59066633e832c80b3001c02c40e381c609fa0cbc3970409064e3db8222817f02fc5a14191811a13b207ac0f5167501b60368b4082cf059c59d418f9396249a0c4c50d1689061614e8b44820b041407d4181802e2cea085c10b167505f617c851682f713245a041798cea2cea0b2c3411689058e59e89b513ee1232030c8b111661afa024cb3b01560bc459f87d9107a08340fe859512ca23fc57a8af108d210142ff860f0a76058c20583d902ca26d445b83b511722cf43618653053e012436a81a9062201820b2c359106e22c4459892b07f1058e47f8af5059e08bc1da415b94060024530881d0c4210bc59e81290ed216ec46982b505362502031c165167e00240ff8b3b07ba0e5c173866d02c623bc4c7898b161618143fb80b106b220dc458815b00c5058e59d839705ce2cfc4ff86050f4622ec1bf8039062a058a0b2c46903fe2cec1ee839705ce052c4ff8b3d09e21424186850f0e8e22742fe40b1866a2cfc3ec866d12be258c4b282b5055a2c641168a6f0da60f1c058868e82c7121c031415d8a8e1b2a0a9cf0b1222392425b86f5138605443728473047e06141a1414b805e086209dc20d114e1902093c31d024e2c6440b81f307d6054a093c8ab08e10466108840081f7351c23a824c81db0d0c11f40e7835a0ada055c3411689017e5a2859d0682002433686ed0346014c4ab8705116215a2026cb451b7e02ac69a823900122c4c50380390de6360437189e102261c1c2668eab068219b43ec84e31a8e04ec74c8321072e0b9c597802f0f0e3b2c48583a507522cf4662859d01320b5c65a88230aaa0bb402f804d001219b43ec8714809b1b64128849b148219744018407009a129c37682b50e0a19541dc855280bf2bc41684039968a0d04004866d0fb20e5c1738039165e00bc4858b3d0b3a16dc2dd805f15e2194426c8417064a29b459382d1108e057426e8a1d0cc5017e01c82e7072e00bc4858b3d168a16745978341067e0cf4336805f0fd609bc3e087c701ce002433687d90e29039e07389610346208c0be88050a7a0fb40fd88e10ef1039e5a28eab099a04ec74c8dbf015600242718d3504722c4c5038d4705ce0e5c017890b198a291422489e10c4e09e41e18d81043e15541768b3d196a0ea41d28ecb165e0d0419086d904a2126c520865d1006101c02680fb094d017e5a280ab00120b9c1cb8039005e242c1c08b2f068204ec3c680e715ea20141f6805f00121f6444e8b3d062a153c098857e81cf2cf42ce80090cda1f6437681a3024e046202fc66d024d013678d83a306f23c24488856b009a3cac796842308361074132819901ce03b2026c9110a7e08fc29a8342807319b43ec851509de09bc0e287c1072e0b9c2bb8b410072242c302403985ce0e5c0ac8b45027600241a0866d0fb22c2c4be837702c62bd45e08af108d20d9440283ed01521c5401c81fd031e13ac0f940398cce00e40268063106e0c1c2558a170569013614481f107fe0b0c02f831b009a052a0b1c0090cda1f6438a80090cda1f6434a86cf0c8105664db8983070104ee1998b44824f1f6417387d308de169421f41198e0a2cf42ce81f30caa15dc3be8b4081571154125406f89c634d411c8b131a8e36fc22f821e806b08e411b86e301fa1a5a00bc397002e2cfc336806f008a00d447b87fa806b01bc5a284a9168229842fa881d093e2cfc3368045002600d41ee83ed05ce0e5c055886110ee21ac4cf831f106e20b408c89650af60564470848f067a049c13786990c5207bc0fa854d165222fc389852f079d049e435886105ce1de40fd81ef0a9a1dec389850882330c7c4138a61134e20743c58a6904de1f042368a7914de1424255830d11c212d2055cb3f14c22074336839701521aa449c87490e0a1e2c13780ab02322b3c4d38a9f0d3902ae0548b45167e19b440e86a90f161d241d1860504de0b9c1cb877b015628cc2844017968a2cfc00b82e706da0dfa022c3ed168a2cfc01785f509522d044778995043204ec0548b0516160ecc0e74035968a0f7403783ed167e19b453a883506c6151c02283dd06c615441738b3f002e00d41f28b28808b011442788c50bea12a4437886710da06c40938b40808b0f7450083630a8e0fb41c887fb068212a45a0881d02ee29843018415008a18bc43581b280df2d141738397167e125427e8af506820cf419f83dd02c611b45dd83cf0a1201bc222830d08a21304263883d0c8214e446786d10a2203cc3a34163968a2cfc33682e702b70d0457a8b3f07e22c6441e864082b32bd44cb41519d56) (q (ReplayFast.packedGroup 6 0x3b2c00e8575096e36fc69a8a61059208e44e082370316279c30885e713c2236417686e08117063403a84b080d302341f880071b0201a469a8239046e008400e89dd1b2a017472e80011d5611ac78d814d1d322cec0138ecb0aea12dc6df8b3f06562bd40458147155e0dfc0ee883709c21f6c2ce8021003a0e5c4d0881d0a9604a434782c70c7e046414d88a3081218a40a7841e81172cf46638735002e0dfc1108e4913421b8c2f3881d196a27841768129070e122449089c1011502365a083f111da0b540d7833881171bd4291865d13861f5c40181510ada116c44b82810506035a034c46b159501760048b3e804f2cec01f8027167600bc3024027804e26b459f8125038e2cec017805d034201a4265809f0216162c0788353004a153c0bd4027824a071c02e81a10996027c15f83ff05f20ddc107820906a6009c067405d80ba049459d88ef007600bc59f89a9107a2eec2a3863b036a0ad4459830680bb2cfc3ec81250cda071c59d88ef005e001402e8af515de040c56e832b07fe194c364870506522594045837b167e0234048809503f6031415b813706a60f2c014408b8552022c049819281172f0447781ef105a0c1a02ecb3f0fb219b4002805d0e0e192c09587dc80bb2cfc33687d90e2e23bc0a9808b0126166c02e898b1616260c058895682a72cfc33687d90e2e054c33686a710b614cc4a6415383de04b659f866d11de26a4353885b105a2c641ac8a790161049659f866d000a1f64096408996822074530899511de2cfc0a689a9106a29d40a9884f039223ec0448ad1024a2adc46587d0838f11b401d8b3b005e2cfc234803f0cda071c59f8b3b007e19b400287d90259071e0da81a1008a1f320dacf1b1d5600742ba814d1d3217c46c08d35047208dc6df8b130bce0bb437189e1167e19b44d488ef000a00846ca87d9163220f430889c10c8207cc15a88d915ea0bcc37b88370cba0c5c29182c51d5e1c0422d80fd13ba157c784851d08121c343ce83fb0cca25f446f41679d5e157a0a6c07b168502b629d80ac80f7059c0da8167167e2cec0a6884f00f612b401f866d005e0ccc1ca8179079213f4081870d0bca20f43ec838503722a6437c814509060b2c48a8b24836b2cf42a78b3b005e0cda0b3c333167612b40da84fd035e2ae20a6cb3b07460b9c03d84ad06660e541e484fd06561c343ec83850e561304263866d038e2a641e3802f029a09bc0b386b70ac1071e17386391675070e7858b41036e0a54359819e837f2cfc5a287d914ea19b45a186810002091a0aeca7502b906f64ca881d14c2172c14787c8837309bc17f40a7838e070c05341ab835a06bc171417b8b3a1f6c27b874682ef028c343878b04de1dd20bac1df171e07a2036c2b700da07b208dc7c5023505ae69a823909c62c220aac1ef0d1e193a090c2b713f9040659e859d07e61f640c88053053605d421c40f186e20caa075c3090379037606e80f109f5034642080eb0fe9020e59a89d2809726dc4da8047967a0a340d08001008e0a441a2404781061f34265846b02421ee425283ff02aa0344023804b03e2040451f41539682213c40e8402807b00f45a2411f8dea270c75787f1080e225c370856b0a5615c40cf410f80763b2a082c65d0266200c07ecf0b16823c6c193800c81db34d40c5845f0c6103163ec8464813f28fc034c4cb023e0ffa027c8970ada0a0c008402b84de00aa01ac26f06cd00563238a3700d61c8a008c5270c6e03b4295853108c5003e59d839904d500362b3804e8003000400680c511d900060d785e500020cf419c4001835e2cec01f81ad001a17943778b3d15e2082c41a814706560dfc42180530b3e01a459d803f000e068400681ad0bca1bbc59e8835028e22841be83af10860cac75581af15723a6426684b7167e002472e80351c9236fc6ca8cc71542075c189855905da1cd410580151d96360400081ef0b963c2c09980110b62113422183bb1a6a089c7958cb504420e1c24486f50a46270c3eb81510ada0a0c25d82fd14f615bc32e88030a5a003a008cf0b0022360455082371cba13340d08d95035e06b42548eab07c6299469a821b0442242430889e11242197440189110ad6054c46c8da9044e06fc22183d480d307b4447804b013e0d342d8827d0886203a007c1b70c6d003659f8b4114c2003c00681ad035e172c07e400d80d2003c5a08a61106a005440e8177020a003c00680110671041615b814704ba22842be40fd906a00d400a881d02ee1bbc0f78b3d114226dc0a3819d067a186c447406d83562cea034c14306c2003e5a08a61076e3c2441a8eab006a392425b8015167600fc7658dbf000e2cfc6c088530bca0bc472e8069020a07ec0da81ef1d3223d440e84cd0c6a32d423f823709020c4c2ac82ed0266003c4f089210cba200c296819f0a6a244403685d3056a044412180fc820b2d042c581f90b9607ba07ec17b03e6163c4aa400f9b0211fc11b8b3b0dc61bbc007406990a62d044e48586809f18b40cf4035967600fc173839706fe2cec01f8017167a02ac07e40179676168c0874015967606e459e803f10a201a40278333099a3aac74c81f5056e001c07380ab002a3c2425b8d810372331c550823709022cec59e8735007e3b2c6df82931cba005c72483130ab20bb4099811d0b9e34d401a8aa3196a) (ReplayFast.packedGroup 6 0x248425b805d1d96197478582771006004c2f1867d0a9a007400088f1109a066200ec68f0db604ac1aa82cb056a205c4b4890d1a6a0b5c37a89c302a2070a009c66d167d001e59f87d90e1a0d743ce812b0d161a344c581a6800b001459f800700262d04254866d003a20d453a8af100421f343ec8651165a0d542d988f10479008600e815d167d00766df8023007a36040038d470306004c5a080811a6a08e458986e313c2007401084251e163c6c07080688047004c5a084a9002617bc0114027967603fc310402380262d040038b3f0cda009c00280490046188405587d900ce2cfc3ec85e280cf11a416184090bfe0ff432982490e0a25942ca88fe80470124003801316822cfc3368005167a1f7c011849704ce02ac15889b50029008e0138013168201240038b3f167a1f7c0468e991a8e34d411c8b130c4e36fc2718a07198a291422489e104f22cec755866d003a00847858ecb004615d425b8d950e2e04bc65a8a09097e155424d82ed148204cc32e8803038605442928e4908960abc033408d85e218e459d404980262d040038b3f0cda2cec17880270a9e22b444d8b3d162a18841d5819d0091022e40e82330f161c1429c84290f8e1f0428887e111ca08d447484bd12c61352026ca2b1e11010e33687c30f15005653687ae8027001c0138005167e2cec00a83970cda004c4ff86050c2a01d40264013800e00540c080431e362cec013801305ce0e5c0a68e991d961fec0d5833d0066235c755803d1a8e36040c18b8f1cba008400e89dd0aea36fc0b585e70dc60bb44f0808b1b0234d46a38dbf08be18c2045c2850cba200c22d856701163c2422582af0812029c1ef408b922214d40d94075967e06843ec870d16760e5c59e859d0a9e12440d5803302c5010e00a8007167e01d40038a75106a2cec00a83dd004e001459f89ff167a010c47884990f6101d60c0870d03421f64336830e808729d459e89b50fbe153c1698099108a036200ac04300ea29d45788015106a001459f81a1094616cc0ae81f280eb36fc72480071a8e00840a682030c4e0c4c5128005004e010c03a86e313c21e3c74c801d13ba3b2c2ba84b71e36022c003804309962cfc3ec800505e211a416189c707f2194c10082ad076a018425180848117397449088f308ee28ac7558f090cba04cc4018567122214d40d9408592ca0d6203acb3f0fb205346c081a1007a1bcc2518adb0d72164438781f28087001c6a38b3f004205341018a251d3200744ee80271d9615d40028dbf00863c2402e89091e3627840348adb107a01d46c08591087607ca03acd351a8e117c724862706261e3c75582ed0266159c271821f0f8a197440189110a6a06ca034cdbf1c92001c6a3862706261e3c0a68e99004e3b2c2ba84b71cba2484479847702663aac2b3865d1006244429a81b280bb29d444f839e8087001c2048b3f0fb2009c0028b3b008611a4161866d0bfe1c5402e816500d20ff432982ad00c21dda02ec66d0c4218140048a61103a1884217815b167a04a43b4842d0b76234c14d885c8087001c724814d1d32008400e89dd1a8e009c7658575096e36fc59f8e5d007a360431581831d560c4c2ac82ed00ea008400e8b3b089a021402182a70bba1c6426d82f90bca0174083407582d615744f080ed0dc23c6c034c5cb04b501761f7851c800f0004235808b00d20bdc17c808d16822984003800108d6022c03482f705f21794173808d16762d0440e807501220974049806d0b3e162c038881309fa008400e89dd1c92214c6ca805d1cba3aac78d814d1d3236040138ecb0aea12dc0028dbf167e035c1fe86530e9e027c0b680b704d2073469a8da9047209ec11b83130316279c2ac861113c20bb446c86e0816f167c3a7881d01e207cc15a8619027a24dc4d08ad3166a0e0c2eb8053016e2234246409f800211ac045800700d217940488813167e0bdc17c82e7011a2cec5a0881d00ea0974049806d0b3e035c1fe86530e9e162c0388853003a1ecc04f826902ea033c17a40f1903a033a06bc007000211ac045806905ee0be42f282e7011a2cec5a0881d00ea024412e809300da167c2c5807109fa129419584c7102625ec4298021003a228c20787b309fe027c134817504d22074002801d059218bc348808305ea07cc15a8a9d01e623fc48b8512819f233c2fd89a10bad027e003800108d6022c03482e705ee0be40468b41103a008400e89dd1c92214c6ca805d1cba3aac78d814d1d3236040138ecb0aea12dc6df8d35059208e44e082370316279c30885e713c2236417686e0812711ac010801d0ba604740a1811107fa057c3244091800e0004235808b00d20b9c17b82f9011a2d0440e8021003a277472488531b2a017472e8eab1e36053474c8d81004e3b2c2ba84b71b7e237415b815f0baa34d41648239138208dc0c589e70c22179c4f088d905da1b82046c07f056e069203ac0751e5620dc000800708d6022c03485e505ce392417c82f710a6365402e8e5d1d563c6c0a68e991b02009c765801d0aea12dc6df881d011a04d40a485d502be3c2415b806d1026167c0ee8053198e2b4c55080f9046e075c4e089e7062627842ac892105da197409988030ace244429a81b2811b001c000846b011601a4173881d00ea3cac72488531b2a017472e8eab1e36053474c8d81004e)))) (q (q (ReplayFast.packedGroup 6 0x152c0c884e10d1e0b1c14d8afd0d762a0a008c01b1676007401f8021108605342668e991d56397400b84b71b7e36540078d350472075c72483130ab20bb400980c7007a360411b8ecb1e36331c11089090c222784490865d1006116c020814d099a3aac00e8b3b007e006c00b8e991b7e00f46c0800f1a6a08e411b8cc7044224244f089210cba397425b8d9503ae3924189855905da3b2c401845b00262b8c0108843018e1cd42718f1b103a18d465a8aa301de122437a89c302a2225c2b5801100460a0c784856d041627b43eb85e50a461984113404196823c2c105832713da14b403985e502a219842c489c2806732d402c4021829a133474c8eab1cba007459d803f0036005c25b8dbf1b2a003c69a823903ae3924189855905da1cd401e8d81046e138c76580131e36001419f833d11ba2b8c010801d167600fc00d80170026237457180ab1d56003c69a8ecb1e3600142a789b50b3a066c215814d099a3a646df803d1b0208e411b8d9513ce2784490865d1006397425b81d71c920c4c2ac82ed09c62cec05e88d9023d0086663822112122784490865d1006116c010881d0c6a32d455180ef09121bd44e18151112e15ac008802305063c242b6807f0fae109c48e4021967600fc765814d099a3aac00b8e991242197440180fc803700f46c0800f1a6a08e411b8b3b003a00fc765801308d63c6c0a684cd1d3239747558d95000a36fc59f8b3d198a00844da8221196a2bd448486110bce0cac4f0827305da02ac46e8285113a1974215858d100608740dd845b0a460b140a888970ad60044141856d086a1f5a007c01d0baa02fc00e813508d605245a0896f15c620742ea8b3b04d2003c01f8b3f06562bd426384c10042210c02b8033167601042ea813508d60014027829f016602d400d404f81be01b41e982f70e4900ce04180710b161c941e9827d052e07040e884fc80432cf4302819109c2026200ecb3b00420e5c173801d00760db41bf401d829a13347558dbf1a8e00146ca803d1b0234d411c82cd13c2397474c802103022c4c02482850cba060c2f382ed09c606b459d83dd05ce0e5c00e80131e3632d418b8055005e3b2c15c837f1176200c01980ab08b61d1c44e842b00ea148c39a80f501b6030416289dd198e05442b3804e80ab2cec010839703022e3c302870d0372015459f835d0f821f1c3ec8515107a053440e8a6100ba213c4ca88ef11f62c2c18080b1110a1ad41e5405d829a13347558dbf1a8e00146ca803d1b0234d411c82cd13c2397474c802103021c345898049050a19740c185e705da0c5c59d83970c0a03d449a8523058a3abc53f845b171e06e402a84e31d9600f46c08d95196a0c5c0a684cd1d5636fc6a380051a6a08e416689e11cba3a64142865d100600840c081ad16760f741738397003a004c78d82b906fe22ec01980ab006e1d1c44e8567085601d4291873501820b146638151009f090402740499b0236fc076403796760e5c0028f2b1e5a294c20e8075053e1d1a010c01d007a36046a3862b00263c6c0a684cd1d3239747558b3f0fb236fc59d8e49096e0c4c2ac82ed00921c3402e80211a6a20f411c82cd01da278437a808713863abc53f803714c2207459f884f132a052c47d83c703922adc58588cb0da500de765811e8043017401e80490bca00746a380131e3636046ca8dbf1676043c134803700420c9c2718b19196a11fc10182cd0c22278403380e3161e23643c281c11b51019e0a684cd1d563a6472e84b71b7e00f46c08d470c563924189855905da1b8202ec049171e1794386814d1d3236fc00e8013167e1f640028b4100ba043c3568a71006e103436f803d1b02351c0c184cd1d56365458c82b500ce200c32e892113c2279c35784cf0855019e2668eab1cba12dc01e8d811a8e18ac72483130ab20bb4785813301f901760098b41064e3c2c01e814d099a3a647558e5d1b7e36046a38f1b1a6a08e416689e1124219740a684cd1d323aac25b8dbf1a8e18ac72483130ab20bb42af806f0971012600e8d47002605342668e99007a360472e8eab167e1f646df8049003a004c78d814d007a2cfc3ec8b3b00ba207459f8b3b1d96043c42780450c6a20f440286a680bb0084254832713da104402e844d0a0e236c54984d10fa60de440e8b3f167618d41a882b517c623843bb89f3137501762668e991d56397425b8dbf007a36046a3862b1c920c4c2ac82ed1a6a08e416680ed13c21b82024cb4113da0de4024803d168227b419e833f082214742548b3b04d2113435688db087a2a4c1f484d1028200b408340499a6a20f411c82cd13c2248432e80491d960dec35380970645012678584cd1d5612dc6a3862b1c920c4c2ac82ed0266200c07e40219e1205342668e991d56397425b8dbf007a36046a3862b1c920c4c2ac82ed00263c6c002813308fe0b344f089210cba200c488856b0041008e4888d811b2a133475586310dea270c0a88eaf00e6095408b40219b2a00f46c082cd13c2397425b862b1c920c4c2ac82ed1e1204cc114819f04ae14d200ec66d167d004e59f87d91676000453a801303021c34336883515e20f74029867d0db618ec35380ab0ff5004e0a684cd1d323aac0008d470dde331c2a0803d1b0236fc53385e705da2a8416689e114ea20d45788b3f0ca239743ec8e49037e) (q (ReplayFast.packedGroup 6 0x25f44c583170a46007c72485250e02116c07e860b0bf62adc15a83b0802f13340088e991d5636fc0098d471b2a002c6c0800f000e2bc456d8d3504720b344f081831626044c024855505da2bd400d865d1006116c00b82f10cae0cac0558f1b15de2cfc3ec881d003a13340088e991d5636fc0098d471b2a002c6c0800f000e2bc456d8d3504720b344f081831626044c024855505da2bd4234801b0cba200c22d801705e2195c1958b3f138e3c6c59d803915da0c3478489110ad6067c29a80371e5a3cac59f802f0372034407580dd1145007600e82171e1214ac1df8567045e067c3328535112e05444e18e711ce61dfc28f876f11ce072c15a8137097a24ea010c3b51139007e59f8b3b06560dc457f80050072039c01280630826199a00ece49090a0c5c291401b95b63a646df856f09360c5c291401796823c2c2bb81331c921d0407e400b801e0bc40038af1167e11a44e38af500223a6426680131a8e3aac6ca8dbf167617c426986011d96002c00b837d0156007445d819d1c920c4c56d8d350c46138c11c845f06962c4c0c28ad505fa1ac4785878f0f8a046c0824017800e2bd400b80ab0655005e009800f136e2cfc30082f1000e2bc423489c715ea1f6432b8adb0e42188c15a8359106e06a43298060800f004c00782f1167e1f6459d8469138e006c328889f000e006c3778b3f002620f459d8021005e003c59f801b113e004c00b80950259005e59f801705e211a459f89c703ea07bc347818f00522bfa00bc2b703f62c8a003c017003e2cf4017899505ba09240de800711da2d02010c00f05e22cf41d5819d015611a40108405167e006c44f89c700221f640028b3b121600fc0fa8033167a003c59d89ff05e20eac0ce8013015611a4202801b167e271c3ec8831102216cc2148022806707bc34780c502aa063c2cf8b4101d21e2411580a1053e026c0ff810d006605d201fc00f167a2cec4ff82f10756067400980ab08d2101400d8b3f138e1f6415b81fb007e20c440885b30852008a01fcb3f113e2c8a011c83d02750086007846905e22b2a00fc00f002e2caa00dc013167e20f4007846905e200842028d3500362cf41d58b3b033a36546638aa103ae36fc0098d470a82299c48489e104f2062478d8b3f138e004474c84cd1d5600140198d8105760b5c2aa82ed0082014c49a8523093615bc32e80571676003c178846900362cf41d581890026351c0088cc714ce06740108509167e271c20280331b7e34d46c082d70082014c01f84cd1d323aac2a0890913c2365455081d704f215541768f1b0046007c06d804f0a7203ac093404f903a1dbc59f846905e22cf41d5819d0312271c74c84cd056a07cc3b98941159a2b4444e8b3f167a0eac59d8eab0fb222bc4aa859f0e72034c06a805102fe1fb415e8ecb162a0152011c005001e0bc4009801108d2006c6638b3b167a1cd41d5819d00422cfc4e38189080a00cc6c080410ab6207401f870d12f63aac78d87d9126a07c401184cd1d3236fc69a82d71a8e1504533890913c2365415d8523093615bc32e876f1542075c13c855505da138c15a8539196a089409385771e12270c0b340238796250403e83ed092a0194263826f04da1e2c051813b0d6e27fc2b0839d009e1ca4011405796823c2c2bb832702d2157a02ace490dc1014e00180e9056a07cc2cf81a3115e2552027c397165e05642744041831225942ca88fe807f003c00d8b3d07560bc40c4803f12ca165447f403f899a004474c8eab1b7e004c6a3801b198e1504533890913c2365455081d704f2008469a8b3f001e0bc423489c716762cf41d58189033a10140198d8105ae155417682bb09c61cd478d80050ede00fc05180030a721b44215869b0a4609bc24d8cb50ade089432e89c31d5e049c2bb88411e1227742af403f801e11a41788509075606740c48b3f138e004400987d90bf201f409d8b3b072e27fc1868abf078d00ce379862303ce2602011c883110a0e5c0564021801e0bc42348aca8037003c59f80170035007623482f10809006e4da805e802f2cfc0c8859d001e0bc423489c700261f6459d896b00a6005c59f81910b3a003c1788469138e00440098b3b0e1a1c2456488ed1682006c31087f705ba23bc1cd8393103a10140b08a808037167400782f1167625ac0298b3f032211a44e380130fb204041f984a1053605c40b9895702c20ad42c9854301ca0acc0cb8614802f005c59f8afd0b3a003c1788b3b12d6014c23489c70fb218843fb82dd11de0f1c1e8839b0dda255c31f87c1038a13cc4c58b0b0dfe10c200bc3f3053610e431f812302e205cc2a180e50c3a1954159818710fd004600782f1167e1f641998179167a16744b583f30022150c0818191053618fc38685f48027003c0048b3e80232cfc59d83f70c71003e7558b3f1b2a36fc59d8e5d007a05346c08e99099a004c78d801d007e11ac765800f1a6a08e40eb823700361cd406380171c9212dc189855905da0084195884315ea00440a180230fb226d42ce854b03221384347829b03de2bf40a2863f12ae07e42cb858b059614e448f8925080a21e2011ccc7044224244f089210cba200c01184b71c922cec01f8ecb1e36053474c8dbf0bca13f408f84a50065008e1bf8399023e32d402c401180420cac57a801d167e1f645718011136a) (ReplayFast.packedGroup 5 0x12c023892f103a1ecc31a85a080172bfc00c8ecb00f61334755800f0002351c00583491d32005c7248d8109c636fc69a82391626117c10f87c50cba200c31583130f1e0bb478d8e5d096e047a005c00b1676003400c807b000e28ac5a0881d167e004c3ef84cb06560cfc3e683ed0342128c00282691066009c51f858b03ea00b40be80310a9e0f3c1e080c301922b5c0b78215056a20b44a4894b0ca6055c23e400b801a005c59d800714562d04530881d167e004c3ef84cb06560cfc0d0800500060f0400d8833147e162c0be83cf018603240658215033a002a006c00714562d045308b3f00261f7c265832b067e1f341f681a1001a006c419858b167e0d94170400d801e360400c8ecb0002001c5158b4100f6004c78487cd07da068478d8eab15fe003200dc0a3012e02743ef85c70cda154c088846d0f06162c1a9400d9b7e351c0c18cc514ce1b8c4f08b3f0fbe001c25184cd1d3206042f38921136a153c176865d026204cc40187730019006600384cb06561f340d08b3f167600ec1bd83650cda011200bc00703422bfc0c0401396762cf40038a2b16821f341f6807b0342128c0028b3f103a298400988330ee2045408881d303b20a7c3368687166a02bc23c89408027001c5158b4114c22cec59e87cd07da06842518005167e28fc016801303fe07c403b801900b609bc1348ab280272cf400381a1000228fc01684cb06560cfc2c58dbf001e36046a38183198e299c37189e116761cd45158f0916821f341f6807b09463c6c2668e991d562bfc72e81810bce24841e784b71c920bb432e82770026025c2418ecb045232d407d4013903a36046a3818314ce1b8c4f084cd1d320ad44d888e3196a3b2c07d86e0801f2bfc01e400180f6133474c8eab000e36fc59f800f1cba00f400088351b02351c0d08183030239243068b3d198e299c37189e1124219740098ecb11de1e844d4884f0aa20c7c336808911922bc403c83770741004e2668e991d5636fc6c080011a8e18ac18984b70ab20bb46638b3b167a1cd4003880308b6004c0a889c30dea32d407d401383860edc140819f0a6a01340db4011903a0e6c04b80a3019a022a007c2f106c9002e32980f6800f001c57a832b0156003c1788b3f08d2271c00987d900161cec1da806100420214156400b80262cfc41e8013000a003c00382f115ea0cac0558b3f08d2271c3ec800b1b5610ac3998020801713340088e991d5636fc0098d471b2a002c6c0800f000e2bc456d8d3504720b344f081831626044c024855505da0bc432b872115ea0cac0558b3f08d2271c5e087d91676006c32e80171d9600bc1b881b909ce))) (q (ReplayFast.packedGroup 4 0x16dc57885970e1213d41b4807d006a00340ba4011967a1eb448589ff14c2004400e83ed15aa2cca00ec81d073600043388b3f1676135405486a909ae0ad4021878b00fa00341378174802b002459f801b0156000433887df003a029405c89b50029007659f8017003602ac19980010ce200243ef8a6d0032004c1788007167616d400e84a915e2078c0068368803b00741f68021089e0ac43178915003d00860f9806b0965007e2a48194803b1f3400340198a522a2c00c401b800e068415f4019811e171442a40178002001c0d0813f027228fa009c007002e01ac009401794562d02009c00702221f345158252801f132c003400980122cfa005c00700160ccc1e4400d817618bc22e400b800e002c1f687cc8017000459f800911de001c2f881a1007619c40028b3b00162bc425482db00f20ddc006881d005204840fd810903ee0f0433f80e8801b17c40038b3f000219c401d8009001601e41bb837105b62cec2548af1132a23bc0d0800503621ed43548961001a00ac3c5400d805204840fd810903ee0f0433f80e88017265430f88ef1682207453088fb125202a4354860312be1e2c31787c70f821b4c19d82b48003002c1b08001000e132c005832b067a0cfc5158b410f9a0fb40d084a30f7620dc20c8b3b10a60b9c17c83750b72) (q (ReplayFast.packedGroup 3 0x2d041f688dd11b62abc006800b00060f040088b3d098a194c0d4859d106e1d2c4a889b7001d00460038005001a002c00183c10002132c19588db05b62d041788469155e1f341f681a10ce22cec1d5800f812e20740ce874902ed003600384cb00020cac46e883d167d002e000800709960cac46e87cd07da0ad459d82db168219c426a82f1167e002c59e87df101a0d64253874b00c1002e59d800709960b6c5a087cd07da13543f182f11252242a004c0091682001c00782da8013006c19980ab002e004c005800905e200043388007000a2cfc59d801100360ccc0558017002600240008671167e1f7c5368019002a) (ReplayFast.packedGroup 2 0x168a2d0c0018007007a06840c084b71c9205342668e991b023aac00086711b7e2cec3e68a2b057e3c2446e88db1a8e34d402283490c56138c11c8ecb04761594589845f05da087c09982288007001c265800301560caa001c00908d2001c26582f1000219c40028b3f1676068416d87cd0656))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4040000a0a0000080a0001000000004000084084000000420000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4040000a0a0000080a0001000000004000084084000000420000004000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4040000a0a0000080a0001000000004000084084000000420000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 53, 58, 86, 91, 98, 103, 122, 156, 173, 175, 183, 205, 207, 213, 215, 234, 242] 0x4040000a0a0000080a0001000000004000084084000000420000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j16.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 49 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j6.mp hpred)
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j17.mp hpred)
