import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1656c3584)) (leaf 0x1c22844f899)) (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x820c417811) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0xfa1b43284d) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x17e2ec5983b)) (.fork (leaf 0xfa1742d855) (leaf 0xc758723e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f63ac5586b)) (.fork (leaf 0x15623445883) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1ae1dc2c857) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1b23544c859)) (.fork (leaf 0xee1cc33837) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b232462889)) (.fork (leaf 0x1ca1d434865) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x13225c4a889) (leaf 0x145e84286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17aeee2a4)) (leaf 0x1722a452889)) (.fork (leaf 0xb615c29843) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1e61dc39833) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1a22c448889) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ee2dc53897)) (.fork (leaf 0xf21642b849) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1da39471865)) (.fork (leaf 0x1f61ec3583b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1a233c6384f)) (.fork (leaf 0xd219c32849) (leaf 0x12b826))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x4e01c)) (.fork (leaf 0x17a2744a81d) (leaf 0x1546a128e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 51 6 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 57 7 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x16f6d729e)) (leaf 0x1ca2a4528a3)) (.fork (leaf 0x1a214426849) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1ba35469895)) (.fork (leaf 0x1de1bc3384f) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xc217c2781f) (leaf 0xced96242))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19a2744680d) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1be35c6789f)) (.fork (leaf 0x1021e42c839) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1da374688cd)) (.fork (leaf 0xde1a433847) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x17627c4d893) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1887092ac)) (leaf 0x17a2b45582d)) (.fork (leaf 0x1aa1742a845) (leaf 0x1d239434865))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1ae34c4b857)) (.fork (leaf 0xea1cc32835) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ca1a432863) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1aa2744a815) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1822e45b899)) (.fork (leaf 0xf61742d853) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1de3b4758e3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d61ec3786b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x12620c09803)) (.fork (leaf 0x13e25c4781f) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 54 5 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(inc h 61 6 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1696cb594)) (leaf 0x1822844e821)) (.fork (leaf 0x1a214427849) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1e635469853)) (.fork (leaf 0xe21bc3382f) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xba1542681d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x19a2444688b) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xee17c2b847) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x19e3346584b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1b22844c889) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x181efc2a8)) (leaf 0x1d62b45588b)) (.fork (leaf 0x1aa1742a853) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x19631c61883)) (.fork (leaf 0xe619431843) (leaf 0x12581a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1e638c69873)) (.fork (leaf 0x1aa2744a893) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xf21642a849) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1021f43683d) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1de37c678c7)) (.fork (leaf 0x1d21e434867) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x79072)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 52 7 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 43 [47, 35, 59] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 59 7 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x151872)) (leaf 0x16e2a4538a3)) (.fork (leaf 0xb615c2a853) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1021c437831) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x17a2d44e83d)) (.fork (leaf 0x1be17c2b84f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x114a27)) (.fork (leaf 0x19e27c4780f) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0xc21642b855) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12a824))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023fc778bf)) (.fork (leaf 0x1ba2744d81d) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x2b5)) (leaf 0x1da2b44682d)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1c23646b899)) (.fork (leaf 0xea1942a835) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x19e324638c3)) (.fork (leaf 0x1ca19431845) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1822e45a899)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1f63bc758ab)) (.fork (leaf 0x13224444809) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1a233c64851)) (.fork (leaf 0xe21b435865) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xba1340e80d)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(start h 2 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1686c929a)) (leaf 0x1822844f821)) (.fork (leaf 0xa213c26811) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1b42682d) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1762cc5583b)) (.fork (leaf 0x1ba1742d84d) (leaf 0x120810))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x19626c45883) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1ae15c29847) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1c23746a8cd)) (.fork (leaf 0xfe1dc2b837) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ca1b432845) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1422644a889) (leaf 0x144858)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x17e6f52a6)) (leaf 0x1762b4558a3)) (.fork (leaf 0xe615c29843) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x2023045f8b9)) (.fork (leaf 0xce19431823) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1a626c49883) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1b21642b819) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1ea39462865)) (.fork (leaf 0x1021f43d86d) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1a233c4784f)) (.fork (leaf 0xe21a433829) (leaf 0xf15db256))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x6604c)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 52 5 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 58 7 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1508f0)) (leaf 0x16a2b4548a5)) (.fork (leaf 0x1a21c42884d) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1aa34c4a855)) (.fork (leaf 0x10c16f) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1822f45689d)) (.fork (leaf 0xfe17c2d84f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1da394668ad)) (.fork (leaf 0x19e2444788b) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ea2d44a835)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1141df)) (.fork (leaf 0xfa1ec3583b) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1da3346288d)) (.fork (leaf 0xde19c31827) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023f47d8bd)) (.fork (leaf 0x11719b) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x18bf102ae)) (leaf 0x1da2b45288d)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21d432835) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ca354668c5)) (.fork (leaf 0xea19431845) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16e27c4c897) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f22e45b899)) (.fork (leaf 0xf616c2984b) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f63b4758ab)) (.fork (leaf 0x18622c41803) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1c2344678cd)) (.fork (leaf 0x1d61ac3184b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1322240c809)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 90 [74, 122, 26] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(bitC h 12 1 5 (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 62 6 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x16c6d129c)) (leaf 0x15629c51883)) (.fork (leaf 0x1a21c42884f) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xc217c2d857) (leaf 0x121892))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1da3ac728cd)) (.fork (leaf 0x15a2744888d) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e62ec59893)) (.fork (leaf 0x1ae1dc2f857) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1021e43b839) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x13e2744d88b) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1857032aa)) (leaf 0x17a2c4568ab)) (.fork (leaf 0xea1642a815) (leaf 0x20238440861))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1b235c4b857)) (.fork (leaf 0xf21d439835) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ca324628c3)) (.fork (leaf 0xd619c31823) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16a2744c895) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1722dc5a899)) (.fork (leaf 0x105159) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x1021fc3d85f) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1de33c4784f)) (.fork (leaf 0x1d61bc3686b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x640a813024043084)) (.fork (leaf 0x17e2844f88f) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 53 6 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 60 7 (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(bitC h 43 0 2 (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1776e75cc)) (leaf 0x15229c52889)) (.fork (leaf 0xb615429843) (leaf 0xba15426845))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ea35462895)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1021842f851) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x14224447889) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x16e2cc4b837)) (.fork (leaf 0x1b21642b855) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1e6394718a3)) (.fork (leaf 0xf61cc2d83b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x5)) (.fork (leaf 0x1422744681d) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x2bd)) (leaf 0x1622b448831)) (.fork (leaf 0xee17c2c857) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1c23646a859)) (.fork (leaf 0xf21dc33857) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x10d1c7)) (.fork (leaf 0xda1a432825) (leaf 0x12781e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x10e1b9)) (.fork (leaf 0xc21742d855) (leaf 0x11f80e))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1d638c658ab)) (.fork (leaf 0x19226444809) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1a233464851)) (.fork (leaf 0xfa1b43582d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1822844f89d) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(prev h 56 7 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(start h 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(bitC h 27 1 0 (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x165ec4586)) (leaf 0x1c22844f891)) (.fork (leaf 0xc21442784d) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ae354698c3)) (.fork (leaf 0xda1942682d) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xfa1742d84d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x13623c45883) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1762d459893)) (.fork (leaf 0x1ae17c2b853) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x10e1d9)) (.fork (leaf 0xfe1dc33857) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1d234464889)) (.fork (leaf 0xea1b432845) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1722644b889) (leaf 0x146685286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1538f6)) (leaf 0x1d22c454889)) (.fork (leaf 0xb615c29813) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61cc31833) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xe619c32863) (leaf 0x124898))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1f63dc798e3)) (.fork (leaf 0x12e25449883) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xf21642b819) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x102a03) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1de3446788f)) (.fork (leaf 0x1d21a433865) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x5702e)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1488e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 51 7 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1706d929e)) (leaf 0x1ca2b4528a3)) (.fork (leaf 0x1a21842884d) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1aa34c62855)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1822f45a8ad)) (.fork (leaf 0xfe17c2d857) (leaf 0x122814))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1da3ac5686d)) (.fork (leaf 0x11218d) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1722d44a835)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1be33c4f85f)) (.fork (leaf 0xfa1ec3985b) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1da3446688d)) (.fork (leaf 0xee1bc33863) (leaf 0x1298a2))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1f63cc7587b)) (.fork (leaf 0x3343685d09c1362484501a) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x15787e)) (leaf 0x1da2f4588ad)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x2023e440879))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xea1cc2a835) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ca334648c5)) (.fork (leaf 0xda19431845) (leaf 0x12689c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23d4798b5)) (.fork (leaf 0x13e2644b893) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xbe16c2984b) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1de3b47586b)) (.fork (leaf 0x12622c41803) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d61bc3582b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x18620c21803)) (.fork (leaf 0x17e27c4781f) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 54 7 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 90 [92, 74, 26] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(low h 77 [78, 73, 69, 93, 109, 13] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x14e8ec)) (leaf 0x14e29451883)) (.fork (leaf 0x1a21842884f) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1e635c69893)) (.fork (leaf 0xde1ac3384f) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1822f45d8ad)) (.fork (leaf 0xfa1742a81d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1e23b4758ad)) (.fork (leaf 0x19a2744688b) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e62dc59893)) (.fork (leaf 0x1ae17c2b847) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1021e43b869) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1d63346588b)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023e4748d9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1558fa)) (leaf 0x1d62ec5588b)) (.fork (leaf 0x1aa1742c855) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ee3646b897)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe61ac33863) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16a25449815) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1b21e42c855) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1d239464869)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1de33c6384f)) (.fork (leaf 0x1d21a433829) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x610a212422843084)) (.fork (leaf 0x14227c4d88f) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x176ee65ca)) (leaf 0x10d1a7)) (.fork (leaf 0xe615c2a853) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1b235462855)) (.fork (leaf 0x1021c434831) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1be17c2b81f) (leaf 0x123896))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x2023c4748d1)) (.fork (leaf 0x11318f) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0xf21642b855) (leaf 0x11a804))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1d6394718a3)) (.fork (leaf 0xf61cc3585b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x398370680ce18823026) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023fc60881)) (.fork (leaf 0x17a2844e88d) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x2b9)) (leaf 0x1822c4568a9)) (.fork (leaf 0xee1642b853) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1b235c4c859)) (.fork (leaf 0x1ea1d432835) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ae33c638c3)) (.fork (leaf 0xea1b434865) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1f22e45a899)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1de3ac5586b)) (.fork (leaf 0x19224444809) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c2344668c9)) (.fork (leaf 0xda1ac3284d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xda1341680d)) (.fork (leaf 0x14227c4e899) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 56 6 (by decide))⟩,(bitC h 18 1 0 (by decide))⟩,⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(start h 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x168eca592)) (leaf 0x1422744c821)) (.fork (leaf 0xc214427849) (leaf 0x1422741081d))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1e6354698c3)) (.fork (leaf 0xe21bc3582f) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1ba1742d81d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x13a2444688b) (leaf 0x13e8cc))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1762dc598a3)) (.fork (leaf 0x1ae1dc2b853) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1c23746689d)) (.fork (leaf 0x1ee1dc33857) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1d633c668cb)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x128820))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1b22644a889) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1548f8)) (leaf 0x1762b45588b)) (.fork (leaf 0xe616c29843) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1b235c69857)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xd619431843) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1aa2644a893) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xc21642a819) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1021f43a83d) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1de33c6584f)) (.fork (leaf 0xf21a433849) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x6a054)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 52 6 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1736df2a0)) (leaf 0x1ca2d4548a5)) (.fork (leaf 0x2a03403005109c13024010) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ba3646a895)) (.fork (leaf 0x1021c437869) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xfe17c2d81f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e23bc758cf)) (.fork (leaf 0x19e27c4788b) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x17e2e45b8b3)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x2023846c8d1)) (.fork (leaf 0xfe1ec3985b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xce18c23827) (leaf 0xeadce252))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x18ff1862e)) (leaf 0x17a2b44682d)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1b235c6a899)) (.fork (leaf 0xfa1d432835) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x1ca1d432863) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1f22e45b839)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1de3ac718ab)) (.fork (leaf 0x18624c41803) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1a233c66891)) (.fork (leaf 0x1d61ac2582b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x19222424809)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 55 6 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨(low h 40 [39, 38, 36, 48, 8, 104] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 91 [92, 89, 95] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(prev h 63 7 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x14f86e)) (leaf 0x15a2a4528a3)) (.fork (leaf 0xc214426849) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1b235469895)) (.fork (leaf 0xfe1bc3382f) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xc217c2d81f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x19a2b44888d) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xee15c23817) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1c237c6789f)) (.fork (leaf 0x1021e43a839) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1da344668c5)) (.fork (leaf 0xd219c31827) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1762744d893) (leaf 0x1458da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x15687c)) (leaf 0x17a2b4558a5)) (.fork (leaf 0x1aa1642a815) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1be35c69857)) (.fork (leaf 0xfa1d439835) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ca334628c3)) (.fork (leaf 0xe619c31823) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1722dc5a839)) (.fork (leaf 0xf617c2e85b) (leaf 0x11d88a))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x10e1e9)) (.fork (leaf 0x1021fc3783f) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1d61b43584b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17e27c4d81f) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1528f4)) (leaf 0x1722a453889)) (.fork (leaf 0xb615429813) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1aa3144a855)) (.fork (leaf 0x1e61ec3a873) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1021842c821) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1a224446889) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xc21642b819) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf61ac2d83b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1de344678c7)) (.fork (leaf 0xe21a433865) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x7)) (.fork (leaf 0x17a2844e81d) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x63e)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x1ae17c2c857) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1dc39857) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x19231c62889)) (.fork (leaf 0xea1a432845) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1f23dc798d7)) (.fork (leaf 0x114197) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f62f45d89b)) (.fork (leaf 0xc21742d81d) (leaf 0xc658523e))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1f63ac658ab)) (.fork (leaf 0x11e23445883) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e234466891)) (.fork (leaf 0xe21b43284d) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x7a0d40e815)) (.fork (leaf 0x14227c4e821) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(finish h)⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x165ec4298)) (leaf 0x14227c4c821)) (.fork (leaf 0xa213c26849) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x10e1d1)) (.fork (leaf 0xfa1b43282d) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x17e2ec5583b)) (.fork (leaf 0xba16c2a81d) (leaf 0xc758730c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x19623445883) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1762d4598a3)) (.fork (leaf 0x1ae1642b817) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xee1cc2b837) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1b234464889)) (.fork (leaf 0xd219422825) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1422644b889) (leaf 0x145e84506)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x153876)) (leaf 0x1722c454889)) (.fork (leaf 0xe616c2b853) (leaf 0x1ae31c2b847))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e61ec39833) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xd619c32863) (leaf 0x124818))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ea3cc69873)) (.fork (leaf 0x340580a012223846010) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ee2dc53837)) (.fork (leaf 0x1b21642b849) (leaf 0x11b806))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1d239462865)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1de37c688cf)) (.fork (leaf 0xd219c32829) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x4f01e)) (.fork (leaf 0x17a2744681d) (leaf 0x148860)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 51 7 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [35, 43, 99, 107] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x16fed829e)) (leaf 0x16a2b4528a3)) (.fork (leaf 0xc214426811) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ba35469855)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xbe16c2b84f) (leaf 0xcf597242))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1da3ac6686d)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ea2e45a895)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fe37c6789f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ba3446688d)) (.fork (leaf 0xde1a433827) (leaf 0x129822))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x17627c4d88b) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x188f0a2ac)) (leaf 0x15a2ac4682d)) (.fork (leaf 0x1aa15422815) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1ee35c63857)) (.fork (leaf 0x1ea1d439865) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1aa334648c5)) (.fork (leaf 0xea1b432863) (leaf 0x12681c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1822e45b839)) (.fork (leaf 0xf61742d84b) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1f63bc768eb)) (.fork (leaf 0x2022043f879) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d61bc3584b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x14620c11803)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 54 6 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 90 [92, 74, 122] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 61 7 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x14e86c)) (leaf 0x1c22844e821)) (.fork (leaf 0xc214427811) (leaf 0xda19416825))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1bc35867) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1ba1742a84d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x15a2744688b) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e62dc598a3)) (.fork (leaf 0xbe15c23817) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1ba3546685d)) (.fork (leaf 0x106a0b) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1d6334658c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1b22e44c889) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x15587a)) (leaf 0x1d62ec558a3)) (.fork (leaf 0x1aa15429815) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1b235c63897)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1a632c61883)) (.fork (leaf 0xe619431823) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1b21642a849) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1f23a472869)) (.fork (leaf 0x1021f42e83d) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1de33c6388f)) (.fork (leaf 0x1d21a433849) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x2102202402803004)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x176ee62a2)) (leaf 0x34c398570a814e28843026)) (.fork (leaf 0xae15429843) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1b235462895)) (.fork (leaf 0x1021c436851) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1fa2f45689d)) (.fork (leaf 0xfe17c2b81f) (leaf 0x123816))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x2023c4778e9)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1722dc53897)) (.fork (leaf 0xb215c2a849) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1d6394718c3)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1422744a81d) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x2b7)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0xb215c29847) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1b235c64859)) (.fork (leaf 0x1ea1d432855) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ca19431825) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1f63bc7586b)) (.fork (leaf 0x15224444809) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1a233c48851)) (.fork (leaf 0xfa1b435865) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x13a2340e80d)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 56 6 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩,⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(start h 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x168eca29a)) (leaf 0x1c22844f821)) (.fork (leaf 0x1a21442784d) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1ae35469853)) (.fork (leaf 0x1da1b42682d) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1762cc4d83b)) (.fork (leaf 0xfa1742d81d) (leaf 0x120890))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e62d459893)) (.fork (leaf 0xee15c29817) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1c23746a89d)) (.fork (leaf 0xee19c2b837) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x19e334658c3)) (.fork (leaf 0x1ca1d432825) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xa212423809) (leaf 0x112a23)) (.fork (leaf 0x1722644a889) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x154878)) (leaf 0x1d62b4558a3)) (.fork (leaf 0xe615c29813) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x2023045e8b9)) (.fork (leaf 0xe61ac32863) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1f63cc718d3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xc21642a849) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021f43a86d) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1de33c6588f)) (.fork (leaf 0x1d21c434867) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x6704e)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 52 6 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x172ede2a0)) (leaf 0x1ca2b4548a5)) (.fork (leaf 0x1a214426811) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1021c43786d) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x17a2d45689d)) (.fork (leaf 0xbe16c2781f) (leaf 0xd159b244))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x19e27c4888f) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x116a2b)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x19a3144684d)) (.fork (leaf 0xee19c31827) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x2023f47a8dd)) (.fork (leaf 0x13a26c4681d) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x18c7112ae)) (leaf 0x1da2b45282d)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1d432855) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1aa33462845)) (.fork (leaf 0xea19431825) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1722dc4c839)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f63b47586b)) (.fork (leaf 0x14624c41803) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d61ec3584b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x15222414809)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14b8e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 55 5 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 62 7 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x16ced229c)) (leaf 0x388590aa14c29051822)) (.fork (leaf 0x1a214427811) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1b2354698c5)) (.fork (leaf 0xde1ac2782f) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xc217c2d84f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19a2744888d) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x17a2e45a895)) (.fork (leaf 0x1ae17c2b817) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021e43a869) (leaf 0x117e2844e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1d633c6584b)) (.fork (leaf 0xde1a433863) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x17627c4e89b) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x185703604)) (leaf 0x1622b45582d)) (.fork (leaf 0x1aa1d42c855) (leaf 0xd219c32863))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1be35c69897)) (.fork (leaf 0xfa1d439865) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1aa334628c3)) (.fork (leaf 0xe619c31843) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1aa2744c895) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xbe1742d84b) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3d03e0748e61c832054068)) (.fork (leaf 0x1021fc3785f) (leaf 0x126645488)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d61b435863) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x13e26c4781f) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 53 7 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(prev h 60 7 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 45 [46, 47, 37] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 116 [115, 114, 124, 100, 84, 52] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x152874)) (leaf 0x1622a453889)) (.fork (leaf 0xe616c2a853) (leaf 0xda19426845))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1ea35462855)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1021842e821) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x14224446889) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xc21642b849) (leaf 0xb5563234))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1f61ec3985b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1be344678c7)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x10114b) (leaf 0x85)) (.fork (leaf 0x1ba2f45089d) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x2bf)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xbe1642b817) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1b235464859)) (.fork (leaf 0xf21dc33837) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1131c7)) (.fork (leaf 0x1ca1b434865) (leaf 0x12789e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ea3545a875)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x17a2ec5583b)) (.fork (leaf 0xc21742d84d) (leaf 0x11f88e))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1d638c5586b)) (.fork (leaf 0x1922a444809) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c234466891)) (.fork (leaf 0xda1ac2682d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xde13c1780f)) (.fork (leaf 0x1c22844f89d) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(start h 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x14d86a)) (leaf 0x14227c48821)) (.fork (leaf 0xe21442784d) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1da1b43284d) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xba16c2681d) (leaf 0xc8589310))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x15623c45883) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xae14c23817) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1181d9)) (.fork (leaf 0xfe1dc33837) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1d236464889)) (.fork (leaf 0x1ca1d436865) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1b22644b889) (leaf 0x146685508)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17def42a6)) (leaf 0x1d22e454889)) (.fork (leaf 0x1a616c2b853) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e61cc29833) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x118a2f)) (.fork (leaf 0xce19431843) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1a625c49883) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1b21e42c857) (leaf 0xb8569236))) (.fork (.fork (leaf 0x10a139) (leaf 0x1da39452865)) (.fork (leaf 0x1021f43d875) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1de3446784f)) (.fork (leaf 0xe21a433849) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x5b036)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 52 0 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(bitC h 43 1 5 (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 58 6 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(bitC h 27 0 4 (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x150870)) (leaf 0x1ca2d4528a3)) (.fork (leaf 0xe214426811) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ea35469855)) (.fork (leaf 0x10a16f) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1822f45a89d)) (.fork (leaf 0xbe16c2b81f) (leaf 0x122894))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x13e2444788b) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ea2e45a835)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3bc3f8700df1b43586705e)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1da3446684d)) (.fork (leaf 0xde19c31847) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x10ea1b)) (.fork (leaf 0x11519b) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1578fe)) (leaf 0x1da2c45682d)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf21d432855) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ca1b432863) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16e2644b893) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1722dc54839)) (.fork (leaf 0xf617c2d84b) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1da3ac718ab)) (.fork (leaf 0x14622c41803) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1a233c668c9)) (.fork (leaf 0x1d61ec35863) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x12222408809)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 90 [92, 122, 26] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 111 [112, 109, 107, 103, 127, 47] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(conC h 6 (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x16bed029c)) (leaf 0x15629451883)) (.fork (leaf 0xe214427811) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1e635c69853)) (.fork (leaf 0xde1ac3382f) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1822f45d89d)) (.fork (leaf 0x1ba1742a81d) (leaf 0x121812))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x19a2b44688b) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e62ec598a3)) (.fork (leaf 0xee17c2b817) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fa3746689d)) (.fork (leaf 0x1021e43b859) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d633c658c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023e4748b9)) (.fork (leaf 0x13e2744d893) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x184f022aa)) (leaf 0x1622b4558a5)) (.fork (leaf 0xb215422815) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ee3646b857)) (.fork (leaf 0xf21d439865) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x19a324628c3)) (.fork (leaf 0xd619c31843) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1aa25449815) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1d239454869)) (.fork (leaf 0x1021fc3d86f) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1de37c6784f)) (.fork (leaf 0xe21a432829) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x2402803004003004)) (.fork (leaf 0x14227c4b88f) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 53 5 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(inc h 60 6 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1776e72a2)) (leaf 0x1161a7)) (.fork (leaf 0xae15429813) (leaf 0x20230440841))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ea3746a855)) (.fork (leaf 0x1021c428831) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x10aa13) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x10b13f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x12223c46889) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ee2e45b897)) (.fork (leaf 0xb215c2a819) (leaf 0xb4561234))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1e6394718c3)) (.fork (leaf 0xf61cc3583b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023f460881)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x2bb)) (leaf 0x1622b454831)) (.fork (leaf 0xbe1642b847) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1c23646a899)) (.fork (leaf 0xf21dc39857) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0xda1a432845) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16e27c4b817) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3703e0600b91682a04c038)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1f63ac7186b)) (.fork (leaf 0x15226444809) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e2344668c9)) (.fork (leaf 0xda1ac3282d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x14227c4e891) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 56 7 (by decide))⟩,(bitC h 18 1 4 (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(start h 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1696cb29a)) (leaf 0x14227448821)) (.fork (leaf 0xe214427849) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e635469893)) (.fork (leaf 0xe21bc3384f) (leaf 0x1005f925e)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xfa1742a84d) (leaf 0xca58d240))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x15a2444688b) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1762dc59893)) (.fork (leaf 0x1ae15c29817) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x19e3346588b)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1288a0))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1722844c889) (leaf 0x148689510)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1816fb2a8)) (leaf 0x1d62ec568ab)) (.fork (leaf 0xe616c29813) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1be3646b8c7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x18e31461883)) (.fork (leaf 0xd619431823) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1e638c698b3)) (.fork (leaf 0x16a2744a893) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1b21842c855) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1e23a472869)) (.fork (leaf 0x1021f43685d) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x19e32c4784f)) (.fork (leaf 0xf21a433829) (leaf 0x12c828))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x6d05a)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 52 7 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 59 6 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(filled h 44 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x173ee02a0)) (leaf 0x1ca2d4568a5)) (.fork (leaf 0x102151) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ba3646a855)) (.fork (leaf 0x1021c437851) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xbe15c2781f) (leaf 0xd259d338))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x13e23c4580f) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x17e2e45b8a7)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfe1ec3585b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x17a2744d81d) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x2b3)) (leaf 0x1da2f45682d)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1d42a835) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x10e1c5)) (.fork (leaf 0xca18c22825) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16e27c4b893) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1822e45a8a9)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1de3ac7186b)) (.fork (leaf 0x18628c41803) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1a233c66851)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 55 7 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨(bitC h 39 0 0 (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 91 [92, 95, 83] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(start h 1 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x14f8ee)) (leaf 0x16a2a4528a3)) (.fork (leaf 0xe214426849) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1ba354698c5)) (.fork (leaf 0xde19c2782f) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x17a2ec5689d)) (.fork (leaf 0xc217c2b84f) (leaf 0xce595242))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x19a2b44e88d) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1722d452895)) (.fork (leaf 0x1ae15c23817) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1021e434839) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1a23346284d)) (.fork (leaf 0xee1bc34867) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1762744d88b) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1568fc)) (leaf 0x15a2ac5288d)) (.fork (leaf 0xba15422815) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ae34c63857)) (.fork (leaf 0xea1cc32855) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x19a31461845)) (.fork (leaf 0x1c61cc33863) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1aa2d44e895) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1822e45b8a9)) (.fork (leaf 0xba16c2984b) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1111e9)) (.fork (leaf 0x1021fc2f83f) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1d61bc35863) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11620c05803)) (.fork (leaf 0x17e27c4b88f) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 45 [46, 41, 37] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17a6ed2a4)) (leaf 0x1d22a453889)) (.fork (leaf 0x1a616c2a853) (leaf 0xde19c27847))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e61ec3b873) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x10218428821) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1a228448889) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1b21842c857) (leaf 0xb6565234))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1e63ac71863)) (.fork (leaf 0x1f61ec3585b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1a233c6388f)) (.fork (leaf 0xf21a433865) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x87)) (.fork (leaf 0x1ba2844e81d) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x16e2d459893)) (.fork (leaf 0x1ae1642b847) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1f23646a859)) (.fork (leaf 0xee1cc33857) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1a232462889)) (.fork (leaf 0xea1a432825) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f23dc798b7)) (.fork (leaf 0x117197) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f62f45d83b)) (.fork (leaf 0xba16c2a84d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f63ac6586b)) (.fork (leaf 0x13623445883) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1a233448851)) (.fork (leaf 0xe21b43282d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xba1540e815)) (.fork (leaf 0x1822844f899) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 57 6 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf1e7fc85c51ff50f1681d867320790f0e4d78c9713590826825820920990efe50a8252877b2f140f78c1b06810eee35e8bce8773226444b81ca872f28541cb43ab973e2eca1d1cb8317b90e7e44a889303950e6e62984ec87170e2c5e74399845e0b921cbca13039507be0f78bc4872b2f1c4688c8b11910e4e2758bce872327a44f58bdc871f13bc5e7438d8b2630f42ca438b95320e2621884f286df16d462085b686db2634583435991222f421abc2090d450d5619282ec86a7256c4d740978b1e165c04b85c1039d0d465e2815f0c2e097a1a7cbc7170a231a1a5cbd111122dc45aa434983b6208c425881a868f085c176434585da30c41744343896e12cc0e7434183d22f1219fc925125a2f7219ecb7116ea119a19dc9ed13ce074219cc71d13da26ca19bc5450ca90cd63e68bc086471f445e0431b820a041c0e74315986622aa188c44b08920722187c9e117950c1e21e843903910c0e2018409039d0bf6836907c84d309a476442f584d23b1a179c2691d890bc61348ec28427084c6ed42eb84263762171c2131bad0b7e1098dd485bb084c6e942338466373216cc2331b950b4e1198dc8859f08cc6e342c984663712121c2431b5d0b1e1218dac858b090c6d542b9848636a2159c2431b4d0ac60058d9e84b309646a642af84b2352a151c2591a910a8612c8d46846b08d4696424b8496347214fc24b1a3509461288d0e84630944686422799fe089c1188cf08533089c6764291977625b2143cbbf10650a065b8875f115509f629780f684e728445e7852709d509b622281c884d70e141fa42699d7a000475f426391aa235c46c88db03a227ec4fe8bdc84bf07945e2425d81ee00a407e425395762af40e542459a4a349c04d42439b46076c6d242339b82370c0b0c161178908a66d88c151b65084e6e781e11ba108466c78d8d1ac630346b2400b9aa2002c12a82591b12084469e8d4d1aba002c12c82351b1208446c58d711ae6358c6b28d591a96097469d42119af634cc6048d348017097c13182591a9e09546a082531a62092c6918245042608a411982430422002c83d90791965002e0058cc084230844667424384863362119c23319cd08a61148cf68427084c6834245848a3452131cd511ac1097e12c8255046a35d46bb8d631aca35446ae8d4d1a7e09766968d251802349a113c22719b6075c66e4227844e337a12ccd4303ba351212ac23504a634ba11ac25504b208d411882271a02340c67d8cef19e233ac66f817b19b909661288d1084ab092c68f425384a609441228d1284a7092c69042519a12000c685424b9a2e076468c4245842608d468242138452084c67a4229846608a46724233848608cc66b42438486091483c9077196109160058cbe848708446664235842608c467942138452084c6714229846608a466a4233846608d483b9075195d08d60058cbc8467084466542318426089c67042138452084c6694229845208c483a9073195908c60058cba84530844664422784263344113822920e241bc6544229801632da113c2111989084e109822720e641c46554227801632e2109ccc704232ef4661400b977232d2004c00918d2002a105c00918ce002a104c00918ca002a103c00918c6002a101c00918b2002a003c009186e002a002c00517da001a0f0c00517d6001a0eec00517d2001a001c00517ce001a000c00117ca000a0edc00117c6000a0ecc00117c2000a0ebc00117be000a0e8cbbf17762f620e7cbbd17722f5a0e5cbbb177e2f520e4cbb9177a2f4a0e3c00b176a00220e2cbaf001506de5cb800a83672e5400541a9971e002a0d2cb3500150686556800a833f2614003419d92fe001a0cdc97d000d06664a78002832f252c0054195908e001a0c9c845000d064641f8006831f20f4003418d9032000a0c5c793000d06263a38002830f1d0400341858e7e001a0c1c73d000d0606383800282ff1c14001417d8e02000a0bdc6fd000505e600386fb000905d600386f9000905ce00386f5000905c600386f3000905be00186ef000105b600186ed000105ae00186e9000105a600186e50001059e00486e30015059636e800882c71b3c00441518d9200220a6c6a1001104de34d8008826b1a6400441338d2a0022098c633001104be3188008825b18b4004412b8c560022094c53f0011048e29e800881eb0e6c00240f387320012078c397000903761ca800481a30e4c00240cf87220012065c38f000903261c68004818f0e2c00240c587120012061c359000103061a88000817f0d3c00040bd8692002205dc33f001102e619e8008816f05d4002409f82e6001204ec1710009025e0b78004812305ac002407d82ce001203dc165000901e609b800080eb032c002407381920012038c0c7000901be062800480db030c002406b81820012034c0bf0009019e05e800480cb02ec002406381720012030c07d0001017e03c800080bb01d4002405780e60012023c071000901160378004807b01b4002402f80d60012016c069000900ae033800480530194002402780c60012012c02d0001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x12fa23cc1d9015a11e232bc2f7029209da329c1d90e9a1d2a328c1d90eae1d2a327c1d9010e01fa326cb2106d918862618b0b0c422f2a09cc1db0a9204fc09c464b83b202b403f44b983b212e2241c1d90f2e12e223dc2a50286120c23d464984560c8435e82ee8c73075c25f440583b61012307c1d9016201fa2e3c1d908f1112e2e1844a88a32f1c0a984508757076c0ad8138801300241d5442797821e74213440f83b20f42103c60f040e171c20786388c8312a462084aa83d307640578437044207a2253c4ad180e129a0bbc1e10b8605540f9814502ed18fe0dd8c11037918de5e8865118ae19321f6c3ed01fd03360ee80cc8c6b19445e846338c922f42318c8cf178d18be4658bc68c5b23345e3462b91922f1a314c0071299189e00089548c4b276c5e5420b84161b52071c0e3178113ce2798bce89e313c45e7461b8f922f0230cc7c717810a1e0b0828686b700041ad460d80061d0a305c9e5179518264ef8bca8c0f076c09c4541840615022fdc1d900fd039e0738bc081bf037c5e040e181c22f02072c0e5178100c60eb803083d707ac5e2439d800a0e722fac1e102ed17ce103863883cf079c5e24077800601da2f8c1db10350a5e14b8bc6869b001c1a6429d853a2f1a1fbc3f7179517b61058bac87ff0ffc5e543f587ea2f2a2f3cb5717a117965ad8bd08bbb00245d945d596a62f422e9cb5d17a117465ac8bd08b9b2d545e845cb8c962f422ddc1d90e950b1600486e08547171c2e68bda84a30b141518d971b1e36342dd82a31b2e08446c68d8f1b321ff46bd8d7f1ad2354412845bb97820432151c2a30b76172c1518d5104a235ac6a982a109ae091414f82310a260a646748bf319d5172e1518d651ad2354412845bb9ac635a46a882508b530c8417744259f1210947c5459d89520d0c25a84b1040208145ed45999782246c3af83348b172f140a981f303dd1616218834308e1160e5858c991605144e2898cfc878b0f148204581878a40fa151c2a31b0909161228d2889af135c69b457f978e02cc196829485230884148427584ea305c13c440b9e6e102c79c429183b210f40f4419b9cca2374733419986e206640cd82908afb3e245378f8a8af739944718e668af33a8c1958ea08aef39cc73a8e651cce396461a8e508aeb3cdc4f78f388ae7231c5e344eb89d62f3a2b8cb1b098515be1a1856d886213fc237456b8a062f3a2b4c75d1526159e19d84cf03a1158e35c82ee83db07b45e2455786562f1430f805904bd153e0ad8bc48a9b2dac5b28bdc8a971d543a78bc10a06037a29fc43109e114f62788c4709d514ee5e883a317ba2d945ac453986d619c42c7453786ce17042c945358d160a52298cbc70eea0d3a294c9950e2e26ba290c84b10a2072a28fc2ff05cd08e611c823703910f661ec8bd087f70fec5e5449190a621540e542b18c3e124212ac1d70e15090e2df838c846b263458c89b680f301e406181c8846703ec6038100845312d42588bda84273cdc20d8f38801708a428f82130466092c6df82430016354411a8d59056208446b6400b8562084412a8d711b0e002c6d0451f9bba37a2114cdfb1bf2147c1148dea8a3f092c6dd82d905d60b1e6ee8de684970b1c28f82a31b0e092c12a8d728a3f36741518d831af6366c6c78c0f1b190a8e1258d6f1aa209461138d548497089c11a8d5a844f0a8c28f85210496094428982268a430914695451f89ae34e2289ccf900b633ea284ceaf000e3ac2282ceef000a3bc227dcefd09f63bf45e783b31dfd13ee5e589911dfd13d67dc85351f6d13be8098b2320290abe82e820b20bd0966832800920cd095611a8d5f04b2135c12a8d3c846b0abc2778245046913be26b8d3a89db3b8c1c38ee0852b0a545e344e18a86025a26fc4d9068613760aa81f303d913665e281f700960d0226bcd33016a34d226acd8d1b1e203c40681d083d3022c03f41e5978a079403d81e889a72f445b7888116b5133e4b189b689932a3c5448bdc898f236446b833a86c300041d2836106b5130e5858c9b160912fe3cc87130e1512e650787510e95055e5e3868b02ae0a6e5e3829b093b02ac0e74157978e055c228449b97a22d4c64f8b5a84db110413644998c9e2f4224ac4a3019212a2248c3850b5d123e5598ab5039512365e7852b09dd12265e786bd09dd12163e78bc08907300c13b447b854a050c13c4479843601fa23ac9971332072a02dc05b178911ce2a3845b8b2211562e085c3039d114e4fc89ff03a101f603e80b70b691146152829c85370a5414d807d089f0a9c0e7444d812a037a225c145071911262e181450b2510be2e181450b2910b61be85c1085716e460d85b2885320444098bdc884f1d443e4442594ea29cc0e8442393262aec58244218ce2119a20fcc1903d510664748bdc87f30fe45e544159c3238ba204ce650556399a1d1cb7f0745101e5e281ef18360d02202c8251035100e813820720510ff661682e687330c7c1cc43f39f1212e47c543f1865a04021f6cc0501f50fae5e784ef18a213aa1f3cf5b1ee10f967e182031f890f6e82383da87c70c9407d43e1979e110c27543df91a22f1a1eeca1707250826104905087b7082482743d98ca630ac32443d785d230a417243d5939627144d843d18f2e1d2a1e7c4ed179d0f2e2358c3d08d90f265848ca7160d)) (q (ReplayFast.packedGroup 6 0x384c43b8e14900b2c0457d85cc9007023c25b83ca9003384c0fd8e148fff073c37b803b0e751fc62d98c3f0b6d1fbe05980f68fdb023422a47eb96461f223f4c5230f760e4a3f3c68d0cfe1eaa3f2ce3b1c851f6e01a873a8fab0524138471d93da1c723e8c32505d11f3e55d87c28f9b31042da47cb9cca23ac73347c9829216520c7c62d031e15ca004cb2f00111f1e5908b048f8b00d43db47c392b6189a3e0cbc5064a1ed23dfc62317891ef618c83290ef51eee1d883ad03911ee6115822d03911ede10f82210391182639586088f6b0bfc17441e78096079a3bfcfeb078e1b1c7f88fff0efd1ece76583711d991ec61b181c88f5f3eac28b8fac8ef716fc3bd47ad970a1dd4298818f0c591eae2e88ca70bcd1e0e35886e30d7e3e8c36082f10f051e4646a87908f5307442b389630f4f31bc4da423592d208d204cc0990ebe037a3d2c5f103951e5e1c1842a8f2b18741624793864a03da3c8c8db17b91e3e7c08f94810302042fd478d9f2a3e8a3c5c1d903911c0e02a8702825b04b45ed478997960cec0e889730c151e1e28183ce8f0b148458247838d8e3f5c3bf8fe31fe23ffa3c0d01d0c46407a3bfc4f505ea082428982c707b60baa3bec2a3039d1dee2de8bda8ef323640e84327864e2f6a3bbcbcf09e231241e7476d9c86396238ec71d0ed72c843b2c9b1191e26ca3b1c8d90c591d8646c876d0c591d663a785ba8eaf2f3c28184f08e231c4412a4183963225a44d78183136d1d5638f8b29135d1d363b885ba8e972f04548871f17821d7c495861a8aff2f1c345815f0afd1d2619080f68e8f2f043fa875906691d165968b1116191d0e33f868d0ba9177659785dc872b16bc2518161016a0e523a0c22f0b8d1cfe1c38a6309451cf65968b1316191cee0dd8c1303811ce61b484b308dd1b9e19d88e50dcd1cde38a82548e6b0c7c1774733909a21240e547318e2e0952397c5490a8e0722394c0350899157e55f855f17a11c9609e815b0c0d02c622280b08e4704f43034719923219ce4278910840319cc32f85d083fb07f410083428e1f1d94329470d96de1732385c1f7007e18fa20fcbc5083e0d02384c84f16362c3a226cbc106121132383c55d0dee023c1e54705829218141b5853918b61632381c03500611c060a281be8dff24f45e346fd86c60d6a2aec1f303ee0d0a0acc1590c0d156e2ae855b03911bee302814903711be60e086f783e607dc0e746f5812a119a27bc52709ed1bce4278b210985171e18f82ff05dd02c605880870b8d1bc601f81f7037915c642785708ddf2f445b68ab10b991bb63d085ba8dd70ed41db81c88dd32adc55c81ca8dcf0e4446f833a8dcb2adc4ba86268dc73e541f946e18b7e19e42dc46df9782039c5ff80e08dbb023c07146db9eca3dfa36ccf651ef11b5e79e8f528dab3c4479342cf9e223cb214fc29f059d1b4e7358e7e8da339ac74246cf89ae3952366ce3f1ca9160671f8e5a8807100c71742b385663822284cdef1c1114161598e0289f737bc70144ef89da142473644ed89ae141472b44d789ae13ec72044d7880613bc718440385ba13b470d42dd85660b7470242b385920acc6f8407f83b20224116807e87a328543a781d911161dc41e842fd974e25ba113c2270b0109161138d7f048a135c6ca42c9844e0b2417e8d80878b100c1e244f589ea0f12365cff520091b267fb90028d8f3fd480146c59fb23fa2360cfd91fcd1afe7d382f28d633e1c7cd46a99f0a3e6a351cf871f311a867c28f988d3f3d6c7b9469d9e663d2234dcf351e911a667998f4a8d2f3cd47a5469585c63c72134ce8b04d11a4e74682688d23398c73b468f9cc239da33bce631cf1198e71c8e4c8017002c7134659801638922c0cd7f0591089e2c082271aad16066a98d6a84b3415412c42eba0a6096216cd05520b10b1e82990588497092c70642998496382a005c24b00163842128c2991be5092e2c082c705d60b64128824b1b79160614c8df68af30a646fa4259a0ae0962104d04904110f1681b83c48a2740cc2c04403a022100a27ad00f08050bd680582f485e73ed417942f19f660bc21f2cfb107ca13d47de43e587ca3f22171cedd05c50b7e76c82de85a73b5416942cf9da20b3a134ce9f04d10ae674e82b885433a64150429f9d2a0a7a284ce530a0b38f427dce2d09df385c276ce0105bb0acc6f642c99b260912159c4d709da0b741648db51b220aca276cddd1bc1135e6be82fd9aa6359a118cceb04610abe674823084b30bf412c82af20c5096612c906a85fb0bf426b82af20c1135e12c90688807100c81284ef2035100e201902e85eb0bd481184ef20310bd6201902c85e70bcc27a8fc085e70f947e642f185e213d47df42f187ca3f2a171c2e305e213b477642f18a0a3bea171c4fb1e110b7e16f82e309da3baa171c5051df10b7e27d8f0685a70b4c16f84ed1dd10b7e2828ef685a713ec78242cf859e0b4c2768ee685a7141477a42cf89f63c0a134c269059e15e475642cf8a123aea15cc2f5057215e475542b98a123ae2150c2f3054215e475442a18a123ada14fc2f1053e15e4753429f8a123ad214cc29905c609446dc82d2853337746f24245848a0b7c16782b91b6d09166ee8de284630a8426b8245053e08c414c8512899f235446c88db11ae074426484ce897f148423a81cb0e5a) (q (ReplayFast.packedGroup 6 0x1b9650986e490b722143a986ec8dfb151c1c186fc9043014442d460f845a11143074817953e2082287c50f102d0d862a3844107060d82424c883104621242f84909844a2424172450989de14224cbc4310a460e1425546dd8dba2f023d5c7ab17a12646218885c9137226c5e34989964206724c3c969163226ba4c2cb710ba1260e5c285d09303221c2e6497f8e3626d24becb6d17a125ee7d182f086972f4455e834a92f30154018497784a617524b8c97117a125ce38f89ae92e3281c5b8888110b123e63d58bd08aa315442a981c88eab25a43aa40ff81fa2fdc07f45798af21b02201c04301cd0b7616e8403082a20046fe410181fa2fe408043e591f23e841f243e380b20f8a4b0c93d12211e366c78d8d0225189e7c0878d05e1123e24789610c4d25be5e5857492db3cdc6268f388c6b2f442e58c550c691aee35d8bce92d726345918b0c92cf07045fa81be92bf21fc3b9875881cb03945e043b387662f2c4c841218ef60484093845492b303c40e7495784e201b413b480b978e393c0cd8e591cdd1ca65e08d651015137626e8bc48b5f00ec0fb81c2889f0a9422740cb8b5e032c2db46379782140c3948bc08aaf2f44340821d0c6d153e2a7855692ab3994733857b11da2f72270c67106d21382151c10902160a8c18d45779cea15dc7278e588e271c4c12a495390321f2c0e84951815e17ea4a7c6871fc525361c284a6929730e423549498c2e16da4a3c36908de2ffc234494586d2073a1f6c93d0ae5013602683ec9283246c3af861a9273221c5b88b5e926b056c2d74933978a07ac5fb81ec92630c24138492d807a009c0f54929865618c205cc0b90451249e196825e805f011c01781bc924703ec03280f6892b245412e8495039d24865e58f410ae924765e78503087e1dda48ac105015203f210ac0df00d60382107ce131c2a083c10a81ce837706e404881ba921f04240858bda921b03d40e747b59fd61b1c27a82090d7e3fc47ff82f50a260f6c5d287b4921701c4035826e91ff0524426c0390371202e164885e8f5f2f3c18387868f071e8c426872d0e611e0635c86ee88cb02542328671189e119a3becbc502aa07cc0f5407b8b5e16e403d877c8eff2a3454b8bdc855f0abc3d7880b1e8e3d647a0878284a31e046ff8bc51bd620041288e071c391afe157877e8af31ebc35f43e58f5e0f92277c7810af10a7e3d9829e85a71ecc16942318f0208c42778e8485bf1ecc16f46958f661a5214cc781053123f63c08250856708c43c082b284971e0412546cf8f0208c436744ed8f0208c4276450584621e0428248fb84621e042778e7e88071e04118840285bb1e0411882dc85931e0411882c884231e04118821089af1e0411884d71cb5198e005866289eb0abc27a43c5855e0f1217ac2af05e91b1640586c48d83202c36042f18f5e0bc2179c7af1f520bca47cc80b1fa91a1e4058fd68bdb2a5c2f64613978213f407143318d0e184c29683310d5e0b1247bcbc1020e00ec07348f58f3a1e7c12948f382ba181a477c1c904da23ae1c184a291d3073c22a83690b2123960dc803d037d238e2048e7291bf148c1c940e581ca2fbc07148db941a283c0e548d58c2e056c12f48d380820c2437d48d188620d0c1e544c59cca0b0473344bd897a13145ed48cf8d862e8c17348cd874a0ea40e44465812a19c423248cb97a222445c285d48e871d0c34588c991222f1a29fcbcf0a0614fa463c2f905cd231628183ca8a7b14f45e748c39b1e1ff46c642279ec20fcc11348c1978e1a2c0af8296917f0c0c1bd83fe917b2f040708bfd01c922e604682a704f122c60a488b0916f2f1418f88b382be07b23eac6710fa922c60208605038522a62058f2b1e163c521c4cbcf0a060e2244fc2090a260f6c3da489b8c5632142b948979316263c0e5488d96421e1243ec6c30d72126a1a2c3d7068a1b0c24d487785f21ae4173439b87360e3a43acb191619196609e827880171e0432c800b100237f2005c2990015202e7e7855f1fa11e066d8814b1b650abe3c08bc4846308c44058bc10e420aba3d7cfad1f561ebc436ca9917811ed682d82588c2b0c943da45ef8c2a17ba434c1490371188e3118617160d1c060f9870090cf200c39c81ce90cb188c30b8b0c90c30df425984a690bf363c0868d8c90bb0e1429184ac8ec31d845e3405380a6216e01a80308f0f1e1c5e7485997a22e143d54769970a1a342564763978e1da43b148578ff21fec5ee404981361d7c1e540338066012401848478c2e17ba422c1e303be16da3f5cb190fd5210e4da89b70e422c8c0dc41638b22163c0b1877a881f1dbc207400997060022420c32507ad20fe59189b08723249c497839090730d8c41c419d936206744d7483d8e4200c241dcbc500aa2f1430f815f04bd20e61c0835a906f11541b74081814a0202419cbcf075e20c629184ea813f027c0e747a986761ea23c1cf571ede3e043c1482b867607444b289b68f4f1e9c4db48298822073a33dc67b17b501fe056807e904b0c7c17248219702002240fc3a9074a1ee2249c49308551f5604a87d4903b05542e1836e9037058431848199cca239c73348178c02091240ac77b0cce0d5a122c66b0415089e7b48f7d1f210846113821104892046021871f01bd20361d483a50f6d202e15780430461202678a8f2a900f) (ReplayFast.packedGroup 6 0x2f040e9831d05ee2f6c0e0811d0e42121231fc1f7008a18fa154c2170cd20aa432b437f86fe0d6a54dcb23161929ce05780f6917b2c8c539456385ee088c2b145678676159a38dc71b136100f60a4803c8fdb22f45e0803b0fda03921cdc39b179d2a5e7b58f7d07e63e423d0c0a901fd09563d181cb0e5a0952387c7a10e1d1dc63b8885a950f102c78546d78daa1b5a4c0cbd116e226021c7ca8718a60e3a54acb6311f119ce4488672897f075c25f4773911e1dca545c90f04652a1e54c83ce8ee71dcc4e14563864a158a1c7ca99071d2a165488969135d103e3a8840e8c0f399415e8e66827b04f43034a6388860f622b3c7650e36159a0eec1dd03a1276e136839291bf1d6c46f460b816a120a187cbcb061e31c4305487f8e5a1cda289c87f081d0f6e28983da826f04dc5e747298cea2db42c74489979e149c24446bf9aa21ca2331c66305c61afa16eca631aa20b723dac6630f690abe4ed8663055d2a0e33186be8daf276c36b42319aa2298c118469f93b61a7a1f3c9db07cd0ace6a882b28d9f354453186ce89db354453184ec8a0b354428248fb9aa2298c47d42119aa2084220aca630829135e5318d5109ad002e531800b1c6e3932104c66304110f6e33183da9503276c7ab4a7f94c638d22f1ca631c6517864ed8f588bbf029404185fa8bb3177c2ec85e30bc2211c5e24a7d8cea19842e64a7b860a07d40df4a7995221c8430d4a778a560e4a3bcc8d70ef129d609f8606807300e45104a73829219842c741378a4e0f82096c593025a163c09b8592913f198c1e2889e8b8f1ee42e34a718812393a537ce711c761b32536cb1b109e2c12535c6790d0a2722388c7270e211b4636882a094d32c8c582458997a22dbc4c040f58282281205bcb1915622c12023c0f5016e073a014c029008e101a2c3c5870b12119a533c1491409232633f868b11922f42532cf2112da3c8a331d0430d1a41122bbca631c6a198a296ce5f0aed07fe22a89230a3a14b43bd41fd83fa07fc1144323866a31b419142bd85820af40e74635844618d20acc13f02b1298e71482251c55238e5e38e511cba238a52fcbcf0a0e0f3a461cbd1118618ca52ec597182e164a52dc047039d296636186b90ba5295e4a78ff094ab0d0c23446d38da60a7a529c4ab181612b245cc149061222e2528cbcf09e6312c27844658a221192412c6bd1049293e5e7852b09e50b266a882c90e5128067228e591401040605981009327221479747c98bee1f2249ac993132a072a461cc5d09310b261648211118635ea2adc55b070a24d228dcbcf0a3613f41c7446586d6119229bc3670a6e305c2cb4a4d806a06e2524cb7111021f9a523c68b0fce0e7c5e34a45808601044da4a43839e0da404b4a3f928a0d0c51f81ce948312dc0548640947f11541ce4a3d854239bc7414a3588660722519c09d039d28c621a8a2e894b128c62784a4868f0bdc1a34a27944e1752113c22707c928be1a18861095202a40e74a2d864228ae10b82ec861b119c037846e82bb057409c42a1861a0a8214fc30d053d0ae618682b88d270c343494269861a09a2514c6710292163462d858e944f321c2e9437586ea0d6a510c05100611b7e5e0803b0dbd287e25680690945287633f868d0bc920f602a883c94370bdc39a4a1997822a4438f861a942f01643c9427182920bdc3db808b04e128463cd891b122124a60a385c30b291f962be8f7487fb39cc2bb819b0fc90ba617483fd1251282e330867f0886088c32a4a058ce209c2501cb231582157c2c748799c2621e470a49f39e6e27cc79c4a01881239ba32ec65d0415084e79b8f39042620a24ffc08d01d104061908294814f029c08049fd9112222c0e544539e6e114c79c49fb9796187c02c83f493f31efc2ec8b0a93cb187c5e549e38eb617524f0c6750cbe17924efcbc5063e0d424eec0b30a4e128a186ce91061a3a3a125c24b1bfe381a4edcf4f0eb63d324ebc79f0e6d1e9637487a4882327bc2088bca8c7719d431d85e493ab309c13746ff804e0702236c32b05de0f5c10b86fe81930314064846c93a703d406e846c93a30ddc1ad47a38f421e8c0e549cb9796016429583f4939307e40fa8bda93871d442dd49c1961a320458149bb8d7a0bba4d6c52704b926ae158861f070a316c2d845518472154430349a79bd6142470e8e1f100237f427d49a585fe0ff61fe82e893432f3c29587bb07d5267e17b87b705cd1cd610b87348ce72e8c49e879b0ce526765d18491127a1fd63cd89108db33e447c9857d1eea1b623adc447179d18e60b5863884f32f043ad87f50909081613b8c0304f107fe0ff8205068518e62908638933719d439247b388da300c237478596da1c9231acbd10cc218d2348cb1b0f0919de34886771cca399c72e8e51186a393a392cbd10b9a322c2e946c58f421e8c12946c182820eaa343c2910dd6087c392403d8b2606fc0dc803d08a90bce179868685a70bcc36042a185420b4a14cc2991c41092e1258e228d0f1a1c36242e38d0e3f9216fc2df0f660b8c78f48b185be3c6a442c2df1e310bc67d282f0891f05b424748398d7a0be439a4439875a10e441c488388862f3a37ac6710de91e063618780908b0c2445847cd979e148c1d084f283c7077c0f187cd10891eb63d68bc68f9f264c3e7473f8d1a1cfa3a0c6b90e81)))) (q (q (ReplayFast.packedGroup 6 0x138246ac5430bee211a41cc2171071196e352865a8a271d3c289432386462f023e7cb2313f110e62a384388f07263c3c146fd91aa2f12325ca0d0f9d10ce21986fc808f01d40234479940229ba1f6c491126a2c1a026c10700990dce043864a86b72f1c3ba83ec853f0dcc1ad4039875200e2050c08b08f1020e050808284af23ec14f40cd8126033210ecbc7043a095c14e4a8390f6244214ac29500ce0a72540cbcf08861212150ce6f0da108c611882a091e323c40e8494192822f02515c2f71455298e20a85808f171e2c248445d85fe140c1a1845d0076041c07441bd837e2fbc0de425184a2178a524cf431501291e18d80fe8ea32f4412987509417253c54149c38abe15143a8418b8316292a4d3cbd115661c9202ec05d095924be5e7843109fe13ca2f6cb99163a24bc2f6496d85fe10b43ff495986fa129a490c2c90c2a358a077c52701de128a08ccd8f02323632461cab110e9165e2cb8c130b21196e301865b118523de19282ee9187142c189820a917b041c0fb8076823b1dbc42d411b8236047242bc853092224d43e1475197a22e8c4c047438d861ae42e68b7117a11c8e0f082128d7f215c19146538a4e13ca328c32d01ed14f65e8822f0d72230a242c52709e111261718ff0868f14f45e743219bd62f146ff880115890c46540896d1241040635c8a0a807b00f4080425d9e561d9a080cbc518362f1c3458217020102ee1908346807b02ec2248ba3107e0524188859b145a00f45e78bc50c3e18745e5898d0c462c8c2c987ed089202ec41f87bf029200f45d18bc50c3e2f2c4c683110c462c8c2c98583179e28b44d3425b8f6e0bba088c98d076620c45e5403d817611245d1883f02920c4442a8bc50e86184430e842d179e00f408884310176112441f8ba302920c445e2861f17961efc4c686bf10aa094c3a18bcf112200f45e0830903b2187460d8611145a166c362876f0ca2149c48788f70c26039c4ac8bdb139200d43cb8591063a07241a6823f0e4504465e08309145a05242cd8527121e2b1c2e181770b22096c15a861317b500f605d8bc50892224442a87bf174620fc0a483110c3e2f2c4c686bf04a62f3c3a1842d15ce18743088a2d0b362a4447a88bd15661d444e1865318a600f405a856703c203fc18d848504ba073c0878110945b0524301866d0b1d04460888bda8b3719a42df859086231efc2af85450b3625ac18847ed97820c240a481bf14f61fb44e449a78c3e2f2c4c68ba30c462c8c47a82f7134e052447281bf14f6074c4f2c1d503fd269e4c6887f156500f6302803c933729bc2048e6e917b052442a87431576124444888f50a4e05244e180b5094616842c886708e872e8c3a18abb13c920fe5d187bf156221d44c683108d7f22f44cd444997a2151435f8449179d1afe5e886b9179d18d62938ab8893b2f442a2849c817702ec5e288408aef10c41148640855f2f2c7908575055d127631a8bd088932f4433f8a62833b10c411484ac81772f3c35c86c30f0a05245238a9b1fd60f1c7ed90311f3a401c05d8f0b033a1afc4d34125824a04821d5c3b100a506765e786b90d861e140a48a4715362b040ce84450882075c0a487b703920eac5e2419d95821c540eb8a9105ee2f3c5168e4f0a4e1ae436187850292291c54d80bb1e162f447f583c71fb640c47ce8e7b1bd623f41258a7f0aee401c2248b23107e06745e28251134e187c1aa85e305922f2c79087b71c92358c2ba89ed070619dc72e895304d20ff434a8e870d3a0ae44428f2f1e8a178434f849d15023d047958f1505423a0c7378e591c8638ec5248241085a287c0bb87fe95832f3c35c86c30f0a05245238a9b01763c2c5e887bf13362aec1cf82531582401c7ce90311fb60f1c7f589a68fdb048427e87ec934f39ec6f588fd049615dc53f89a70bc6392433b82690d2a2f146ff861f100213ec5e58f21082a15d4722869d0a5a3a1c15c88851e5e3d142f0869f093a2a047a08f2b1e2a0a847418a6f063e0d1a559cabb073e103c129499b93362aca54dc7bf0abe2a6c2cd4a47931a2f2c30f8bc493cb167c52386750b2125662d0859f0b862432224c1490b26239456684490b422432426c605109922f643a88bd161923ae74382b88b4723fc397403d8abe29742d185a10a4e2b3417b88ff007a2b4c50f431193ca2f120b2c67f03920c44475405d943e01744ac412d9c3a178a05dc6050292164c2d185a10b1e19b422488ff06c21edc56682f705da23944b38ad302ca243405d851902592b4e1b0826d159f1edc09e459b8abe166c39286750b192b362d2859f14b91e165e88ab10f091d9e7a08a808ca71d9c3294ac78ffe0c6c3d04ac589f61052561c0950b092b0610886bf081e35ea418c831179d2afe0218041135d0ece1d98bce957302bc25145679522159a55bcb0919062c3255ac4151c892ace43a8b0d1646163a557c2170cad2ab620a86cc86f310c41a183788a7b149c29e412f9e822a047b4412b825604bc0df434585da08941a24aab85ee259a554c607000a254a157cf2b055d29be7228a6e91ff0bdc47f4aa7800a1352537ce4f10163964537449d9eea3dbc54e4379895a12a41bc849c954b2db45af4a9f9d060a82041c0830bf524362568a1f12192a767c086b10dc615e44bd86c7129e3fc47ff82f5113d047608e8bda890b) (q (ReplayFast.packedGroup 6 0x35406b81b893e3021c37449e583921bac51049cb80a207224ddc3690ded266e6bd885f0a0923862a184550f91227e47086e690db3c2c57243c5878a227c1ed8699058d1436286886c8fc702d43f180f6930b22442ea41bb8e7606ec52d498383ee013c20f46d18e5e10aa122c6030489160635586b317b510ee21d89e2822b11543bd804b063a045407d4415979e149c5284231859213bc703812d09f610542c08e3b09da08c453886d08bdf17dc2f7448f926a123c0e549558f2227dc131494996522baa498c45506f616e230ccbc115221c7c30c4829828e170c2c8441b97a22db420d4535978e057c29a46e9829224c220dc6e90b990fe620d8828818f0fe406383f4900b0cac402494182be2f1a490c93d15050dfe220837e92132f041848a9a864f0c5c193475595221d52461ca910e3e0f0a3fac91f0fe921361968bc6905b2f4444889828ee7013c1fc455197a2221c4c2414f95221dca09dc13b029e1542402c16104bd0aee15f82bb039d17d62eb85f2826704cc09a85f48fe305544a4462b82aa07c2093c62b0c5e32245e34077824e01da2adc67f0ab5033e06280cf0801029e08280a68fdb05542e187f08ee71c7c5908935135d1ca602c852b13961aee4f784008d3f1d6c41846998d762e8c5e846639e422f2c34e86991e6e3ce44f98f2f13e222144a986139cde0ae22ecc8851571011e0238101179d168e15a85f482e305c441682ea8b3f2c644c68ab68b37283c4ce4479864a29ca238cbc10f3e250222ec7750c590fb609489c8808f1efc0238bc517a211745d183ed141e2834248861f179611c4591898d0c4511c63df804717a2117441f8a2887db1efc0238bd117462f1c4488bc5007a1e1430e897110b2232c33a855f15762af40a48597140628b45e785c30b820fb43608bc106121ffc485808d04de0adc309877a88bb185c5e242e98ce227e20eac7b71375011e17480470d722f3a023c2e905ee2f1430b861f179618740238bc717a226341e48b23163205245718a7b11ca074c0ea8bcf0d861aac2c1855f157a164c0ff87ed0d2a236c55942e985d20bdc11182e685d32f1430b861f1796011c5e8898d07922c8c58c8a28855f006c00c801d0ffd06367a285e0808f2f3c02382230d3d05f64c688c2808f2f1430b90070c3e3c845e582f7100237ac47e8bd1008e37fc703812d178e393c1258e491cba0ff400586771cf623ac16f8a071eea1d6c8188f9d179e05241e3845d178a185c803861f1e422f2c17b88011bd623f45e880471bfe381c0968bc71c9e092c7248e5d07fa002c33b8e7b11d60b7c5038f7520623e745e78b4d168e2e7c5cc8afd15d21b0c490832108f22a7c4588f2f0d2e05f40a482f706c221344cf417d9e1615d478a8f451e5617843b38a6f1f021ac4371897b05e60abc4b4866307ca2a5c5728a23135e060c4db817d13d627a44f388db12aa063436986cd05d238ea157c61f078e185c8038fdb1fd60aba22ec59b1e1626342ba88850d363cbc7a285e111863f6c7f5899b0ece3cac78a8a9f08f20c841648d651ac60d545488a251086279c4f689531cde39647218e3b049e090412681770a061174238459b82920bdc1b08aab109a074c3db82ec85d31de417444af8da6066c3b9404797a22f3c5e28bc70c2e00f40238b6d0f0a21643618908808f2f1417b8355179e176435586c3178a2f1c40286930b460bdc0a4812b17a2185c01e8b850c3a089416a88590ce2126c2af859b0b2e170c2d085c10b3e1ca40a482f70ffe0064046890b04de0adc033804717b613f428c80e9095e00d4136472997822a44573861f179626345e8872915662b6451d47298b82170c17b8bcf0a4e2b1c5e08a3b135e1c8439d81f503ee27922eccbc51081168e0a482f717a22f145e386051556074c2ec82ed007a089411088590b461ca2402cbd112e222045b8880500792bce3b986cf03361b4a484c32512110abe5e58f0b0aea3c547a285e1055d2b8e17b8ae295e31af45e74aeb92d226ba1bfc3ad06fd2b965e58f210aea1b5a571c149037d2b8655f80e695bf01842514add979e13f428e84f095b713f43bd4ad3810e2b4a56cca910e2a0f0a3e6c5070f99159e4c6856688172f2c791840b04b92b5e04181c890d30c2443442598a4e2942104c20904b12b5611c88f695a725443754acd9f220bc2515c31f14552b1640c84d4922f245c19a4ac391623cba391c72308a510a66c784291b190bae43d877911550b1e16382ea9017202c54f494197822a4438a89408b97317c2e548f785fe23da560c21109f52ae67978a9d9e8a2802319c4430c652a6e020850701bd29fe43d8a108c6719fc31946619e1619824cdca6f1539160671d8e430b02266a53cc9750c9521fe7c18f948f3b012c22a4661859e1d9c52485751e461b522abc5450cc2155a3b9ce3b09da1b4c53882568d831e743b9469f85ee1ae4173455b8026003c2ad4551802e004c2a84271802a00341384673923e19ca34ac98f0f3221fa349c549043e1b0216fc69305bd0b66349869484d309a434a420984120b62163c209058d17862f0869e94df17847b74a018bc23db214cc29914fd092e1258a7e85733a2415c45e39c3e178a3f6c5bf0fd927e62818ac2890b12145e748fb94f22f02080c54502010f3e36183ce8c7305a431c448f82d6123a270c021003a) (ReplayFast.packedGroup 6 0xe645e24191834a292c45581b303420cfa088c191141a283c5588b1b022210545e783950d221b0c3ad82f9119e09342b48a93090915a657585618a06204220ac75b032210540888a0d141e2ac43488bcf0d860e5452f83a9074a1edc463440582b60dba1cacbcf141a06445078ab102221a44361875b17821d541a34111941a04444fe899482232f3c3ad83950d8604421cac3b3141a283c0c8852116362ac458584c30f7e2f2c2028569178e05843ad8a07179e148c558869f10fa1a3445a88bb070a0e542b085b0880b283450785211562101449a456983222c6c5068a0f0a422ac42618161178a2f2c34589aa882b10540b08bcf03222e8c55885711796148c53683b3110e1d6c1c9887d0d1a26ac5e2441583222e8c5588a6d141e212449a42eb97821d2c495875f18fa186210dc1d70f6d06460c88af1179e1d6c293834707260ecc3aa8bc1178a0be43e8419195e22f3c506875b141e20bc5b7888712321ccc558880710662f2c242841504e614341d983b7076a2ca44b4833912921e9c565871713ce236c3d281db032207242b4821b05d62f1a403caf117821d6c1a3827307661d52246c3b3131a12345e54297978a07b45fd81ee841f0194038829683bb201c0ee820e90ef088c43b46559122258211cc2390ca92d6609f85490b252d565588b548f5f28cc0aa81ce8c93140c4684237846e29d22d4cbcf0d7a16a4324822d0dd61eba5abc4350b99106e5e88a0d083526b605789ac96ab2dbc28a47618ec21e225a9c50314fd2d3e225879e969b2cb459787909697094c5e84b478eca131c3184b43979e2d0c46a83b7076a0c9412d4b45809608ca5a1c6bd179d1ade100837d0ed118ce1db88208aab15545e8425b85ee096a2aac5550d6e0ed41db82390c652d060f98145038527b633a863d0bc922fe5e5852f070a27ea304cbcb13da182241bc543106d225e45f81ce8f87225c3e14b3f88622c42066c22501992a9617c87b705d919161f283f31f21033632285d4815702ac06644d397a22ac426945cb970a2a9224ccbd10b961262552ca0715622a9259ec5450f3f073c22a879e821f0adc0874b3b9576094c396816895f717dc2254a7f97820c6c57d81ce8d5f1abc53f4b398e9e0c8a593c6eb072522ce5e2861711652a6e59389b694ff149416247d586121f520dec14503e606f2538c0330391263e5e888db13011cde4c78736949f10243e58bc685330a64709824b11fa37ac6128e148b3722442cd499d91222672421c7a71085275e2488a9a82e305e40b847f98ff22f020b4c16913ad227e5278bce838f071c44f498393062f12504c3af14e104ee007813a8c6718cc5e847e3927a29fa28acbd10bca32842e6431386261452381c32b0fc50dce1d887028437086c1b945ed96d617b22abc55717a11b0650486c08ee328243b84b378126252a59ac01d0032083a48bc023003e083a1b2c36509661eca3fcc7f9122d282e7ed8a0a9667010c06f49858d1610b204fc595013e06fa2d9c37d0b6500b61ff802d07e914e60a485388b132ac42c445398c0a14e236cc98517a10bc636c82f0946707b40158a32966316e460e85b48dbb047c36e460d93da1832036c50109f22722031c06d00c60a5a595c50109f21dea3cfc3690b2d029617b8bc5014a2f1c803879f179d0a961528176964b052433889d514cd274e1538b2a8f3f1af439a409f91ca027a36fc36b0de90496027834082432f1419284d8823f0484092811f08a91b7636f86dd08a917be295805912450f563cf87370e2a0f521a7c1af0356037a148c5430ef60e32105c6a70415032e2a186bd075e17ba052cbc5164a0e5c0ed8a13073e2f3c80386bd16620ed41db85e90dd61edc14880b5014a032c0b0834f05ee0bba065d0070c2e032c015832481970a44803861713a6401c30b84a10195274e0e784dd0649029605282908193274c06485b496632f3c80386bd11a92cae049826e964f31b44d946ff8dee073c37f8340964b2f3c80386bd164e401c5e781d7076a2c945e24b27a00e23545e24b25864a401c35e87b705ee0bba58bc50d135d275e4ca849113ad075617c81d4869f0cac18f834e869b0d8c2c8410f863a043c1a6402b83da00ac12f4b11812612dc2354a4f8a06293a584cb0917a12c3e044895092ab2f2c30f805912aa27ea584c82d194a232a29ecbd1088614f23e3c84f0f8d1ac67c186b10af21b1c27a820907b60bd47ff8ff1129e25ec1f98f948ccb19d433285e488f7085c17b847a94ef29dc5e74af38a4e2f3a4dcc9bd13712b165798ac50da51ad635a8bce926324c40e74097839e0d9c04b47f1839e11543f840a7865a029a580c1c900a208ca57fcbc50dee073c0aa893295fb2f040f986f706362bee04780e495ef02bc2fd4a5b83e607dc37b837d14b527d65e3893d1135255662283f68a2b1454122426392aa27d41314ae99782144410a4ae580de018c254407380e60194254494b929611a21fece4311c6397c1fe4ac787660faa55ccb23164206fa55bcbcb070a148c4fd80af0f752a6e23a82549507148c1c28a1e94e30ecc05b4a5b921a10aa516ca1d0c6910565e7875b0a0e10521e2cfff05ea0f124fbc52b142d27ce5e3893d0f5925fe0fb803b0e750b0e16186308f43149c13684ea8ca327b44bf4257820a1e8206bce5104ad02b6056865081ab))) (q (ReplayFast.packedGroup 6 0x221479842b99ce20ae2412ce71153d0a6614c8e468f870a64724400b8532002a125c24b1c8d1ee61258e488d9b092c00542dd85ba1b32284c2dd1c890b26164850889df0b2427742118422142237fc6ff1789129e52984a689a3252c26846218c421ee23d7c7af1789166e506859a8e9b306c5e5826b02b61eea1cfc39f17a1154e3a68bce82df05bc3e142c58a660b1221ac22311ad106e4178bce843320945e84141843205020c1c435030508de2a9823682db05b420d4913886e2c3a2c4c58917a1238e5138bd0911f11144a8440f941e103a376c76f111e1bb2066c55f019905a60b58168864309446ff829911c6244c492832092c32e8c362865492bf1b0c5e74589974616224a4ca1512bd238e72488e28e6b1cd45e34639933218e201bc037128f0ea45104927842213ba36fc3070dbd249610882c91af61f8c6b249139c923914296457197462ac42b846398e5a18e247dc15f135523ce5e38e4f03361a9a478c6051681239e1cb88ca913f35ec42f82b28f9b0c6c0744627853238ec0058e470ced03e6054807301f113b60808bce8273056c09c40d789da035a28bcfdb0d4615e43138a0a814310f405044af9782145c07140ad8a5602b206bc4af01ad02b602c80ac8d5b0ecc4c6889f179519f63e68bce858b0ccc33e86ad05891a965e786a50a0213c231dc4b3128d17ee5e785270a7d0fc602583f0845b10c41b240a3810a028c21e822d0bf5102e010801905f2113c046821704e90f4e43d89130c750f361e983cd14b90c4620583110ecd02ae15384b70155235e112821710b22f1a2f3c68d0cfe179a467c095140923261368ad681ff02a403980fe8dab1d9c5248a650da91b7e28886de9177187c13547b989862c141d9826a8cdf2f4450a8b08881f2254207465195221942210c0891189022e045842089a311ac234850d06e226d2265c32504b50c2e26884cb1391082e337830b0a02082a0aec7b902ba07221cfcb85073e175244bc52701f922261a181cf06fa12b2155c8e705562f1a43ecbd1140e154235aca910d6921e601c81c890e713fc5e7418b929e062a135cbcb0a4609aa25fcabb097d21261b889ae897f094c55e84be88bb2e1422e41d5864a0752419c1c903b2021c1298a7d0dd120be2938441072520965bf8a9490332ac426148118d7a2102247cbcb0a56123a2b9c10513fd129e25584a7016a1a342b948078d7a2f3a0a9cbc502a50efe33a89ed077e1eaa14ecbc7042e0aac14e47f585ee0b9a3f9cbcf0a1a1dda3cec5c10b860c6c2938233122a1e723e9c343166e073a34dc74f092116e648685b88d2f1a5c34d8a651e5d1f2e33f8a308f830a1414480f684770c24303803b047513ee16484fa8dcf1dd455087f28833057c1ca40d981b208ca0e3c9eb13d2071c20c86e68e37235c263871a8ee720643e5877283230c6c0c8837d08551e9e2938bce8f4b041405481028ee70cec38dc71b10551d765e2815f124d1be65e786eb09d508ee73284c504761be23a9ce0702591d363dd889e8e9702242fd42598042008c00e865f1679085612c8bce8377142c56d40e181c208540dd470997a22e8c36c46b58e3e26222adc61f0ab51a9e72e8e728d3f0464554425d97963c842ba825c8953019c03a84a88c8f048457f45a58b4a16ac12f463b926e24420eec87903b918a63af87d28b9f016c1d983850a46187c4e783f48b9322442f245c5919228720a9c15303e60a5a2b4c04f03ee07c2247cbcb070227ea1cac3951789109e5d18bd0882b2f1c49e8775031d0f165e2805907332f140ad83958c3e097a05bcba3016d0de64ab8a3304ed0dd62af85db14d10c0e5e583030c3e1dcc44b41438046007c0a186f715550d4e33a8956867f016c3df825e86731efc12f433796aa2f42189c14911c90b96291837885471a3431d429f909e1fd201fc6050e0215741a1803f0e75098e5488352804f2f140fb873b004e101a0c1c65f0305071642a8694836f2af412983970e9906ce33a865f0a2906a62188738834b07cc39d41a186ba0a7a0cfc8fb143206e20cbc715130d06561ae83748327109c1294141828223ca0c8c2a30b92173c487418b9fe21b241e241878d4e0c4a0c2c42d039d060e33f8336829f2f3c5b7882f022225a45588acb03060894443888b111222045e38185029e2f045e288871116222449a8881178e089441280b705f2233a0c2c935156221442478bc5070e0c7c1728bcf104a1b0c52c89c10d1a1efc2e2815f0b61060e0c18111131a2f2c5e78781158e14aa0c1c75503062a4c0c88183179e2a245478a9316de04443aa8bc1034225a44178ab11596268c0d2818b0672061c0c28bcb032606dc13184c9178e065c439884f0f0226920c9cbcf156204445b78193105e249431488730656213c3c083d683272f740d48b5f0bce2e8c36187770c8e147a0c5c969105e2b2c0d289a3033e2f3c5498bc10316064c5e7882f0eba22ac48c87810f81064e0e88ad10326132449288ab10e6026c3a98309109e037c290803500021e044cf41918eca2f0417c80951021062e0d2819f036e065447884c883072dbc0888755034225a44178ab11596060c57587a7033e06440ca81d10eba062a0c8c96916de20bc5588acb0222064404d8bc10366140c5e741b385f220420d0cab1173e2d7c2e68b83038a2f1c43a87090d6a) (q (ReplayFast.packedGroup 6 0x263405b433f8ece235a162ca8d13d226c2139c06101ed067e4278b2117462c1a0bdc8af0be104de1868b4e8237094c473410d8fda24c207ccac31151036678a8a2681ab2ad4531407b81b2035403d893d178e2f3c195805b02be0d4412f883f0d722f4206ac07b179e149c02d80d90d32035419b832b0b12111c5e88ab116de179434680f910c21bdc20340d581b21ae45e7407b920604345e88bcf01aa01ec49e8bc7024e04dc5e5410d81b21ae45e740d580f61f7c5e7805b127a2f1c195812702be2f2c12f87bf0c2e0f6429e407b979e0364086890300f62f3c2ab898d0a4e036434c832b00b6145c1198923178e1acc3558a6f080e035408b86f70abe0df41b4842d073a19e41f6410d8d722f4206ac4310a4e29cc203802903e6157437b837d06d228fc3b489ed08de1e7c271872f06ea03cc510407b979e149c195805b16e201ec0c0885311b6101c4e187e7085a2a5c37b407b82921d7c139891b179e155c29380d90d320cac02d82330e06248c48284b905a21acc3558027080e07e40fa86f706fa01ec086811b033e19e42ed842c80f7016c119875f12362a04191817b1516035408582530cf21f3c2ed807a84e72f3c2ab832b00b60e32093c68b11f5045e22a811702290366093893d01b22f2c02d832b18fe1f645e38399179e148c218891b07261d5c3dd83230136183a06cc127127a2f1c5e7853d1206049c06c8bcf026f0cac49e8bc700b62e8c2c587d918fe10c40af868b13be101c19f81f70b06157c59d842d14a628d40e7412780b60cac24c8127179e149c539827317a1049e481805b0656049c24c898d1632241c5e8867f179e149c218862304be0b143c981370aaa04840aa86a509e2248c20384c3145e13e40fa855f093e01ea24cc1271632016c5588ba3179e0cac2938a730ab6240c3104127824e2f4432f8bcf0862088c24c4127979e049c2abc05b0656149c5398a888a2f149c0598748824f016c1958bcf0a4e29cc2ad8dff001635ec4938e07135e1f0c33b85571e16200406c838d1bd62b0455a852d05b21664203890317463d847ce8bcf00b6049c29387ee824f2f1c727819b1cb2184c34b83e7024e2f3c29384310abe1e4c278892309f2140437b8a6b094210b2093c5830f7e2f1c803857520620fcc7b0805b0b0627647908993153a145c7ba88cb0a2a2e1453088a7024d156e46a86fd0dd50e364c68ba30a4e10c44278b210ab6188c54a840709b206c40d3855d0dee11541be8369071a1da42c6855f13c109ce1398bca8b332f3c02d832b04b2101c29389230ded156e29389228aaf2f3c218834688e31eec41840d9979e0cac02d80d9127a1f7c5e3815f04be1efc30b861f179624f45e3855707b326345d184831676240c5814273917e156c3dd40d9979e0f6402d832b179e24142cc852715220364139867f14be248c37b840684e717b45b88ba3126e0cac2938a7304661c0c07b810d102612e423882530ea217944c782730746076c4298b13156e1bac26145998a4e1fbc5e343d997a2110c33f854507b103665e785270656016c2cc862901b21ce40bd84850e06111c25c8750952f02a407b4a95978e149c0598748944f22145134a81952218a2210c42103911ce606c8a80805f00bc39c4a8f965a2c5458344f78a4e2f3a1d3c3a709fe13da544cbcb0e9a0e52535c1f303ee29ac517495597960e14297895494df2f142ae840694db02d43c944518e0601445e2429b8d1a114414d498b8a4e2f3a1f8c01d00360c6c1f846e593161b922edc55f0bb62c8c261436d96460db2492c4ed093522a654e88a9124910262048a3c83173fac4588f8107e61a8c7ca857912f6062a534ce3b140124a64948a42887f10fc5e748378c2e20da52fc545085929664298b0494a7246c59c4a4b85fe03a2523c8f31c760ff2417cf15105d18a648d8628851b0a3414980f6946b140c40149fd8a4e291a4b9c3cb118a14344b98bc0859f3c5c16743d7864e0f5a11cc65f047110de21b8a348e1b187c4fe45f58e1a2f42041c2210105083610685f493a3072418389d08dcb25743724a498bee2392402c62d100a18ba4b7cf75152d0e5e5e883971611084e109896e94672f4450988ca9463063450c85e0899b272403684cd08d526964d28bce83bb07745564a27953a249450cca651e550fee1fd8c4907ed0136295804c941728dc7b0431385ee0c4a341c2f705dd14f65e886830a7928163df8bc5065a057c025825e824f18b44028126889b2f04281844c891f2f2c00b80150f76123a083c107168927364e689c7136d03ce37b81a306d203cc2c648c18e4a1734112857e8bc72f1c059857f184e2302217c3b30f8d0b2616485e31bfe13ea03bc6f700ee073a04bc42f012d158604a85609403298c51e882513ff10244a849fd978a016419281e493f7140c37a49cf89de358c1848354936b0bdc1aa49af900204b24d2c523074224ba35fc6bf1781268e4008aac933310c443349598dee25644c4c6f7097613044e4498789f62ab213ec05904f925a60fe81ed06820554025834292a3393c55647398862234439c806b039d252e2ca8c3b0b2123665e38e51081218f672c8612842308442f18dff15810efe31e83be8e37236438d42b3924e0aca492cf471401235e7a38a6e8bc33d1c2f048b19e8a29ba442c8b11e611a5e4428696905f) (ReplayFast.packedGroup 6 0x3d846ff800b1746221c03d829f04a21f0c33b88011bd6358c27d8ab50a5a021478582d91e4215d434e83e70d423e745e78589009210c402d90071c9e039472c8fdb07b210cc1e3857913262a747c08f9512f6253c3da90310d7219fc1f0854503060e6c11c85250a320b5c2808031080e27240d681a3048502ae2188527145d021607d80071796083c1178bcf0092221c03d8ba3053e13fc14a82d10735012607d8007179e2f2c107822f07e63d846ff8ba3110e01ec14f82510f8620046f58d6309f62ad42968f21001619dc48d879b02fe016c7ba80851e1615d416c8f9d0d3a0f9c3508171063e156c2038fdb0af20bdc10e80490abe094c4c28a530dee1ff40554049876603ec0038ba30e7a221c03d8c7100121e6c18f891b00b6057c12f861d14de101c2c5868b0bda2f3c21882b116ca1afc02484e309b6140417782890b390ac62f68bcf1236221c5d1879b1436138c35c80490bca2dfc35f421d878e401c1c68993153a3e047ca897b129e1ed481886b9043905c607d80071796083c11783f31eea3d846ff800b1746221c03d829f04a21f0c33b88011bd6358c27d8ab50a5a021478582d91e4215d434e83e70d423e741d98bcf200e393c72c83d913262a747c08f9512f60bcc0728fdb078e253c3da90310d72088c0c140e5978e08bc395879b1746221c03d8a1112362dbc072817d16322a644e2874710562a6c0b8895d0d3502165d18887000e016c07d807b053e2f3c5e5820f045e311c218829505960b342038a6f027207dc0f983cb119a02141b281ce852b0dac218803f0f6508be48d888700f62e8c3cd8bcf1422214c0bf875f11b608bc14a891b110e2e8c03d817f0f362f3c508885311b608bc3af83b30bda2a4419187f90ff61f5c2418b3b0ea2249439e83a304390a561c783350fae120c3078750841f2f2c07d8007007a04ae5e7888700f62e8c14f82ff00b6025405c40e5978e2f3c218872b1746221c03d8a11163220fc0be89c515360dc44b2895d0ef212443b783df0f6615742ab403d910e001c03d80fb17460bfc48d8bcf1422214c0bf88db0562001c443891b174601ec0bf80fb1422214c46d8b710fce0a7c17f8bcf00b60ecc01e888712362e8c03d817f1422214c46d8b710fce2f3c02d83a5075203945e3831f02be1d0440f85c7080e0a544c084e909ce157c52d403d952204ac5e3831f02be1d042c5825f130200f42af8ae706e2118c230896d157e083c52542b1845e0e6c283898d02561cd2117cb71110e2e8c16d86b905c21d444d3860b0a6904ae0038a911236221c5d1807b02fe03ec508885311b60474559849110ae256c4df81491085039648d8887174601ec0bf8a1110a6236c5b8860f134d001e5e780fb00b6221c5d180071232213c5908589160a188c362896112222f1c195815f04bd001e5e08bcf000e016c072809501730abc281843111a20f2c0f98145037a1df40bb84070256180c30e80b880c72e8c031867081cb0bfc5e04063855e200c31d88670dee0514267877c800f2f3c07d80070562049c5e5872d00c6283c1298ba302be1624117406385621a2c0af89c3130a03ec5d18bc1000e0bfc5e786fd0ffe018c0938bcb0e5a04743a0875080c72f045e7831f00c6083c07285028cb70df42e085b085632f3c44380fb17462f0400382ff178e0ac43ad85890556283c49e805b0cb6157c5a4825303ae1c9c3968bcb0b32187c35b80050b821de440d836e8d6f2f2c3ff83ad0d261edc04087ba8cb7001c5d18bcf110e2dc45e082ff05621d6c2c482ab055e28745798a2e856303ec5e789c3110e2dc43f38bc7023a0ac4216800717462f0417f86fd0ffe2a0c5e5872d02021d42158c05b088611143a8872d17961d34158400781f6215442988db000e094c42d87e0800f001c5e38bcf10aa214c46d8bc117461d044c044cf95722192003c88716e2215442988db0fce270c5e78bc101f62e8c08e82ff0922094c3a882af1272110c32d8b7f17061624325895b070e10ac2e185bf0b7a11544868a830a4a14645e589c917b61cf44df873b000e132452243ed86c221e207dcbcf01f61d6c2938a4100b60fb41928233080e00a42ae81f30dee1154517837d06d20e7434286790b4a04a44e4866b0f3d114e3df896a87db2e8c443805b01f62f3c3ad852714822dbc5588a1d10c21bdc192840686eb133c1ef42ab837a2c8c1ba8623103903ee5e78527055610c4520888700b62e8c1f68bc7064a03ec203802903e61bdc51786b70d0a19e403642ab910e2dc44e187e7085a2f3c293805b0f260c9405486f7080d084e73382ab1cc905e60118021042505d60ba817908a51c0e00c801b04251ade21884b30d6e06a237ec7ed037a20745e587bf06d91a964698bc08d032a742ba449f97a2221c24f43e592de0f92314cadf0f75186e5d18818882b10543b0422f863e08bc58141818616073a0bfc18102fe2442307c101179d08be02d87bf04bd08765e3822f0d02057c18f821d05dd17c61ef89650ef1166645d8bca8b1326342e78bca8ab7057c18f89df107e097a1d7c523075e0faa2abc05b02c207aa2aac52303b2072400687bb06e625e45e0874f0e420e2c30d453d8daa3da228bce07135d127e5d183368933221c5e843ed865a1fba1ecc38d0336184a1c6cab511b10d46480807a84e714ac13987ba816f))))) (q (q (q (ReplayFast.packedGroup 6 0x20040018f211796001c8038f751af608443dc88f307e637fc5608ab51cb2184c16f805d2062011c7b0806f007a157c558853880df3c2c2ba89930d2e063454e86a11f023e5416987b5129e3e744bd404791ea2af44438b71179e262c0b4804704a5017655883251576157c5d188830cfe096432f84f71482191c52d87bf1836101c11b804b00a21f2c5a78455028a0db41a6878a808f236c0ec84b90fce02d453680510d2623ba01ecbc70336393c6f588fd0d9a1a3c4008f2117962e8c8038f75007a3d841f980471e1626342ba8dff04a21ee447982d90d3a0f9c3508bcf08623e7402e8bcf0d72088c0c1405da06201747ed83c70af21ed44a7897b1f2a3e0454e89930c26396455a84fb05ee19c40a48d630ad6200c031c63b009101765e784310f4e0c9400440498dee133c3234009948220fc0908008808f0bdc5e7803d10e60a5201ec00312362f1c4438ba316e200f449e8a110b3621544d38101179d00f617b8bcb00062f3c2938ba3110e2dc450e8bc7009237ac400892516fe2e0c6bd803d1ac6011c4c6873d1bfe03fc19285751e423c2c0cd8e4f042217b421485091cb21b3c47e87b911e60ae44c986cd0d1e0b6434e818d200e009c0048f9d00b9011e5e78527178e2e8c4438b710092287407f80391746221c5b88a1d02921814378804705a20d1a023c5270e0206fc0e78a5b06fa18d4397403d9796000c5e78ba3178e2dc40248007131a05a419282ff0a4e095c5d1888716e228740a4879d007a263c4298a5905562c8c4b68495149a02bc397400397962f1c5d18003008e246442789610de5011e0238bc70336393c6b284ef17822f2c6f5880105921ee447982ff00c6157c55882af00de3c2c2ba8bcf0862140c40184551782140c21883f31eea3d847908d6509de1b3434782d90d3a0f9c3508ab1078e3f6c2af82c9200e37fc27d8ab51cb2184c4c98a9d1f023e541698f9d12f6253c3da90310cfe1ae432f842b09e2025423b846a80c72f2c5e0804700060bfc1578bcf0862140c401898d00c611545e085030862149c5fb805101da03ac004864101c6115c22c80890e5e165a037cbc105fe0abc288804115d21814478873b01c2290c4b6837d0cce19ac3428a3f083a2722023c00317962f1c5d180471232213c4b086f280bb0b242848e591e160f1c7ed8f211eea1b3c1508f151e561d9c0c581012061012622184470e49011e0018bcb178e2f3c5e082ff00ba149c024855f157a2aec362825313ae011c0eb804301520414073806f0c821a4c136404980062f2c5e78bc717820bfc1578b71110e2e8c50e8049003e02aa024c98d17462dc44438a1d179e0bfc1578049055602aa02eca0f0239011e5e78527131a0bfc1578b71178e24f44438ba308aa012415587ff12da00141be868d0fce1d6c46d87110ef218c43168161016a0dbc25580d1008d01265e7852716e2221c5d1885310aa236c08e89c30ea21f9c24882530886296c0b78925070e1cfc07780ed080d000e0018bcf178210c44fd869303d218dc3d84009910e2e8c5b78ab1107e287426e888880072dc45e58009131a2f045e38007110e2e8c5e7852704ae0c94083879d0006213c59086f30c46157c55e881d06de06140b0868d0fce236c3988717120a2d1a001cbc1179e000c192879d078e3f6c29382571e422f1c0cd8e4f1aca13bc366868f113e35ec4d787b911e6002478582d9179615d434e885f200e3dd46f588010a1239643098993031a3e7401e903103161d9c7958f15054237fc367403d85fe149c221867f0a8a1ae452d87970fb62b52001cbc1179e2dc40048bcb131a221c5d18ab1086220fc05b817d16321d1450e885310aa2cbc4c788db0a4e095c4c68bc71386297c52d881d15fe24cc4fe80030076012c08388bd02c202d419589ef06e900265e08465179e2f042938257179600f4192879d020e221c5d18b710011011678b8f2b0621002601b80090c0a073c1be836714ba2d642af872f04da28b201ec5710d49002617f804111e1001e02d80490172001c48d888700f62e8c07d879b00922f3c0bf805b007a00242cc83ad008a04ac129404581f6001c4438ba300f62f1c04283f31eea37fc005829f04a21f0c33b88f31e160b646f5803d1ac613ec4008e4f156a39641ec86970092016c5e7800901ca3d841f386a11e46264c1c285230c3e0fdc218877d200e01142188bc7070a187c2e7852316de2c6450e89911506129402e834307f202d42ab80030be22a6a022cfdb078e0114346867f0ec640c47ce85790f6a253c4bd8f951f022a743918a4081730c7c20c404588620e14291899100ba0d0c537804505961cea004c0fb000e246c4438ba300f605fc3cd8049179e016c21c80090256094a004cbc7110e001c03d80fb18e200245e7891b174610c42f680490c3e173c291879b0e7a05c43468a1d16ca1afc45180b90c5905c6218861f13222a0c25986468257155409c82d7073102e631880b50aae1574320403d81f6001c5e78887174601ec5e3843100920e1430f829f00b60bfc1b985030172001c07d803d025502e607280b910060abc04484550e9a1cbc2da40e59236221c5d1807b02fe28444298b7111b6183c4d34085934a012607d8007179e2e8c443807b053e016c024831f0d16162c17b80270155012607d80071796083c11783f31eea) (q (ReplayFast.packedGroup 6 0x2f445d18bcf05fe01bc157405b979626345e785030006012c5508069045e2f445d180a7063e0f4459d867100fe016c0f98998814f2f3c0018069045e2f44443807f014e157c5e780e1054a26140e740a7979e2f445d18bcb00de06cc18f80a7037a114c26e40ad8d8a000c5d18887109e1e0c5908253036e188c45b81af0a9501fe0ac854300fd029e5e78503133101be0ac806f0de601fe35e8145002a08e2037c5430abe1bca025c04b01d901362ed858c809701a45e7815905fe012c183882100a213a427287c111ed012e02586330b51012e034820f045e2f444438ba300062e144b8804d00fe2f2c4c682ff02b22f3c281806f045e2f444438ba300d2000c5c2804d00962f2a037c06f055e062c0b881b311ce214c52c858316461efc3ae805103921cbc1b1813680df01fc5e785030dea0bfc1b4836315fa1f6c0ae404d979e013405680a70a560164146810d0abe15244f18552809701a4196884f131a08bc5e88ba31642188c0af825f009601445e78503041e01bc19885f714a222cc28e81f5034e061c148406f909e26345d18b210c46057c44386f30456157c0708455166216dc1458283052604e40bb874b03da0ddc0e4406980062f3c1178bc7042a2f445c288870eea24f4316806917a22e145d18887087e10ec0ed882d0d8a215444e865480d323741ad816112e2140c5d1806f0eee0b6c17084390c3e140c5e8837302ee15a409c81c901121d2c4628069039e0da4064833d0abe14520edcbd1170a2e8c443843f087620b436288a3036d01be0018bc7045e2f445e5821515422e144438775127a18b45e789710a062e8c4c6823700de2bbc57a86bd0a2a278c519878709e222740f581db0dd6022423e88c480df000c1178bd1042a2f2c5e38b85110e0d6c4c68aa1127a08dc3df87750c5a23740b08bcf12e2140c5d1820f052a05dc17f82af0862200c03784550abe0dba14acba31232213c4b086f2842b2f3c2818431090a149c003821500b20b8423c81390f750856001822f178e25c45e784310d5a140c10a848510062f448188f9d064a0b44170810712260a546f5813907da3d847908bcb0aea2f1c0cd8e4f1af6249c366868f04221ee44798f0b05b21a741f38801200e1ab410783c71fd6217c5d18fdb1bfe2b0455a8e5902fe04743588f6904ba3c5415086cf1aca19c40a4818b00c50a565d1884f16421f1c311855f103a025432442898d261b7a143c0810391060e49e879b0305062e43d818b0005043630f810c847317dc375884680fb01f40bb42378c1210520f6c50303d908be0808bce8457000c3e3818b82e2062a096c2b3025908761b4844e841f000c24f8bcf0ac507be1f386a283db0fc453f41eb8f462482077cf0b01dd079e304878883bb2f445c2887c83473c5412e8f68833307ac1a081610656226a02dcbcb116e101c3df805b160618944ba849082b308ac2a48158831723d44a48252831324fc40b41838e561fdc373417f978e393c0cd863c82e3246c0b4835102fd05be04480e882cb2f3c1da841a8297048405541458d7a23541db85c682770dc42c841138a5e01643d2400380062d0a07ec0a9022603f2095c32f0d5d04767858bcb1e4215d42ec40ff839e0df42dc40fb9336268a07bc1dd0da503be78a825c81db21342f140eb8e4226c2072cf7501c901de209807681cb1b8c0728f8081cf3dd435083f281cb22c450c88d681c3008400f801916a62f02068cd8f101e363205cc05103dd02ce29384f08007000c5e88bcf0d721272057c04b080d00267908bcb15861a02003c653179d000e5e78003086202cc29386410aba1a2c4ee832d02be101c0f6804b0c3a18442d385a1015605140bb82ad045219ac3018595107d000e0048003178e02e4004884f1232000c0038887174601640578bcf08722c840b4862111ea094c38c854f0aa902be00183250a5e016430f8bc101ee02bc5e784310f3a01742a940b9909e24644438ba3127a28444b08bc1179e10bc03dc523071101762a484048013017448d8003000e187c1c28bcf086200242af88f5087205a412985550272056c16b82e1135616d414b87770d0a07d4595400980062f3c19280590862148c30f8887174601ec12f80b906d2170400485ab0546165a05cc4390862148c52083850c3e18d443089ab15fe056c042c7bb14e101ee2978a410c8d01be4f082ff055e2cf43ff89e30c75017600183850c3e2f1c44380590a5e0c945e7843100de24f402e406f9782000c02c852f064a1e945e7843114e60dcc17f861f0f3a1cbc1b7881d02b61ffc3dd81950391017612f8a6f008f0584253403d887e2d5a001cbcb178e001c4438ba30006246c01e884f0ce615c4192806f0abe23d438c83d3127e01743a7898d151e01ec0ec888716a213dc3ac8047016a11443e5813b02c901ee5e785270862290403d84310a4e29040ec836b008e115452e8b230c460dbc0ad88cd125d01ee38f85ed16420b143118791074614ec2a6881d11560624338814b0c5e23a40b081f703cd01be01e8bcb17461bca02ecabd04a611d43894047809600a4119403d8006246c5e58bc7110e2e8c01e855f157a2ac455d8047127a28444ce8aed15ce2be420785130ede2d244fa862d031e0a1c41a82fd0a72131c54d8199061d011e01e8ab1078e3f6c5e3819b1c9e37ac47e86cd0d1e) (ReplayFast.packedGroup 6 0xbfc48e805d07121aac15787ff068628fc4cb840d07d202d44e48140814f283c49a88db055e013c590871705c60fec1fc8764811f17fc1034089978e012c14b8bd112be329c016897100162f3c28f837316e2220404485e711be0eb44cf4089979e148c1c289ab02b609b431484ea805b00b400f808f003219245e7402d979e002c061829717a22f1c17f802d0862148c21c83730a060e1430f868d0ed226ac259815b02aa07240e780890076013c08a80e8805b002c291853f0d560e24281843106e6030c057861f052e2f445e3888109a6038c2af872f13c200b4044863b009e0fa44628999014e12d42588177064e1eba016c00b0c3e030c1c283fb178e0a5c05784d30a060dcc5e8888105fe278411b802d13321cbc01d805702dd045602b83fa81c7187c40e802d870a00b407183e9009e28fa07fc3250bdd038e21c83730a06187c17f83fb01c607dc01d8413082e015c07480890392056c09f85b503e216bc2df8603064d038e22a81cf0f3e16d4078820102b61d6c21040c3979e002c291853f0d661aac1c483ef0c3e08dc09240af8016257c5e7850308621dda04cc1f7013102b619284dd0295002e5e7800b0862140c0034099864a02ba032cb2117a22c14471884b0545010635e88d480172f3c14b8bc7001625c45e88b71064617ac18783b31102012c17f84e30d561acc27480410abe030c2e68a1d141e28344468325154a00d439d857312b1010619184e709d2012c35986ab09c6010414b8bc7001625c42f5830f07662f4444082ff015a0abc07180ff0d26052417f82af0ce2025403280350131019617f82af0e7603a40fa81f903e615dc03288e881ff05dc120835481c70a5c5e88b7105fe2ac443a8b19143a1efc40e80ff15ca01cc07480e300862a12056c3230d661aac2718bcb00820a5c0058bd1015a2c8434981490ce204542258829036a0dc4461844c822b045401a803b0131045617f80950ce2113407488c3023e0dc42cb409985d223a41b1808080832f3c46982ff0646138c020800b01320ea414b8bd116e217ac18783b317962f1c440820d0abe1cbc18889c1163e21ac43788ab062a021c4068149108a2d3413d81f503f2080c08a420d86460ea4274804b05610456334858080172f3c0054063841a07b2005c00b0abe018a005cbcf178e0ecc187800b0646138c08a84e905fe0abc15681490ce2025449488e9118a17fc0bb84b509620ad42c04115852e2f4455884d31632219434682ad103a25b2005cbcf1ec22f2c14485751e423c2c0258e7b178e066c7278297064617ac6ff800b04d21a741f383c7200e3fac18784e30d561acc27484e71f3a045419184e709d2138c5e3829717a22c8418783b311020bfc558833709a62194346881d055a22240a480950b0e16ba08acfdb00c60fcc18382ad17960bfc14b8bd10ce20254235847f090212c4215829b02290c1e7ba86a10af21b1c0b6820902d60bd47ff8a5712f61e3c08e88eb11e60c1c4e78671012a27ec16a846b06c62a940128a6e83db3dd41f981ec85370a6c36e4063864613a4271830f07660bfc15681490ce2018a144cbcf07520a22191c04b0c290c5e41489f886230ecc5e8855f0bd22c1416585cc861f012c4af861483cf2f2c55081e6860f140c3dc8753166a245c338899885fb148426142e3931a2c8450788db0a421c5c32689c70ec90b3636186bd0e862c14165c8511096236a02ecb2114462894294402d8c3e20741c285230a060ab4016859908aa073c324805500ba0da404489d0824b0c9402c84310a0604941cc83cb01121eea12bc52704ad02063db81c904da0202158c3610a0e1a4c15882cb154a1edc27981c90d661aac18b85190c9e1dec24b849285970be44068354858f103c25f42b386fa28fa158c5070736203446342ad8862200a022c04501dd0aae19283c4854728545098935111907b635081ec83672b3416981b283b73c2c7ba8bcb01de3c541418a3101ca062c0ed429f82d6082214dc3d1097d0a5e0258877179d0a561928112824b07f409283428527401c17a428d9276250c5ee428b931a1c72141c8b10ae908e6299879483db15e40f640978c0a025a03bc1cf009e01da11bc61f0ef908be37b862b039d08ae2af8545119508561f9820f8d4621fc0edc2d303b506b60b681ac837b1a8c43f81bc841b23ac08e420b90021d4a096c801025906be36581ae83db1e3c0ed41eb9e422f2c34e857483473c2c0d141db8d8e25ec0b68a57035b08247ff81ac837b15e44bd81b38d8e295c0d7c16d1ffe0b1c0d6c2f502d5069e17186c88333253c364418b9f021aa20c3c6cd0d1d002e005868e82e31b3433b416da06213d20b5d03107b5059e04d85ba82b3059c40a40f3835a03ca0a7c95f077d05160078ace8283107c0cc413791ce2f42095c689025502ce0598bce81f30ebc5e740e18bee0db2064c70d178902b658d814e80b7016c26b40a78bfe083203fc5f9041501be2a4814080d305ac0b6400981f2002202dc2c90a11012e034812700d2057c025822f17a22e8c0018bcb00b6281c1a589810ee211d455d849113ae0bfc18f806f0032006c00e87ff10e2188c015406f80d2016c1178bd10006281c5d189c310fa0c7c0ee8b71086a261414d405b80b62f2c4c6804b00d208bc5e88bcf00de0bfc05682ae80df016c5e58069045e))) (q (ReplayFast.packedGroup 6 0x17c002821d178a015c024805f0d722f3a024c67102922634349832505ee09c4170895701762e8c4c6855f18b608ac5198049142a0da4248804c817702e40cf87bf09b213743cf40b98ce205244ab80270f3e08340aa81f30172072202fc005043a2e8c05d805f0abe26345e28545146608ac50a84910bb628a41b483250a8e19c40a482f709960124028890b046502ee0768bc480bf015c002821d00be3fac5e78bc507e601dc6f58f0b1ac613bc71d81ad04960b241fe82d90ce23d847ce8bc51002015c0029007078e3f6c3498a1b04e2393c04589a10d2e04741f3811f1ed203bc6ff80d080ef19c44c6819f164207c419287bf103a13643cf405f979e2f142b14057900e2f145e788d5076a0edc265402f8b7a19c453d8b2b04520a4401782010c7e1502025c6bd0862149c0f48b26800b2f140758bc100be2a446b184ef1c7606b47858e7b04d22f141928693078e08747ed80bb200e263402580ed05ee06d45e78101108228ac17686b30d56393c110807711d63fac34b80051ac613bc0d68f0b04d21a5c4c6900717821c7c14586b5164237fc4a982ad04163c8472189931cb228f47ce81da800b37ac0028f15110a015c7ce81da81d70a245e740578a4e0bdc0a483250d260164218861f070a17bc1f182730e5210040948057045e03c442e86791392070455c80ea8097358c2778e3b035a3c2c73d8269178a2f0405d821d179e28ac727807711d61a5c02f898d1082257c2b18bc71f3a06f45038b85019a3fac21a86ab0d660bdc0a4857d200e2a446bd83c70aea3f6c0258bc1018628ea025cdeb000a3c544428a31022e3c840778283041e3dac36b8a3b0ca2210c4f389ef12a61b4c16e878d023213540f0804a822f149c19289f7070a17bc1f184a1022e10aa05dcbc510222f3a040c11d03d9017e0fd82a9179e1ae4803895f1fd63d846b184ef1c7606b47858e7b04d22f146bd83c71fb603b440080bb1c9e01dc475869707ce017c7b08d6309de38ec0d68f0b1cf609a45e28bc1055208745e780bb1c9e01dc475869707ce20040f480ed03f61ae44c6900712be3fac3498d7b078e3f6c38f8b211bfe0ab41058f9d023a390c10a8e591ed20204077405f9bd6001478a80d91f3a08547b486611bfe017a156c5270f76187c1c2838b0e5226c2154cbc510222f3a14bc7f3138e26c20fdcbc510810746548898d0ace0cec55c884303f6258c4d481d10fee0a5a151c3b7133d0a6e1dd8a1a852f1cac30640dd8bfe163c2ca80dd0bae073a144cbd10d722102096ca1b055211ec1898ae30d6601b410040d19ac613ec71d82c91c863964068410f83ea0c1408740779af6358c2778e3b04962f041fe86a700ee04b41098aa684f71c7c3b5426b881a272211bcbcb156e27da118c48f0f6e06f20e0c2f70381080e10183d6843b2f3c5e28693179610e43388271039208465e5861f00aa0ec4135420d86c611ca103c7bb018d080e17d850e840310c43388b110352073a0f8c1b3012612dc21881df86e225ca0d9c671012612dc218846880ef13bc71d824b07fa1a9c03b812c81a32ab40d9408b9c7635ec1088e431c9e39645e38d6309de092c1fe8bc10c260ae406882dc800b38ec6bd82111c8639646b1808b147a2094002860702320b7209fce3b027d06f617b8354827f298c09f408b8422390c6b18bc11cb228f44128213011506d64af8840836735ec6b18bc10542034411841ad849605c20d3ca07081e032a0b9cbd10d722f3a0b7c55f0f3d022627f808881af3dd47b480e501ad052e3db87f4828319c4382405f9c76358c27d8aad00be2f02071c60501c504fe30989ff057104962308a28823f06f434c820e808b01147b4411586c20722086ca2908c6299a071c21f04420d8447f81c881af3df40d940d181a21a7a040ca01010228f4282801d01a22aa202fcac502e6017a065c253073d030e59088c2815f10c435e83a6814f069c0d6408f979e10c4059408b89aa0b72044c43d011502065008a3d0a0a01de08c860680bf38ec369869f01ad013e0a4896b1452239410e404b8566073a016c7bb0a4613ca005c04b1456002c14b8bc7005a25c404089ab02aa056c1c2861f05fe2f3c1b9852304da287c25180890abe1b84086842d0856296c01d804f0b7a01dc02f850b064e0ef202fcbcf0eee13cc35586b30f76047c02f80e88113002c14b8bc7005a25c404089ab02b62f3c1b9826d00960e1429184a3143e12b4065815501122f445b882ff0e4a283c50680a70e5e018428f82ed0d5607340ef80af0ffe130425d808f064d029e016829717a22dc45e380890e4a2834040897100162f3c29183851356056c1b9826d143e19f4065815502c2187c44082ff021a25b41a480a6815f2c84290862081031a4c057800b052e2f1c0168bd116e222043f3875b01122f3c2918a1d157a236c0eb8679018607d40fc8081075a13cc1c984fd0b01030e0058297178e00b40448bd111022dc450e8abd0fce236c0eb80af0abe283c3ad893501862f3c33e85230abe0bfc39d80430292020455c837f075a0dc458b84f281870a5c5e8802d00161d6c5e7867d11b6075c59080c30a1a14a41b8837f0101030e5e7852303ae13cc1d68080815f002c14b8bc7005a25c433c868501122f44440868d179e187c5b88a1d0abe20743f3875b0cfa148c55e88db070a) (q (ReplayFast.packedGroup 6 0x5247b08fdb05ee2c940458dff004e13ec10082e5027e298c22f866314520f9c5918080811709fc142820480ff2f045e2821d000a017c017806301da0a940af802b174607144c681490ce21e6c44882f713a62c9404d81b701162c8c03f8ab881172964432813704b22cf437b892d0e7501fe4dd8a2880c73c2c6b184ef1c7606b41258bc1178a0874002805f005e00ac6f582c907fa0b647218bcf100205243388f61078e3f6c72782f71cb2018c7ba83f300fe15146ff84fb027e2ab434b83e701022c8c55c8a290e0223942ae83690c0e073c15080931e2a032c137825d00ce265a03fcbc5043a00145e08bcf00be0bdc017802b029219c403f8b230fd61c0447285c104021404045407f843a00145e08bcf00c62f1402f8ba31e16358c2778e3b035a092c017802b1bd60b241fe82d91c86401c4008f611fb63fac6ff84fb027e1a5c1f38f9d00fd02068038bcf17463fac7ce807f931a19c41e3869304e2040402a808080c708740028bc1179e10c402f8bc7127a22440368bc503120bdc017802b131a0524338806316462c7455c81b90176071c2ae872101261342031c05f178a08740028bc1179e2e8c0178bc7112204047f5867104e21a4c0c189f3084a3e7471d8d63005637ac1648e431c9e396478584ef035a092c1fe82d9200e26344008f61078e3f6c02a8dff0cc613ec1f3813f155a04741078f6901de0a84554809880572e8c4c686710ce6213c59086f3178e188c18f855f02be2abc45b802b054e06c4494402f80be2f140028bc1179e052433885430c2e17dc03f87c915f613840318a7b011604ac1488519005d022e0a482430ce22f1c49e889105ee027c0df809304de019c160807500da10c426685250c8101b622e8bc680c7185c3398bc7063e22cc0af821703560de202fc21d000a2f045e78f0b178a358c2778e3b035a092c73d826900be018c51582f7178e393c02b840f1f3a1a9c475869701160eec35c806d1bd60b247218e59147a3c5444280b9131a2f045e78a2b178e0bdc0a48a91140e29e45c281a70f321a5438a8279064a07441768345044a10d457382190f5a2da43b282c513d60a3205cd0070d72263417b81490d260f1c7ed867104e202e45918ab9145202ec2ae846304de019c7f580768173401c1e380551fd6076a045cbc5108101de4cb81da80db263406184bf12b62232031c05f1ac613bc71d81ad1e1639ec1348bc50d2608745e08bcf078e3f6c1258f610ce228ac1388e4f00ee0eec35c900700c62f1410e8bc1179e358c0458deb00be3e7403b83bb200e1aac35986b9131a19c413882f7100205247b086931cf60f1c7ed84311fd602e429184390f76021402a84f316462ae427c8a2914f6157403683690cf20aec0ac406381a22f041dd9007179e1ae44c68d6309de06b47858269078e15d41258b2100aa37fc7ce8feb1e42082c34e83fd00c503466f582c91fd6390c1fe8e5911d61a5c1f380d1131a1a4c73d8f0b01b2047451e8055098a2c8c05d40d19f3a07b2031c3e700c502e62778e3b035a3c2c134824b05920ff4475869707ce390c08e82151ed203bc5348dff09f5015621c87bb00aa20f40e4408b80be3e7403b83bb200e2f3c35c8feb1ec2358c2778e3b035a3c2c73d826904962f146ff820b07fa23ac34b83e71456393c7218e5916422f0438f821d131a19c41388693000a0f1c7ed83f30862015408e820f1ed203bc51e89b51cca084c5278325047a079c03787bf09bd015630f8523070a10e43dd81c90716015435d89b080ef2f14420406f83be11a202fcbc512be210202bc1490426293c0e8404f80820ed4151404d8a461eec1f54005800a2f3c0808bd080932a445d18a0f141a1244261805f04a5001610e800500ae01340278049179e149c5e28431148202ec03b806f00920874002804d179e149c2188a41178a03b44488ba3131a2c8c0a885ff0116157c24d88650d1a218437b8aff126613642d68333063a0672045c21d000a015c026804f178a01dc349832505ee07a417080b880ef08740028057009a013c5e28049179e149c2188a410ce2052419282f7004e08342658051080e07cc51785a50f3d01be5e785631789013606b8bc5043a001402b8bcf009a3e747b08f0b1ac613bc71d81ad04962f1410e800500ae01245e780771bd60b241fe82d901161a5c1f38e4f00de03b44008ba3200e0f1c7ed8feb1bfe07b406880d881af3c2c6b184ef1c7606b41258bc1178a0874002805700922f3c03b8deb05920ff416c84310a4e290403783f30ce23d840768f75100205244c69007078e3f6c349832505ee07a450d8e4f01161a5c1f386a101762c8c7f58dff004e03441068f150996221406b825d0f7620f415640cb9fb61a8406c878f05a62e8c8038f691efa2b340cc816d041205ac17a8fff1fd6295a05dc2f70e020c4c4a28a2880ef2e8c379855f00ed01be5e28563179d01265e2804901d9013e5e08a9117461c7c48f884f0de6013c0c9404d8142013202fc98d07aa0f22027c98d033e2c841ea4049843a01240028bc10d8222445d18bcf178a2e143388a79140e052434982710ac6126c065885903ae28ec0e48ad906c6280a024cbc5009203b2026c32d00de0a940af867102922e8c17b82e1155e255c0268ba3131a067c3798a0502dd013605c855f0e5e013c02883388093) (ReplayFast.packedGroup 6 0x852025cb4f08aa2c8c424859680932f3c017821f04420132023cf7507e61e3a020c04b179e00bc10f82e1044201042188055000a011c0258bcf005e085c5e3843104462f445588b19200e393c11082e1043e3e747ba8d6309de38ec0d6824b1e162f042b880490b3e26346f582511fd63d845968b2f178a37fc4008e4307fa0fcc06584fb027e396416c8aad0d2e0a841f380e701b21e3c051822701de1eec08c883d052d01563f48bca808300bc5e28221043e2f3c375804080972f14017821f179e08840258bcb0f7622fa025c5751ac613bc71d81ad1e1639ec134824b178a37fc10583fd11d61a5c0258f211326063401782171c9e390c72c8bc704462f447ce8bcf008e3dd40028bc116322ac44c6805b12be1af40be8745200e3fac59780cb147a3c5407780e701ca028c1f2822710da1d5402a86d280b72f1442040559bd620044c3404b978a2f3c017821f044200145e08b19131a0152023c02f000a011c111821700b62f2c5e886e5178e087c5e78ba30cde124402580b680b7085c11082e1043e088c5e787bb178e2f445d18b090a460f72027cbd1023e1752023c047178a257c42040479f3a358c2778e3b035a3c2c73d826904962f146ff820b07fa23ac34b802f042e393c7218e5904462f445e38b85000a08945e08ab11632172c2ea8f611426029450a83e7008e2f2c08e898d0116013c0be87450d223fac59780cb1bd628f440084fb01de2ab47b486d3012621b404f80a2809f2f140278bce808f00bc1118bd1042e2f1c5c28225000a2ac44f18bcf0442087c5e087bb008e14ac2798a99005e0894111800500b62f445588515163205f456489cc80b722fc5e24047979e1af407c402f822e011c0178003178900be2768bd1022e011c4438bc112362e8c5e2811b01722f0427681170252011c08d80a71af62f445d181dd1ec202d45e58189170a066c6b184ef178a37fc10587b902e2127c44383c71fd626347ed8f9d179e17b48038f0b0a2a28cc379873d005e2d946f584290922200409c805b0986160c190861316461efc16c8697023a0f9c10a8f6901de0a843678e4f014228a43ae83631395046e5e2857e816b13b408b8129008e2f3c5e080b5178e049c5e240b5978a2f44443891b174614ac02c80b917a22f140538b85110e2e8c28a802f1466124419287930b0602d43df825f02c20a3c317889b11420d440b488ad02f6239a05cc8f5157a2aec4a481cb092205a41a88910814f2f445d187e307a2214c42a811a808f04a42768bd1000a2ac408b8ba3163202e46b184ef1c7606b412590071e162f045e28dff0416390c1fe82d9008e2f2c79085750b3e186c379898d0e8a2cbc34e8feb0f7e214c6f5880109f604fc5318993031a029c065839700923d8454e8f75178a20047ce8bcf07e61a843c780a3044e03bc1508aad1c9e1a2c056404996322f445d180490f09029e5e2857e81470f1c0534047800a04ac094811701462f3c21884ed17a2224458c8ab117462f1419280590a460e14310839514de240c023412b89da2f4408b80a3178a2f3c094800515622e8c519866f092202dc50488be81472f145e38117000a13b40948bcf14361acc3558bc5179e2f4441f88b7130607d40514129979e1af45e283250d0504965e88a071746154208fcca50ba1029e4bd82f3089206bc4af80a682332f3c29189da81e33d8454e80f0822f2f140de402796421c7c4c686bd12be2a44013888b059904367f583c703b503c67f583c703d9028e5e2831f02a6057c21c883b116e05740fc80a3039e11541bd836906160e742d8840d0cf5020604088da81d71404180824481af1ccc39b81ca81a32f1402c832514de2532042c085039d032e7328e670af61dcc476877e817321544ca8b04813f1b6c322409387e621fa045c3f30d4502262ff8326810324d40cb407f8c0a14da03bc693119a29c202bc36b0ce215b425a84b103660d8402b8693119a072401984550ade05540a3858d0bfa180410186b30b0207f42d140638ce2072421b81950fa500ae1b08693064a1edc46481c905da223c4d684550055017e130824705d9013e35e804e80af0dac0444005800a0502017c899142a1752013cb21131a270444680270c9500ae13082651295009e4ad89b8800b00140b9849c800b00145e280ec800b017c5e2821d000a2f040e2802f004e103c17b8b3b053600ac5918a2908c62c92017cf0b1ac613bc71d81ad1c9e092c5e08bc5043a0014013805f178e2f3c5d182f700ae1a9c16c86731bd60b247218e590c261a5c2078b3b038a20040a48f9d078e3f6c338802f0ce22f04002805f178a009c5e782f70ce605242a185f7149228a4470846304de019c3438040805f401c6ff8feb09f62ab41508f15110a00bc5d181c5178e2f3c53c8101034d00be0158b23157228a4092810d0e0223942ae846304de00bc1b481cf00ce151403b402f8aba10c43388149078e3f6c121892900ce19044cb85190a4a076c4e486430cb900ae5d1898d14b2130c58680490396215c4ad89bd1535009e7ed807f1ec23c2c6b184ef1c7606b41258bc1178a0874002805f005e00ac6f582c907fa0b64721802711b21a5c1f38063179e0204591812c804f018c03f868b178a0a947858d6309de38ec0d6824b17820874002805f005e00ac6f582c907fa0b647218bcf1002)))) (q (q (ReplayFast.packedGroup 6 0x28a2051c00b0f6e20ca019c00b0065028600589fb00671f541b187b68037150c00d842d0065027e15f8356805f2f3c017868d014200040a482f9076e0ed4136809f178a17dc2a180010b5e10b43f840a1814223545e2402f805e2f12050c6bd179d027e3db8286813b027413740998322000204bc21f01e9020e1098a4f0f5100ce01981ce8083202419f80410af2020c024408f91b61bba019c3b70065022e0808bce801300245328a9c810725ec023405d80ba236a026c04d150e04ba040cb2316422932005c00b178901267f583c7009101a60bc817500d203da03bc0d508122544412406f8d260452034c1790e06181a026c2cf0a7900f601e87e50081012652b819900910116790804480930124026829e80cb04bc2ba4001979e04040004063888a08842ef405b86661a1411c4057802e051202ac4ef04162f12027cbc5124e145a026cfff0525012e78b88848093401c0b640418bc2062a01fc3e7031500f62f086a280731b5446b403196662f02015c675159204ea013c0970095007e5d181b4800b1aac075400381322f12000cbd100022e8c5e78bc501da007c0028bd10002224400185cb15622e14332802709fe2cfc1168030803f007c0a08026803f000424f800280032f3c17b8001004e13fc4af8431079e20341734001803e2f140008bd1000a000c503878514562f1a00fc001000625c45e38a2b178900065e780010282009a000c00114562f12000cbc700062f445c2801f004e0bdc5e88ab109fe2f1404c83550072210411287b704621aac359804f13c627b4000835f142a11bc233830d048e00ac0a1818112cd00ae58d82fc803f009c057401b803e006c0aa883680072f440158ba3007a2f140158003000a2f44076889100d22db455887850b8a283c248802712aa2f3c00180050862149c1a382e1100e0b4435586b30ae2186c5918039007e02a40418ae509521964477403f92b22b8a01ecbcf004e2f440158bc5000600142188527148213fc1168031978a25540578571028602640e7402f8ab200f2015cbc50056001401881b501da009c4aa8bd1179e20440178ab116361e1416584c280632f140da802700620d845e74031805600140138bc500622f445588955163607a43498325039201444c6886503ca2f3c338836b00ee15ba01ec15b043e04f2018c60511fe1c2c17b86fb02861a4c01f836b0ce210dc3d9827107821cbc031402b978a00ac4af8840805700ac5e88881178e28ac5e2402b979e009c0158bc5005f038c0de402b979e2f4401e802f00622f145b8802706c2149c55e855f064a25545e080ed058e00ac00681d7075201444a3807711b61e4c49184550fce10ac1e6848709e500f60178bc517822f445b88027118200f45e7875b03ae0d8419286930f6e072457b826705d900c65e88ab1022217d2017cbcf178a009c5e8802f004e2f144aa898d09fe0dac0188056805f02640178b6f156228740a180aa80632f141928bd115622c6c018808f10ca1aac3598968807b24ac5e88b710936173450e88db10460d241408161116a2f1c18f829c80632dbc01e87b2805f0504013c027042e00ba013c027044600ba013c027005e0b840188bcb0aea3c847858041178e066c6b184ef1c9e061c5e28dff04161ee452382d90d3a01546f584fb10022ad40bf8993031a39645e0804d004e2f447ce8bcf170a00bc0928f61023a016c803849f1746029c6bd804901323da4077843105421b3c3c6824f0482092412680bb02ee23a42b28a5480b72f145e788d5076e0ed42654055978200c45e58027178e0134020802f044a2f1402a8bd1170a2e8c4c68b21109e019421188f5157a252438c835101ad01565e28b42809b009c02080031789009e0178223005e085c0188bcb0aea3c8473d8f0b00822f1c0cd8d6309de393c0c382690d3a009c02d895f179e1af44b88f6107ce3e740178225066e3f6c8038bc51bfe082c3dc8a4711d604740268f6901de202c0178041178a358c2778dff04160934120824f00622f2c4c6880102ee026455a84fb1bd62c84218834300dd009e0178217005e01045e28d6309de37fc1058e7b0116401c5e0822500622f2c5e8805b01022f3c4af8bc71f3a3c2c79087b9148e23ac4c985750336393c0c382690d3a01547ed810d10160924127875f05aa20042938099156a13ec6f582eb12561864061802701fa0dc42af845a80ab26345e78a9117a2257c3c0817d1632134c38d823500aa2cbc5bf8391104e0a02045c05b0d7a2f3a040c02f042e2f140188f611cf6358c2778dff04161ee452388eb1e163c844c98bcb0aea01045e3819b1c9e061c134869d07ce0204803805b12be022c5e28031179601045e8808100b6257c017822516de05f45588a1d0f7e02b45e7408b9fb63e74078408180b61af45e740619642159a02dc841178901565488a0f0101012624f8fdb009900c60178217179e01240178c3117a22f1c02a8b8512be010411283370d561acc2958bc500b20b5404c861f05560e54203843902c207d40188bd1178e2e14020802f044a1dd429888050fba2f4411287b7114e22940eb81b70a2900c650b80ff04e607fc03086470392033c185837b073a075c018814f01e50156024802f0d561acc29582d508622f1402c80c90132187c0688a41070a101c33c864704d628fa026cfeb078e) (q (ReplayFast.packedGroup 6 0x34429380a7011619d42af82770dd203742cb802d00020c2401a81a500a201c409a8a8a805b072413680e7018213cc06d80b4805300140a481010066009c031800100be1a4c1848a1b178e029c04586750abe03ac014802700c601e40028149020200cc50d8bc7014e19d4075808b01da03dc2af800100be1a4c184807300020c24013846d00c600140a481010066286c5e380a70cea03ac045855f00be1a4c469802d00b60204080803303ae00c408b8b4a81031edc136841b15ba02cc0608163021e11ca039c2ef12ae1ba422a809b0b2e1bb4039804313ae00b2014c32511ee08dc12b879d00b6263406e85950056180c01487b7160200d40d2890f0cf20262018c98d178e0404019810d06b2000c0eb808116961bb451c8bc70ede059c0c7833b136e14340184063884e04045e7402780020c24013895f0fa1009e0138101179d00b65e580ad025500a60a4800100be11542cb80dd0076001418480e7017e04a437b80b5085605540998177157e243c11e8090804f2f3c000802717960dcc5158bc7000a052418480951796187c0018001006601e4349808d019202ec2af82b700c608843db823f005211041c0812b005a148c35984fd03760ffc04f81310b29018e5e5861f0d26231c17686b300c602b401683850a4600a40dd81e307e902560138a2b178e2f2c0de800106e6187c0018005029200cc3498221019a1edc3dd84410702068403e812880e700041848149016a1cec06280b8804f28ac5e38003131a009a020c09115c1009e03c8149000a00cc0008309012a1f543388041044a03342e8802700e628dc51d890b024a00d455f8b23014900ee0008b230fd600ec22a404f864a041a002c005000203540508bce800b0004184809501aa00d40a48671179e140c4fd88c501d20da4091800b000a09bc0a680bd0f9a002c338814900020c2404a804f038617fc5e2832717b6187426e40d5979e10c2064c03300160322065c021003a032a038c0d5000101ae035807080ab37fc02a412b88e22f3a094c2f90ffd049617c80e8823f000c384411d85f22932026c00b0cad0116026804481fb002c20540f3931a2c8407e40f181e203cc49a410d80060434384411b9bfe01e4313400b8016000208cc00b0001045e5e888990e1d00ce0198bd0814f029c5e8400380062f42012c02517a1023e0478bd08147028c5e8401f803e2f42036c06d17a102de05b8bd0822b15c45e840cd819a2f42088c83f17a104363628bd081ff236c5e840fd87922f4207cc64b17a103de55d8bd081eb2da45e840f391262f42078c89517a103be5588bd081db2af45e84007979e09b400340eb8002002c11089f081cf0d7423940e58ce223a2071c101179d035e5e3893d0ede18b206ac42b0b2e03143ff40b58dee070201dc03b10d101ee005840b08a901be1dc8bd080c31b6c178405d92ee2f42018ca9b006100ce5e28bcf0002283c0308253157a01bc02e800100160be44678ab104a6017c0eb80950a0619c403d85c300661612037c1d7179e01bc11080d080c303545e2806112be00042768c9f016a022404e40d5978a2f1c10b857e81a3021c4474061800217ea02ac29907fa1a9c02a82510426293c0308d64819f20045e240cb8abe11542d940c9816a0d4c2e940bb84ea02ec137407180e2242c13a80bb8cea08942e84031806226ca04fc6b30d5612f42c0877b0cf219a404f40b9839a074c2da40b597a2089410b849b00062f1a057c84f013902b6108826c805b00b45e740a79122000c2e8409d85f20d5204bc7bb14ed024654884ae81172f4400186d881030be4040408997a2000c2e4407b8ce2157c129834d043501e60058000809f024404e402f97960e1410886d080070004017800300160be404a80970ce22f2c5e782710f7501062818bce805f00040018bcb00f62f3a014c7bb179d009e0108023003a19c43cf40259bfe2c844c68055009e35946bd8639081e094c38f8263081e2232001cbc50002000c0128bcf0862140c04a82f90292161c1e580a10aba00d40e140258052000c58d8ab1005e022c6458025178a007a012c4c305961bba001c003000200945e28820804b000c219800100161edc3ea400380062f14014802f0116322c00f8001179e002c59087d5044219c404a83b30a0610c401383b31692130c43288511096236c46880a1004a1df2013c079004e1cbc0198316804f002c17c81410ac2140c3388095029200d431b80e901862a444858a3b0082009a03cc0050862140c00581490ce20be404a826f0352231405082bb0e0e12c401a8025038602245374073800219c417c86f70ffe1cec4148035006501062af85cc805300a4020405f807607dc0e040418002002c3ea4029979e00042818001043e2f3c5e280a7005213a413688208053029c16a8bcf0d561acc1108b85178a1a34014801d004600841be8041179e149a020c4f3121a1da4215898900f200942034029814e0b8416a8bcf170a022c0178bc5003e1a342938e7b00020be42798575008205f43df84dd00520be40468a1f00e60e0c3e280e88053073c37f803b0052017c07440418002002c71d8deb11fa092c10b8e4f04761a9c0b888eb05be2f3c110821f0f7607ac790880d1e163e740208a3d04a21db2055c72f0859029e5e78431016501067ed89931eea0102052c0010066) (ReplayFast.packedGroup 6 0x157c33a85c300461654591898d0c462072001c001000e0c940058001000e2f1c019801f00c6051c001809d044a01a402b86750b860d32005caa500a207cc1de4009803e2f2c0038033178e000c30f800900d22072004c00900020272004c007178e00cc5e5806b0abe187c40e4007800200140038bcb00122f1419280590016004c00686930636040c55b8bce801b00045e3803312be018c00e8bcb0052187c349837b1642031c1fb83b3082209ec3b28043179e000417c803509c6037a005cbcf00162f140038bcb0a560e84181400b80022f140038295179500260008007179600140198bc70006002c00783b3091a265403d851b179e002402b850b0cea00e4006807900d6157c008832b06320ca416b87bd009a014c0a480710b2a29d42ff816105862f6a008c0071796002c007800907660004029825a801b001c5e58bcf00160024006400f978e003c59080111789004e2958bce8023000401f8614801f00045e38bc50c2a0064007803e801300245e7400f978a0c940088007179601640058079109e2f3c00486230a561eec0638084801b00041d5814a8013005c220800880170034009801500362f3a004c097179d001e5e2800500662f1c032895f00c6009c0008bc7000a01944af800700062c8401880af044a00246b288c300590026000800f00ca257c0028031015e2f1c0018033044a017c03480071e16046c0058e3b1c9e015416c804f1cf623ac34b8dff004a0a2c0318fdb0aea033c01d899b01f601dc417803713ce254c36982cf005600f40044037800e00140188b21131a218c3b24027807e009a004c0011e160b3c590895f064a012c0238bcf006e095c0228009039e0b4c21680490942018413e886c808f257c02382d300923e744bd403b807621445e38003006601740368b21131a1dbc03e88630ec901f65e3800313d227ac146862d038e2a8c2ee40318002001c785800f0236002c71d80051c9e015416c804f1cf623ac34b8bc7006601944af8063004a1db4590828b1fb62634192800300fa2a3c3118b2f00fe28f40188225037900c602f8675029204845e780371f3a03640188579009225ec04981a306e601640898aa501ce08ba03fcbc71cca399c476807e809f003c0278bc680ff2f1c2bd84c9010501960078bc7009e1854000403780020be45058a3b0ac20f0a008c00105f2087c177400780022f3c01b869300022f3c2838007074a006a007c001001e2f3c5e281d5002e004200dc0010f6e03440e4401180021af4293816504da1e8437c87b715a5003e00d8bc5179e0004008800f001a0edc4f280d30911006e5e7801b00a22f1200dcbc50002149c35e800f001a0c9408187a50df2122c00d4033800a0524019403f807e00a2027c03f0041012e0278000801301940258009012500860178020807f00bc01f402d805e00b203ec02f01e501ee01780f080f300bc2134033805e00ca03ac02f014d0176017805c800700bc0014025805e0092039c02f011d01c601780a2809300bc024401f805e007a037c02f022901b6017821880d700bc08f4069805e0332033c02f0221018e017878480bf00bc3d5405b805e03e202bc02f11f10106017806e807700bc07a403992fa00be0808bce805738ec19f80690071008e427802e804300a442780210f7e03ca010c021003200ec22a855f00b60dbc0108023003200ec22a855f029200a4213800502aa057c0e78bc700fe0d64061803300561742011c01900761154010855f029200a44278427004603843df836f02aa0392011c0190076115401080ed0abe0524014884f0b2616541b886750cd219b402b80ed0abe0004184884f179e006400281d9010e2d2c23a890901e62c8438b87bf008214a43b28109152627bc0858aff069e17cc5ed80230d0a061202bc0f30f7e015c02d836f000a057c0ad8bc703920d640eb80ff11f1016e3468003128216da02bc35d017e01f40e7403b8052213c07987bf0241008601484270de5006607180010032089402d401980022f3c00c80a9020a225c00582d700c5006601d898d0002109c0028057178e000c24d82ff01da03dc0108019001602340a48033017601ac15e80d700ba124412a86950805015e07e80008077000407e800100e2089408c808d179e2f1c001842717960064010805f02920c2405d82bd00ea019c291838500da046400c802100be109c000808d02920c245e3800301760af45e58071044a2f3c01d855f00e624f406b863100ba05840eb805704d901ce0008071179e2f2c29182d7122901b6255806d05ae2452036cbc7127a01b202fc1490066001201dc001011a001424d868d00062f1c01d867514fa145402f40718016018e000808d0dd219c202fc75b1505016e24c835911722f1a01fc005084e03bc4be8088807b0cfc01e403b82920c244ea86e8806b2f2c0468087040e073a018c03f0fca07ba017c029178900b65128a3b0ba100a65e780290d7a009c16d82e10292018c000805f005a00bc03c800502920404019802700c6000402f86930612029c04586750abe03dc07680eb12ae1ba401d809b0dda124449a8b4b0c46075c40e81c901ce04a2017cbc702ae1a2c0af807b0162032c00081490156196c0178453023900b601486b30d56009c16d82e100f200140a481010066018c000805f0d260c2412b879d0afe))) (q (ReplayFast.packedGroup 2 0x57c001401990a6002200bc00d001600240378006802b006400440138d16000a008c3090001003e0048005001601e40208072801b2f14000800310722f3a005c00700122f140108bcf0006000441c8bc48013000c5158bc4800f2f2c5e28127000700145e2800700662f1c004801f00c6051c001806b00ea) (q (ReplayFast.packedGroup 1 0x25fc0004003803a004c0018bc4800f00340058009000e00bc05b4015802a115200ec00d0012019c005400580b6001200dc8550011004e00985b08007) (ReplayFast.packedGroup 0 0x41c380050006006c0034003801e00640034001800600545e28011002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x840040020000000400000000000000000a000a000000820240084000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x840040020000000400000000000000000a000a000000820240084000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x840040020000000400000000000000000a000a000000820240084000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 31, 42, 45, 53, 59, 85, 87, 101, 103, 174, 205, 218, 230, 235] 0x840040020000000400000000000000000a000a000000820240084000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
