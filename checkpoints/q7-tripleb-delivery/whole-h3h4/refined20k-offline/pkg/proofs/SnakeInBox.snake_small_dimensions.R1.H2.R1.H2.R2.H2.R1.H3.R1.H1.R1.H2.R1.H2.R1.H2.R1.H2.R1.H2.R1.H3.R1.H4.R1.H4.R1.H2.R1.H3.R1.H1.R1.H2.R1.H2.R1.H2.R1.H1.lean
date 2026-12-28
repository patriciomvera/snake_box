import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17aeee2a4)) (leaf 0x1ea2d452835)) (.fork (leaf 0xee17c2c857) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x14224447889) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ba3446684d)) (.fork (leaf 0xf61bc3582b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x107145) (leaf 0x1e634c59873)) (.fork (leaf 0x15629c51883) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x2023045e8b1)) (.fork (leaf 0xc21742d855) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1ba2744d81d) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x104a07) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x6704e)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xb215c2a819) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13225c4a889) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1de33c4784f)) (.fork (leaf 0x1e61ec3b873) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1762bc568ab) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x10d1c7)) (.fork (leaf 0x1be17c2b81f) (leaf 0xcd593242))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1d239464869)) (.fork (leaf 0x17e27c4781f) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x15a2444688b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x4207c0e81b)) (.fork (leaf 0x1622bc56831) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 57 7 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x188f0a2ac)) (leaf 0x1722d454839)) (.fork (leaf 0xee17c2b817) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3b83f0700dd1b43506605c)) (.fork (leaf 0x13a2644a893) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1a233c6388f)) (.fork (leaf 0xfe1bc35867) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ba1742a81d) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x13224444809) (leaf 0x12e82c))) (.fork (.fork (leaf 0xc214427849) (leaf 0x15222414809)) (.fork (leaf 0x17e2bc5388f) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17a2b44e83d)) (.fork (leaf 0x108159) (leaf 0xb5563234))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1b62744d88b) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e234467851)) (.fork (leaf 0xee1cc33857) (leaf 0x12a824))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x2023f47c881)) (.fork (leaf 0x1da2b45588d) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1b6334658c3)) (.fork (leaf 0xee19c31827) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1e23bc738af)) (.fork (leaf 0x1c22844f899) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1f23646a899)) (.fork (leaf 0x19e2444788b) (leaf 0x131832))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x720dc1a833)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 61 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 110 [109, 112, 106, 102, 126, 46] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(bitC h 43 0 3 (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 128 [126, 124, 64] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x181efc2a8)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xbe15c29817) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1c23746689d)) (.fork (leaf 0x340580a012223846010) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1da1b43584d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ba1742d81d) (leaf 0x11e88c))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ee39c638a7)) (.fork (leaf 0x13a2544681d) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ba354698c5)) (.fork (leaf 0x20220438841) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622bc5582f) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1b21e42c857) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ce394718a3)) (.fork (leaf 0x13e2744d893) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x108121) (leaf 0x1a233c668c9)) (.fork (leaf 0xfa1d42a835) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x110a1f)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1b234464889)) (.fork (leaf 0xd619c31843) (leaf 0xd159b244))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1da3946686d)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1b235c64859)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe615429813) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e22c457831) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 59 7 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 3 (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2b7)) (leaf 0x17e2ec598ab)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13e2644b893) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1be33c6584f)) (.fork (leaf 0xde19c2782f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1d22a453889) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ce33c648c7)) (.fork (leaf 0xc217c2b81f) (leaf 0x120890))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1e23a473869)) (.fork (leaf 0x1be2fc5089f) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x15623445883) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc214426849) (leaf 0xde13c1780f)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xf617c2d81b) (leaf 0xb956b236))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1b62ec4d893) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ae35469893)) (.fork (leaf 0x1021e43a869) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x85)) (.fork (leaf 0x1da2c45688d) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1da374668cb)) (.fork (leaf 0xe21a433829) (leaf 0x124898))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023c4778ed)) (.fork (leaf 0x1822844e891) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1b634c6585b)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x106e0640a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xda1ac2684b)) (.fork (leaf 0x1762dc598a3) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(start h 3 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17e6f52a6)) (leaf 0x17e2dc59837)) (.fork (leaf 0xb215c23817) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1a224446889) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ba3346284d)) (.fork (leaf 0xe21b43582d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xce12423843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1a631c61883)) (.fork (leaf 0xba16c2a81d) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1d239c53867)) (.fork (leaf 0x17a2844e88d) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e636c698c3)) (.fork (leaf 0x2022043f841) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x2102202402803004)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1822f45d89d)) (.fork (leaf 0x1b21842c857) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x2023846f8d1)) (.fork (leaf 0x1b22644a889) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1762b45582b) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d232463889)) (.fork (leaf 0x1021842e859) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b235c6a859)) (.fork (leaf 0x19a2b44688b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1422741081d)) (.fork (leaf 0x1822c457891) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 58 7 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x18c7112ae)) (leaf 0x10e1b9)) (.fork (leaf 0x1ae15c23817) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1c237c6d89f)) (.fork (leaf 0x16a2744c895) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1de3446788f)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12789e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x10e1c5)) (.fork (leaf 0xc217c2d857) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1d239c728c9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x19226444809) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x13a2340e80d)) (.fork (leaf 0x1de2fc5782f) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x11b806))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1b627c4d893) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e234466851)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xed5d33a4))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2023e460881)) (.fork (leaf 0x1622b45288d) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3943a86d0ce19832c4504a)) (.fork (leaf 0x1ce1dc33847) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1de39c678af)) (.fork (leaf 0x14227c48821) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ba36c6985b)) (.fork (leaf 0x15e27c4788b) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb215422815) (leaf 0xba15426845)) (.fork (leaf 0x1762d459893) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 62 7 (by decide))⟩,(bitC h 27 1 0 (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 17 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 101 [102, 103, 109, 117, 69, 37] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x185703604)) (leaf 0x1722dc4c839)) (.fork (leaf 0x1ae15c29847) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1a625c49883) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21bc35867) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x10f1a5) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ca31461845)) (.fork (leaf 0xfa1742a84d) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ba2744681d) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1aa34c4a855)) (.fork (leaf 0x18622c41803) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x14620c11803)) (.fork (leaf 0x17e2c45782f) (leaf 0x15b6af55c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xf21642a849) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1e639c718c3)) (.fork (leaf 0x13e2744d81b) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1a233c66851)) (.fork (leaf 0x108175) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622b45582d) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x19e334658c3)) (.fork (leaf 0x1ce1a433863) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0x1822844f89d) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1c23646a899)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xda1ac1682b)) (.fork (leaf 0x1622b448831) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(prev h 60 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x2bf)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1be36c6789f)) (.fork (leaf 0x16e27c4b893) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x19e31c4784f)) (.fork (leaf 0x1021c428831) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d22c454889) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ce35c638c3)) (.fork (leaf 0xbe16c2781f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1d239c54869)) (.fork (leaf 0x1be2fc4f897) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1be35c69857)) (.fork (leaf 0x19626c45883) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1622bc568a9) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1b616c2981b) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1d239c718c7)) (.fork (leaf 0x17a2744d895) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b635469853)) (.fork (leaf 0xfa1ec3986b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x5602c)) (.fork (leaf 0x1da2b45282d) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x19a32c4684d)) (.fork (leaf 0xf61bc3686b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1c22844e821) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c23746d8cd)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb215c2a853)) (.fork (leaf 0x1e62dc59893) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(start h 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1538f6)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x1ae17c2c857) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x14224446889) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1da3446684d)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x19631461883)) (.fork (leaf 0xba16c2a84d) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee3a473867)) (.fork (leaf 0x1ba2844e895) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021fc3d86f) (leaf 0x12c828))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x7506a)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1822f45d8b5)) (.fork (leaf 0xc21642b849) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1722644b889) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1e61ec39833) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1762b4558a3) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1a232463889)) (.fork (leaf 0x1021842f85d) (leaf 0xce595242))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f23646b8d5)) (.fork (leaf 0x15a2744688b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1e22c4578a9) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 58 1 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1578fe)) (leaf 0x1722d44c839)) (.fork (leaf 0x1ae17c2b817) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1aa2744a893) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1be3446788f)) (.fork (leaf 0xde1ac3382f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ca35462845)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x19224444809) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1de2fc5788f) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1b61742d853) (leaf 0xb6565234))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1762744d81b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1a233464851)) (.fork (leaf 0xfe1dc2b837) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x2023e478881)) (.fork (leaf 0x1da2b45582d) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b633c658c3)) (.fork (leaf 0xce18c23827) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1822844f891) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1b23544c859)) (.fork (leaf 0x19e27c4888f) (leaf 0x105603262))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1722dc1c837)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x184f022aa)) (leaf 0x1722dc5a839)) (.fork (leaf 0xee15c29847) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ba3546689d)) (.fork (leaf 0x1a625449883) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ca2b452825) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ca334628c3)) (.fork (leaf 0xc21742a81d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee39c53867)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1aa34c62895)) (.fork (leaf 0x12622c41803) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11620c05803)) (.fork (leaf 0x1622bc5382f) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xc21642a849) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1e6394718c3)) (.fork (leaf 0x17627c4e89b) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e2344678cd)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1622b4558a5) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1d236464889)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x14227c4e899) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1b235c4c859)) (.fork (leaf 0x19a2744680d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xee19c1b827)) (.fork (leaf 0x1622b454831) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 60 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x2bb)) (leaf 0x1762cc5589b)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16e27c4c897) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1de33c6584f)) (.fork (leaf 0x1021c436851) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1722a452889) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ae33c638c3)) (.fork (leaf 0xfe17c2d857) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ee3646b897)) (.fork (leaf 0x15623c45883) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x13a2540e815)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xf616c2981b) (leaf 0xba56d236))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1422744d895) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1021e42c839) (leaf 0x12b826))) (.fork (.fork (leaf 0xde14427847) (leaf 0x87)) (.fork (leaf 0x17a2b45288d) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da3346588d)) (.fork (leaf 0x2d03a03c0700d219832048) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023c4748b1)) (.fork (leaf 0x14227448821) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19e27c4780f) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(start h 5 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(low h 52 [51, 50, 56, 60, 36, 116] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1548f8)) (leaf 0x17e2dc4b837)) (.fork (leaf 0x1ae1dc2c857) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1a228448889) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1da3344684d)) (.fork (leaf 0xfa1b43582d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ba1742d84d) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x17a2844e81d) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b235469895)) (.fork (leaf 0x2022043c841) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x2402803004003004)) (.fork (leaf 0x1622bc558a7) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1b21642b849) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e639c728e3)) (.fork (leaf 0x1b22844c889) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1ea1d439835) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762bc5588b) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b232462889)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x122894))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1c23646b859)) (.fork (leaf 0x19a2744888d) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb615429813) (leaf 0x7a0d416825)) (.fork (leaf 0x1e22c457891) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x2b3)) (leaf 0x17a2ec598ab)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x19e32c6388f)) (.fork (leaf 0x1de1bc3584f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x15229c52889) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ae324638c3)) (.fork (leaf 0xc217c2d81f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1d239c72869)) (.fork (leaf 0x17e2844f897) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1b235c69857)) (.fork (leaf 0x11e23445883) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xf617c2d853) (leaf 0xb8569236))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1b627c4d88b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021e43b869) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x20238460881)) (.fork (leaf 0x17a2c45688d) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1a23346584d)) (.fork (leaf 0x1ce19c23827) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1de39c5786f)) (.fork (leaf 0x1c22844e899) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1be36c6985b)) (.fork (leaf 0x13e23c4580f) (leaf 0x106605408))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xde19c27847)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(start h 1 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1568fc)) (leaf 0x1822e45a899)) (.fork (leaf 0x1ae15c29817) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fa3746689d)) (.fork (leaf 0x1a62cc49883) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1a233c6584f)) (.fork (leaf 0xe21bc3582f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x107147) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ba1742a84d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x18624c41803) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x12222408809)) (.fork (leaf 0x15e2ac5382f) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17a2d45689d)) (.fork (leaf 0xf21642a819) (leaf 0xb4561234))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1d2394718c5)) (.fork (leaf 0x1b62744d893) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c234467891)) (.fork (leaf 0xf21dc33837) (leaf 0xeadce252))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1da2b4558a5) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x19e3346588b)) (.fork (leaf 0x1ce1dc34867) (leaf 0x123896))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1121ed)) (.fork (leaf 0x14227c4e821) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1f23646a8c9)) (.fork (leaf 0x13e2444788b) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1622b41882d)) (.fork (leaf 0x3603c0600b11582a048030) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 88 [86, 84, 96, 72, 120, 24] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xb215c2a849) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1de37c6784f)) (.fork (leaf 0x1e61dc3a873) (leaf 0x128820))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ce33c63847)) (.fork (leaf 0xbe15c2781f) (leaf 0x121812))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1e23a472869)) (.fork (leaf 0x1be27c4b81f) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1ae34c4b857)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x13e25c0f817)) (.fork (leaf 0x1622bc56891) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x2023045f8b9)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1de3a4738c7)) (.fork (leaf 0x13a26c4a81d) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1e635469893)) (.fork (leaf 0xfe1ec3585b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x5d03a)) (.fork (leaf 0x1da2f45682d) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1a23346284d)) (.fork (leaf 0xf61b43582b) (leaf 0x12581a))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1ee3cc69873)) (.fork (leaf 0x15629451883) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x11018f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x20238440861)) (.fork (leaf 0x1e62ec59893) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x153876)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xbe1642b817) (leaf 0x2023e440879))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1a224447889) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1da3446688d)) (.fork (leaf 0xf61ac3182b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x109145) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1c62ac51883) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xc21742d81d) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x17a2844e895) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b635c69893)) (.fork (leaf 0x1021f43d875) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x6a054)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1b21642b855) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1422644b889) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e61dc39863) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x112a23)) (.fork (leaf 0x15e2b45588b) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x19231c62889)) (.fork (leaf 0x10aa13) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1d239454869)) (.fork (leaf 0x1be27c4781f) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19a2444688b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xae15429843) (leaf 0xba16c0e81b)) (.fork (leaf 0x1822c4578a9) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 58 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x15787e)) (leaf 0x1f22e45a899)) (.fork (leaf 0x1ae1dc2f857) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x10e1dd)) (.fork (leaf 0x16a2744a893) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1de37c688cf)) (.fork (leaf 0xde1ac3384f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ca33462845)) (.fork (leaf 0xfa1742681d) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x15224444809) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xe214427849) (leaf 0x19222424809)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xf617c2e85b) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1a233c48851)) (.fork (leaf 0xee1cc2b837) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x2023f470881)) (.fork (leaf 0x15a2ac4682d) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1b63346588b)) (.fork (leaf 0x1ce1dc33863) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1e23bc678af)) (.fork (leaf 0x14227c4c821) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1f23646a859)) (.fork (leaf 0x15e27c4888f) (leaf 0x1318b2))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1722d41c835)) (.fork (leaf 0x16e2d4598a3) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1558fa)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1ae17c2b853) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x16625449883) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1da1b42682d) (leaf 0x12681c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1aa334628c3)) (.fork (leaf 0xc21742a84d) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ee39c63867)) (.fork (leaf 0x17a2744a81d) (leaf 0x126645488)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba35469855)) (.fork (leaf 0x20220430841) (leaf 0x12d82a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17e2c4578a7) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1b21642b819) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ce39471863)) (.fork (leaf 0x13e2744d88b) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c2344678cd)) (.fork (leaf 0x1ea1d42a835) (leaf 0x129822))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023f47a8dd)) (.fork (leaf 0x10f1ab) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1d234464889)) (.fork (leaf 0xd619c31823) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1da3945686d)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1f23646b859)) (.fork (leaf 0x15a2744680d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xde19c17827)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x2b9)) (leaf 0x17e2ec5989b)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ae2644b893) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1de33c6588f)) (.fork (leaf 0x108a0f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1622a452889) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ce35c648c7)) (.fork (leaf 0xbe16c2b84f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1f23a4738c9)) (.fork (leaf 0x17e2844f81f) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1be3646b857)) (.fork (leaf 0x19623445883) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xe214426849) (leaf 0x7a0d40e815)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021e43a859) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7)) (.fork (leaf 0x1da2c45682d) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ba3346584d)) (.fork (leaf 0xf21a433829) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023c4768d1)) (.fork (leaf 0x1c22844e891) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1b634c4d85b)) (.fork (leaf 0x15e27c4780f) (leaf 0x107607262))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xde1ac2784b)) (.fork (leaf 0x1762dc59893) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(start h 4 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x154878)) (leaf 0x17e2dc53837)) (.fork (leaf 0x1ae1642b847) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1fa3746d89d)) (.fork (leaf 0x16228448889) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1da3746684d)) (.fork (leaf 0xfa1b43584d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1a632c61883)) (.fork (leaf 0xba16c2681d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1422744681d) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e636c69893)) (.fork (leaf 0x2022043e841) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x610a212422843084)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xf21642b849) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1722844c889) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xea1cc2a835) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1762bc558a3) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1a232462889)) (.fork (leaf 0x1021842c851) (leaf 0x122814))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1c23646b8c9)) (.fork (leaf 0x15a2744888d) (leaf 0x130830))) (.fork (.fork (leaf 0xb615429843) (leaf 0x14227c1081f)) (.fork (leaf 0x1822c457831) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 59 0 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x18ff1862e)) (leaf 0x17e2f45d8b3)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1aa2744c895) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1a233c4784f)) (.fork (leaf 0xde1ac2782f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x19e324638c3)) (.fork (leaf 0xc217c2d84f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1d239c728a9)) (.fork (leaf 0x14227c4d897) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1b235c69897)) (.fork (leaf 0x1922a444809) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe214427811) (leaf 0xda1341680d)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1b61742d81b) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ea394628a5)) (.fork (leaf 0x17627c4d88b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1a233448851)) (.fork (leaf 0x106a0b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023c470881)) (.fork (leaf 0x1622b45282d) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x10d1cb)) (.fork (leaf 0x1ce1dc33827) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1de39c6786f)) (.fork (leaf 0x1822844e899) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ba36c6585b)) (.fork (leaf 0x19e27c4788b) (leaf 0x106605262))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xbe15c27847)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(prev h 63 7 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x15687c)) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1ae1dc2b853) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1a626c49883) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe21bc3584f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1111a5) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1aa334648c5)) (.fork (leaf 0xba1542681d) (leaf 0xc4581300))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1aa3144a855)) (.fork (leaf 0x14624c41803) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x18620c21803)) (.fork (leaf 0x15e2ac5388f) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1822f45689d)) (.fork (leaf 0x1b21642a849) (leaf 0x11a804))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1e639c718a3)) (.fork (leaf 0x1762744d893) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1a233c64851)) (.fork (leaf 0xf21dc33857) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x2023fc7b8df)) (.fork (leaf 0x15a2ac5288d) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1b633c668cb)) (.fork (leaf 0x1ce1bc34867) (leaf 0x123816))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x10e1ed)) (.fork (leaf 0x1c22844f89d) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1c23646a859)) (.fork (leaf 0x10e18d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xde1ac1782b)) (.fork (leaf 0x1e22c456831) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x63e)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xc21642b855) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1de37c6788f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1d22e454889) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ce35c678c7)) (.fork (leaf 0xfe17c2b84f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x17e27c4b81f) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ae34c63857)) (.fork (leaf 0x1962ac45883) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xe214426811) (leaf 0xbe15c0f817)) (.fork (leaf 0x1822c4578ad) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1ba2744d895) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1ec3585b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x5702e)) (.fork (leaf 0x1da2f45688d) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1da344668c5)) (.fork (leaf 0xf61b435863) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x14e29451883) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1c23746d89d)) (.fork (leaf 0x10d18f) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1b235c2c857)) (.fork (leaf 0x1e62ec598a3) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(finish h)⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17def42a6)) (leaf 0x1722dc53837)) (.fork (leaf 0xee1642b847) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1ba36c6689d)) (.fork (leaf 0x16224446889) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1a23344684d)) (.fork (leaf 0xe21b43584d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xae12423843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1a631461883)) (.fork (leaf 0xfa1742d855) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1d239c638a7)) (.fork (leaf 0x1422744a81d) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e635c69893)) (.fork (leaf 0x1021fc3d85f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x79072)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1822f45d8ad)) (.fork (leaf 0xc21642b819) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x2023846f8d9)) (.fork (leaf 0x1422644a889) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e61cc31833) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1762b45588b) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b232463889)) (.fork (leaf 0x1021842f821) (leaf 0xced96242))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1b235c6a899)) (.fork (leaf 0x19a2744688b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xae15429813) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1622bc54831) (leaf 0x14d8ea)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 58 6 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x18bf102ae)) (leaf 0x3703e0600b916c2a04c038)) (.fork (leaf 0x1ae1dc2b847) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1aa2d44a893) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be3446784f)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12781e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x10815d) (leaf 0xc758723e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f23a4738e5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x15226444809) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xc214427811) (leaf 0xba1340e80d)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1822fc5d89f)) (.fork (leaf 0xf61742d81b) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1d2394628a5)) (.fork (leaf 0x17627c4d893) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1c234466851)) (.fork (leaf 0xee19c2b837) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x2023e470881)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1b633c6588b)) (.fork (leaf 0x1ce19c31847) (leaf 0xd55a3344))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1c22844f891) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1be3746d85b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x105e04262))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x20230440841)) (.fork (leaf 0x1762d4598a3) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 62 6 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 45 [46, 61, 13] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1857032aa)) (leaf 0x1722dc54839)) (.fork (leaf 0xae14c23817) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ba3546685d)) (.fork (leaf 0x16625c49883) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x10616d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ca354628c3)) (.fork (leaf 0xc21742681d) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x17a2744681d) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1aa34c62855)) (.fork (leaf 0x14622c41803) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x12620c09803)) (.fork (leaf 0x1de2fc588af) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17a2ec5683d)) (.fork (leaf 0xc21642a819) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1e6394718a3)) (.fork (leaf 0x1b627c4e89b) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1a233c66891)) (.fork (leaf 0x103175) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xda14426845) (leaf 0x2023f4768bd)) (.fork (leaf 0x1da2c4568ab) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x10a163) (leaf 0xd259d338))) (.fork (.fork (leaf 0x10413f) (leaf 0x1da3345686d)) (.fork (leaf 0x14227c4e891) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19a2b44680d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x620bc1682b)) (.fork (leaf 0x1822c456831) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 60 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(bitC h 57 0 1 (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x2bd)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1be33c6384f)) (.fork (leaf 0x1021c434851) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1d22a452889) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ce33c638c3)) (.fork (leaf 0xbe16c2b81f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1d239c64869)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1ee3646b857)) (.fork (leaf 0x19623c45883) (leaf 0x12f82e))) (.fork (.fork (leaf 0xc214426811) (leaf 0xea1541a815)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1b61ec2d853) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ba2844e89b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b635469893)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x4f01e)) (.fork (leaf 0x17a2b45282d) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1da3346584d)) (.fork (leaf 0x107169) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1822844e821) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c23746d8d5)) (.fork (leaf 0x19e2bc4780f) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(start h 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1816fb2a8)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1ae1642b817) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1c23746a89d)) (.fork (leaf 0x1a22c448889) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xda1ac2682d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x19a324628c3)) (.fork (leaf 0xfa1742d81d) (leaf 0x11e80c))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee3bc73867)) (.fork (leaf 0x17a2744a88d) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b235469855)) (.fork (leaf 0x20220438861) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x640a813024043084)) (.fork (leaf 0x1de2c4578ab) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xf21642b819) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ce394718c3)) (.fork (leaf 0x1b22e44c889) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf21d42a835) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x10ea1b)) (.fork (leaf 0x1762bc5582b) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1d232462889)) (.fork (leaf 0xe61ac33863) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1da394668ad)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19a2b44888d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x15a29416825)) (.fork (leaf 0x1622bc48831) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 59 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x2b5)) (leaf 0x17a2ec5989b)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1c237c6789f)) (.fork (leaf 0x1aa2744a815) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x19e32c6384f)) (.fork (leaf 0x1de1bc3582f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1622a453889) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ce324638c3)) (.fork (leaf 0xc217c2b84f) (leaf 0x120810))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1e23a4738c9)) (.fork (leaf 0x17e2844f88f) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1be3646b8c7)) (.fork (leaf 0x13623445883) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1b617c2d853) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021e43b839) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x5)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x19a32c6284d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x124818))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1422744c821) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1be36c6585b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xee19c2b847)) (.fork (leaf 0x1e62d459893) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(start h 2 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1887092ac)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xbe15c23817) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ba3344e85d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1be344678c7)) (.fork (leaf 0xe21bc3384f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ca354648c5)) (.fork (leaf 0xfa1742a81d) (leaf 0x11f80e))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x18628c41803) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1322240c809)) (.fork (leaf 0x1de2bc5582f) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fa2f45689d)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1762744d88b) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1c234467851)) (.fork (leaf 0xf21dc2b837) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15a2ac5282d) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x19e3346584b)) (.fork (leaf 0x1ce1bc33863) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1822844f899) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1b235464859)) (.fork (leaf 0x15e2444788b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1622bc1882f)) (.fork (leaf 0x1101b1) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 61 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xf21642b855) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1be33c4784f)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1288a0))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15e2b4558a3) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1be17c2b84f) (leaf 0x121892))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1f23a472869)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1be35c63857)) (.fork (leaf 0x13a2444688b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xee15c1b817)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x2023045f8a1)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1de3a473867)) (.fork (leaf 0x17a2744d81d) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1b635c698c3)) (.fork (leaf 0xf61cc3585b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x6604c)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1da374688cd)) (.fork (leaf 0xf61bc35863) (leaf 0x12589a))) (.fork (.fork (leaf 0x105145) (leaf 0x1e638c698b3)) (.fork (leaf 0x16629451883) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x12223c46889) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xf61cc35863)) (.fork (leaf 0x1ea2f45a835) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x291425f8b8085bf0b7c36642e393120b4216fcc0f0d9d0b7659a887516bd0b6e54c8c4d15390b665c0852b071d0b5e3f3870485ab2dfc4888c41121d05f6805817d20190b4e3948a96859717c416542d18ffa1fec0a742c1930e0b02165c86f0caa1b1a162c7f90fee053a151cb7d10a61d0415142c1930a053a15ec95312aa2e4a159cb81128a31044a142a9878211fa151c7f5107d0a86437883a853f26240a7429d97020a6c5f6838c85370e445c042998fea2e1a13dc17d0aed09e62a48b8684ef0ce4199814684b70d1412d427582de0a1a139c7250f5509c6220843d02a109a61348b91043207e43d6426983fa087c3d64267887e157c218426596162e1a131ca5914b6053a12fc95712a2054a12ecb39170d096e19e814684b31c9452d870484af1ed461287ae84ab049c0948150848f2aa45384245850e2f54141424392922e02120c3cd0796051a11fc397073a054211dd02b2075067e0cf8e808473067c73f4237833e39f2118c19f1cf508b60cf8e78830b06146c8422b830a363a114c1851b19083e0c28d8a841b06146c4418b8316360a104c18b1afd08160c58d7c8407062c6bd4201831635e20c7c18f1abd07ce0c78d5c83e3063c6ad41ef831e35620f6c18f1aad07ae0058d4e83d3069c67c41e5834e33da0f0c1a719e9077e0d38cf283bb03ac66941938326330a0edc193198106560ca8cb4835706546594189994a06ac0c48c9683b306ac64941d796ea22fa0eacb710e2d074e5b885d883a32ce445d8a96839b2ce458141bd87ae051a0ddcb810a4606e618b8388836b1b943738b928367227455488d683633a6474d81af917a0c645c0419f9cea000473b402d96fe0da401683708323332c666809b81362e0a0c7cd5302b235520c5cd751aee1caa0c3cd61179e358a0c2cd8502d2361a0c1c66516f903ee69f8d3d1792344a076cd2701f5002e0058d391a4e0604005818d034e34e40768ce919f2342c00581a701d634e40768d3b1a3e34846898d0719ee06bc672418199fa2f1c67f40ed9a4e336c5de8cdc801706c407681a719f60634676819f19b2064c66481850306061c0c5818f0302002c81c903718b1002e0058c668303060463a418f831e31fa0c5c18b1919061e0c38c9c8307060c6564185832232ea076c1a7031a03ac0c981951a1e344467f8cf919d233ac66e8cd5198632d40d98189030a325464b8c91190a03b464141b3994a328435a41b1834e06340758d231a4a344c0d68d0b19f233ac0d7ccd319962ed466641ad9a2633f45e28cfe835706ac6408155190506ae0c28c84834f33bc0ad8cf0831b03ac0cf8cd681d7069c0d5818d031206146538ca91942325464b8c91190a03ac64141ab832a32da0d3c1931989067e0cf8195032232e20cfc193198d065665780031961064e65e8157197d06460c1818d1955060e0c381831935061e0c581871915062e0c7818b18f9063e0c78191206e40d462b4191801631920c7c18118e506360c181891931060e0c381831911061e0c5818718f5062e0c5818d206a40cc62a418d8016318a0c5c18118e106260c18185190d060e0c3818318f1061e0c38189206640c46294189801631820c3c18118dd06160c18c77030a061c817902d189d061e0058c5c830b0604635418383060614818902f18a106160058c5e830731b40c0cb7318d1002e5b78c5a80130024603800a82ff0024602800a82fb0024601800a82ef0024600800a82e300245fe800a800f00245f3800a800b00145d1800682d300145d0800682b700145cf8006800700145ce8006800300045cd800282b300045cc800282af00045cb800282ab00045ca800282a72dd45b88b8e82a32dcc5b78b8c829f2dc45ba8b8a828f2dbc5b98b88827b2d54005413b968a002a09ccaf1001504de46a8006826b234c0034133919e001a096c8cb000d04ae4648006824b231c0034123918a001a090c8c3000d047e4448002823b2214001411b9102002a08cc737000d045e3978006822b1bfc00141138c8e001a088c643000d043e30e8002821b186400141078c2e000a081c60f000d0406306800681ff182c00340f98c0a001a07bc601000d03ce2ff800681e316dc00140ef8b66000a076c5af000503ae2d6800281d3001c2d5800481cf001c2d4800481cb001c2d3800481c7001c2d2800481bb001c2d1800481b7001c2d0800481af000c2cf8000818f000c2ce80008187000c2cd80008183000c2cc8000817f000c2cb8000817b000c2ca8000817715d400440b98ada002205bc4c7001102d6197800481670cb400240b18656001204cc32900090236193800481070c8c00240818642001203fc31f000901f6172800080f70b8c0004079832a001203bc193000901d60c8800480e7063c0024071831a0012037c18b000901b60c4800480d7061c0024069830a0012033c183000901960aa800080c7030c0024055817e0012025c0bd0009012605c8004807b02d400240398166001201bc0b1000900ce0408004805f01fc002402d80f60012015c079000900a603a8004804f01cc002402580e20012011c02b000100860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e0028017000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x6c47524231883e3aca114c41d1d81083e107822903623a8a114c41f1d61083e20e8ebe840b081410781b11d41083e20f8eae840b107475e4203840608140d88e9e840b107c7564203883a3aea0cfc19f040610947324203884239ca0f7c23903de109473141ef884239c20efc23703be109473041df884239ba0edc23103b6109472f41db884239b20ecc1d9045203346b5820483b306946cd41ab8356083c10181ef1acd06ae0d28d988323077c209819103b606ac0ec842282af3f740d68fde814f055c053837c880b000447288b7111907765be886f03b90e465bc87bd08090d7e146816507220e1a1abc15706f90d1e0b7835e85bb2a945538357068d0ace1598b808013002416e41b3800a06ca12cc15904b1131669f86dd1a79130e2198bef0869071621b8bbb0861070e5bc81c3179a0712260c83b16f903160ad80c487eb0fd45c144bf8002223225ac00511ad12c64a18b80895f20f45be44ad90722df2176c00105d9129e001861082e305c452544a592322dfa251c91716fd12864a28b80893f251c5c0415d82b205721f9c3f317050fde1fb8b8287f30fe45c143fd87fa2e0a24bc17109990fee1fd8b82810b055c042436986d22dfa24ac15500610cc60028330832f05a40cb417782ee14ea0e4c1c916f112460e18b78837f06fc5bc448f838a2de20e3c1c716f112362828b84890f056438242e1800e0b821c5c38b17010dc61b88b7e86df0dbc5bf436b86d62dfa241c91116fd05fe0bf8b58890324545bf439387262e0223cc389170111d65858b8688e300245af446f96062e1a236c83f16f911ae5868b8688b32c245c341f1960a2e1a0f0c1570c3d065641d8b7c830320dc5be40cd83e203346a38d3d1a7e1b72066c45903c2349c0c081e11a4e116406681951a3234040ef84130322076c0d5842303b2323c5d48c908303344c68b81810329033667e80cd19fd119e5be8839185a20f2197cb7d10a60cba0e0c1c116f111961a48351028d118e06a80d3028d11866e587c11b99117e5c28bf50a09108e2118ca283c307846984417882e400222dc4171ffd11660f08d328323064466744138826337a229c1a1034606f2019cb7f008a00cc1b54451815a0b3413e444d92262dfa225ceef073e3bc2208c157079a1042224ce1f102a3882222c5d5122d02365bf8369011a0daa215c7cf043a054c0028150884b396c0c78e58871f38b47178e1f1c42384c5f28e0a86db3bbc4ac8ef083d70db45bf41e590de20da0eec66f106d06b62968aeb1701069e5a785da831f2df4439418d8e521eaa0c5c38f1701061e0aa85bc82cf059c38a8b78830b10fc21d8b9081d73bbc1d78ef08017061c21281850316064c6b9818f03ca077400580eb031a069c6a78d3d1aa233f40d681eb19fe34fc33a8ccc83d7334c67581eb19fe34fc66e86aa83d733e46728cf71a1a347c0768d3483bb077468381eb01f6346a0f2c1eb01f6079468f8d3700163542212c1a51b3d061e6da8db3084a36840c38da2884b064c6b78209045607ce0d28d9c832707cc21281e11a6e064c0f28d20884b35340f08d311a4e352c69f8bcb1a7907860c98d1d1a3606b40cac1891a05064e0c481dd1a1106260f084250856064c0ca8423031110ae0c88cd0884b104c6704423994217cc64f44219cce001c734441f9d4e0014754441d9d6a107475a83431d6d10765bf841d1d6a0d3c75b441d9702237c75b441b9eea0b947bb441988323f545688fd288332dfc20c8fd315a63f5220ccb791fa6144c7ea44179ffa0f947fd4415a03605fc80e41e9a046002481241e583ba34340f48413031a33a20eec1e5082a06440ee4415882633920d2cd93034a364c5be87491b2906965bc8d95034a2e12162cb87058a0a7c581441399b602bc66e4411811e0212207cb8307860bcc1fe440d82a6056c0a8440b96fe281c5bf85d111c22442204cb87163e1f9458544058b961e22201c6510ca6053a1dec3bd12b22dfa200c7af022e040c0a941178f56045c3d743ff877e0ed40a843f196fe01141df836a86bb0d741f7c0a502a10f4e0b9835e837b0f4c0de43ed90de1b1a14ecb81047e054402b829c87d71e0c5bc43e5964215345c343df8d9604441eec6d702a50f6e1108223028d0f4642b82bf16f10f26283850b17210e465db8250871b2de40ce8b7902ca07dc0e34387851a059412943838a9e0a44127438182f209f21bec22301090586146822102c2094a1bdc5090a1a2e421bccb8107260b921bbc96512d6054a088c6cb02221b1a1b3c23f06d50d7e146828486bb09f4141806b06b30a3c0a843578de21bcc5c9434795562a9c5528aa902a61bac3768b92868b3ee45568fba867309345d98250853f262c14f432f96fa1d143fd8838865b23840a74035806a2de4192432ba00615a4802432596fa214c19243198a460c62194cb7d10d61fd441e432793aa27440a9432596fa1d0432a886f10750c8e1608b028643097c489431f871a2e0218ecdd11bcd0a4e70f82931c410c6e51c89f486330c5c1ca430998221b42183cb7d0e822102159c8bb15d20aca181ca9b187a2a7a180c7450e161c1217fcfe702ee3fa217ecf4108863d0a17dcfb91f762adc55c815285f33c4c79442ef9f0205c47c142e9a00e0ba2175cb810a560e320bec17d20210ba60be900e85cf2a9c5528b9285cb)) (q (ReplayFast.packedGroup 6 0x18ae7618ecc85531224154462991b223740a7461f89660f04216422b828e058c129400b847608ac3148db70c4e187c005462983b2002a313c1ff1b41173e7c68a531f1d08ee6b081671ac5055e0ab8b848323173c0c885d30475173e5bc85cf0322175411d45cf96fe08ec02681908b8317042e78b7e8c4b3dac24e8f688c4740640f4461f8326033230ec66d0bd2162a30dc4611b45014e029803509290c3e33685e9030d0716187843d0389186644788af097d18063008a9e8c2f017c51c8b808c2b0c5c25984368c270174308c03b0929183e36c86db1725183636a86350da1182e0a985e507bd182636a86350d99014601a80510929181e5bf84a3094a175456881c08c0b22ec5514483889a04b4241460386260bb224ecb83143e12745bf460182562a5a2ffc6e10dbe2e4a0a4c1490949027e1d28150810f027c04345fd8f72054a2fdce1f102e38820d5cf2103133cd47a540fb831203ec0d545f9828a0b822fbcef90beb3b3477141ff9b9607fc6e645ed82aa051a2eecdf71bfd176e70f88191c41176605080c48baf372c3e38dcc8b9f3a0c4518e84829330342514143828605240a845c9890e053a2e1cf391e9d021e04380848b833a0c17b8e848b7b017c2b545bb8e7e1d0c0a745b99bfe384a159c5f105650466537811914ed16de2e181868b6b1b4460c86ca8b671b5431b86cc8b632dfc2e88acf090516be31d81e0829b214c0a645ad96f2000c10e87dc88a3159c0bd84508b57212c18345a9819e03440a342f785ee2e0a2d3c9fb14160b9a2d2c8990809168e5bf850f008e0da2141c28117a20a0a2d0c14f0b26061a0a6c7411085052e0a6814b1721167e3a781808b3b060461584ae8b3718d436a86d28b33171c0c3406586ae0f6c0a380650495165e1e884ae8b2b0a340b785708b271d343a5814e8b2306840a3458f815e02b436344018962127c09184008b1b1d1c3a2814e8b1717240c34589831e02bc363435787ae033c1ab419982c606640ae4587851e0294140458582d209c22c1ca4f14a2053a2c0c895097d15e62b1856908dd15de5548aab02a515d65bc81fb008a070a2b9cbb707f515c61428bbf050d15be2a583e503e10b3e16382cf172115b617982ec8ad700ec068819b0929158618a82ec8abb07dc0fd8270837f06fc5eb81c08ab707dc0fd815086af02ac045c08b06ad156615f83288aaf2de415d81630381155633381e086a70d4c1aa81468aa7295452b814e8aa3295445a84be8a9b153424e8b828a9b28245bf45499e9e3d4417e8f351e2e3c822a1cb7d0e9a19cc0c042319f223db411845419e8e3d6229dcf1d1e6d13a678e8f3089c33bd478544db83623b7a26bcec91dbd10867648ee4883b108420e44d59c4a38e2267ce251c7d13366fd8e0e899737ec70a41a5834a379a007c00f1b8513266d38dc2898f003c6de44259b4e36f2211c41f09d23d6a20fc22d09c23d22116c22d09b63cca116c22d09ae3c7a116c20309aa3c32101c1db084a3bda0edc1b1083e3b820d8c1b103b6080c1168e8a836306c476541db881a076c2678e50881b09dc2668e3a84ef08342658e26841b08042648e10840308042638dfc840306942118de8834b00c41068dd28063003c1008dbe801f07b40d28da8801b003c006815500ba09dc01843bf877e256c4b183b5081910ae3e3821508550b5e5be874d10de19ac41b41598e9629440ac87250e1a0b5a180c15914ae1fec180441996a21f7a20bcb4f115110565a78ada84132d3c5114189831208220d5c1891a5a06ac20c8d4483db06240f684151a5d0bfe17f841689db0bfc276441b883613b229ccfb51f8914de7db8fc28a6b3ed47e145339f2e3ea2297cf971f4d14b67b282388a533cf47aa45219e7e3d4a28fcf3d1ea514767898f2a8a2f3c5479545159dd63c02286ceed1e01142e7758f028a0f3bb4781450584523b520cfce45033d140e723819e89fb387471844f99c3638c227bce1d1c6513d66f98e068017002c6ef422b80163772104cd2d03d9062610481891a0908266808d1883d3404c0f441f3a026405a066c0cd1b8d07660668dc4801703340058dc8832707646d540cd89ea07cc1158209019a064c6b844f583b236c2279c1d91b5907a680a81e882fb40240be44179ff2105a276cff7082d116e7fa845a89d73fcc22d42ff9fa20bfa20dcfcf05fd104e7e5841286fb3f241be42399ee608e211bcf71046d0bbe7b782ef08363dea177c2ef1f0d13a67a284e19e5e136e78d84d79e12135677984259dba107e0d88ec684533a54114420f9d22083a102ce8d040910767448202836308b420e841f1d0e06c474e441f883e3aaa20ec41d1d71067e72b819e83df39540f741df9ca6077a210ce4f03b508b6267822d084239342128e5c8843108473544cf9c6e133671184cb9c1a13266fc84c79bca108e6e7820d9b7608060d28da483db350c0d541a58832069410682011aca35040f641a5834a365a20ccd2b082b340468a41919922064211dcc8f032107a611d81e9082a40820f4c1e9205108ee11d8419082a407a20cc1e9204d0bfe17f8fe508323f6a17fc2ff1fdd104e2098fe308323f62209c2ff1fd90df61be8fe108323f5a1bec2ff1fd508e611c841b1efd08e61778f8a846f08dc20d8f7c846f0bbc7c442318462106c7bc423185de3e12114c2290462) (ReplayFast.packedGroup 6 0x38a23aec8e70bde12c2288c51115a22dfa3adca9718922a623acc3451f791d5e7778ef101d6027a3aac52309dd1d4e128824d057e026c34f47518c761b1a1fdcb7d0fea0fea2ecc0910bb10b665c0823f05b11d26148828b17211d1e146817305091d165c08393175e062a1bbceef06ee3bc23a1cb810a62018423c473f87b211ba39ec0ad096e10b2334ce4b057e3922066c669019a1cec6e040cd819a376239dcdcb1b9a2f7c6db47399e0e0f6478247378cbe166239ac3e507f114f61f2853d08e9047e2c9811f0d75197611084d30cb91cce04b82bb0e63092c397cbe104910fee5be88690e9e0602041c07f01060fea05ac0b501620fea2dbc8e30b6d03260d180c88e5b29c461c8a748e4f199c335814e83fb2e0403084b908f101560fe81f9172101260a88359012a00de0248055006e031238ecda309922de46ea8dd703fe36dc212421596f2059410a81c68e3717c438d44fd830e166427e45b196fe22542d8471b90f2063238bc251176e094a323c16907b90ff65c183fb176e0ff227ec04d16fd13de27e84f71c3e388470b8be51c15044e35081130d3d14ce0088015037a0c44259842c8a5f3bbc778844b12d22dfa1e4cb7f0792191a1bec37d0a6508e611c8532840b08e429741df83be08120ecc1d91bb119a60668dda8a6719a429944238cd23e92118c2ef1e8e3d7a114c2310b82064411d8422841f083c2e082291dad19b61078ed28c3b083c76842ef85de19b211bcf63046d0afe15f886116f10e261818b81153e2a6c57681af07110ee645783b88c271d0c30e43eb81ba0faa064c0c90c251c56259833508fd169652785a48b5716ac5be4551930a1542222c44516fd180e1a48602875b016c1d64675867a134433a45cf92b60ffc4b185ce8d5b2624356459d8b3a2df2389c2f716e2229a264c4f309911c4659c846a8e1b2cf422c470989a2134c0a347078fd607c2382c6630e0721a43fa814c8c07134430147019ec208da200c5ef08011bfe24181528dfb0df429746fb9d8a3b321d6c0c9033618421d4c3a9075a2e4201ec031034a0c740ff8db6806f00dc01e824e8df33d2c031c66d1eba0bba02ac04b00c6093a024c04900aa093a2fec7bd0bf9176600f801d002e0d642ec43ad9dde0eb477846f79db624f476c43b98b06224425f43a99de23bbc1d483b90deb2e041b68b7e877b3bbc5fb8ef0875b0ef41d68b808a83150411846f39d8a23e4761432d91c60cb224fcb81147217c424f46f194721b1a377cb7903922eac0e346ed890a2e0a1a7cb7d030230742364343869e0d0c5c088df16fd1bae78383cf1e091ba67098e288dcf01040fd81ca8bb309542ec4359851a0d62372c97f1306053a371ca4d0aee2a7a370cb8103162fac18f462585e60dca2fdc5ef0e8617140c345db8bf6176c0a943818ace0e0210dc62516f907ae5bf81eb17d20daa10bc21704362e42019c08d0066054236fc6691f451b665bc81a10d651b2604b8b828d8b2fa41fc46c382ce29b2360c43317d610c217bc2f711462dfa35fc06105d51af60d783170d772a846128a9a8d7302b421946b790a6058c5bc46b396f2143c359468f8d1e2df235aca71184229da359c04703810d9e5bf833706cd1ac63a08b788d5f22e425f46ad94aa1aa2142c28517720a02355c1630576092a354c8e10b011a7610b821b03090b0e161824a8d23063c43486908d332ba40e846958e821892348c0ad04f91a3e434854287a32de41e8816300551a1e5c183f907fa023c17981468d0b02541fc46819db22e0477c8efb06da3b1426b467f967611ba33ecdcb1b9a085410e81508ae712f4207c0ad08590f0e1e182f30ae6103a1eec6d507b901be0e0806f092119ee3658c170d9d01c61258071049d19e65bf82f506e119de2f886ca8ceb0f0c18a856c8b1719ac3a385eb0b150fce5c183f317f20fd2312c66f0541173e0b4815285532fd4154452d96fa198c233437d8c4a14b2118c5cf0c4a08c20abc15706f90bbe31282ee89e708ec279441d8b8210720d8c23b0b8206440d88ee4840b170410242778476064413b8e3e841f170410745058b8214120ecc23b03b1064e11d8192801f064411d800e819b08ec06641db847617040c881da89b7064411d85c109b5083611d8191041908b60c885c1047608b2101c191047617041018f0a898f064411d84c6881b08ec0c8840c8ce3064411d82771c71069611d8191034900c611d8191006107b611d819103d903ee11d819101f5080611d81910402385227ac00b09e9106e0ab841a85ff055c17f44ed82ae13b2209c157082514ce2e785328a5f173c29742378c4a08da11cc6251ece08e2336c5cf1f2519a62e78f948ccb196c32f814e82ff28740bf465d82f2057232cc147037a0c54216402b838200ac0e341e583ca2df22e5c2931c590fae07185e307bd0e465bc83910b961ef41f5465382a615dc4588a9c87d730841f543bf9dde0efc778444f970217c457484b0888f111c2278b9086770cec1a081468ca32e1c3fa8b3d08dd193e69f86dd1a7906ae5c18f1905fa06aa0bdc56702f609fa326c577149a0c0a325cb7d0fea2df4194886b185620da324c191047600c418e84608c8f0dac322c39907362e42321c8e70c8328c44fa463f970a143c0ce848c8c7b024414782528c5f2df40ca846d0cd60b42316c44b1dc6))) (q (q (ReplayFast.packedGroup 6 0xd601a804e8cd3136c270466192b6054a27ec5ef09f913ae7d58fad0eb1047e27582e8807b047c3af803c83231ce408f875f032108a639c875f023e08a2324c11f0ebe1922270c73909c106c608f875f0cd206c213bc75f023e09da28ec7390a390be639c82f8801f1d7c00744db8ebe047c26d420d8ebe047c106422d8e72047c3af86690459131e3af84c6881b1d7c08f840c89eb1d7c08f8670834b1d7c08f81a481f71d7c07d431d823e0c72100c11f0ebe0802195c11f09e9002e08f800b1be638220bec32b02f90ba619582e88c471ce478745cb823e37ba2d6c11f1bd5162639c8f108a2f21ac1ee830986121b32267c8bb1541013e027849489471c7c5558786801b051c231803f0019126e01f80d5001910660c184ae880700fc3b943d38caa28fc2d9860a84072dfc24585a283b7047c39c875f03b613840ea820280eb2de40b286ef00ea09421c7c3e505620fca17dc173051a0f4c2c482808563025c5c142ad899e077a150cb87163e1c1a13cc45918961cfa0b6ca390ced057e0b6815d82be05720eaced9077a3b6a09bce19071d04ae35f8b8082430ac41568150823f37841138de2821f382c70b85ca814301141b5402b80562e0a025c86f0c5d00ae1e0802b014212142448d1303da1e5c5c38b7d1c6a1fac3fa8e0b0095028608787cd0f962e12015c121093600ac5be818304f2089c050811f025630bc15086610d7504ae09084190a9604840ea86bb116222bc5c08593066a091c43782fb026d047e050802b16fa060c13c822702422e1c23587eb08062e1407380e30946121400288b102562e0408f8517057e065443745178a1e0d7c3dd801701e1128e2bb86ba8937128c5bc42a1915e164c15044198a26126a17dc2bf0329091e022839d03d5075607380e30aed03c60228366814300ac5be8b850afe11ac0508b8704f204843ea88f70935028608a8125036500ae5bf8115024a06cc0908b7d0f2e2e1c3f5832516f2100c4378b7f170a11ac3fd818304f2089c00280e9025622bc3ea811f0fae0b4415f884901e20d7c3dd8247093607545688ac50e3200ac20c819d0b5a095a025c7971fe23b0c5bf804b16fe22c43e9404b822a3bc41498df7044e378427980cd1bde380c70b8e2d1c8207bc30e8edb1dce3bf427a84f9033e1414286810f0dd63c4428b8f57024a3d0c090900501ce038c17d8fab0fa622cc796851f0946368c38e8deb0142012c71e84cd03be1354766841d1dc6135c77c84e11e1e3c8c7938f3b1e6a3d3c7a5870100c608e421185351f623efc276817d0c460ba42758fc708251f5609588af023e1d9416847d3822a04940d947cd89661f342f88b8084f32df45c182270ffa2e1c13c8b848f8b1b7c7d847a591ca239c0a7410f821e1e5c5c3466181ce038c2bb4601809a0da2087c10f0f2e11aa24dcaa914ed010e24d80428b23068c2c845d386be1eea2ddc4d5083904de00283590f8a0942026c5d3009a2de2087c10f0fd62df2021c04306e5043e5c28137021e1fec5be410f853e043c4c486610b762df44f888530b8a061c0ca87a50f4218022fdc66111ce17ea09bc121026e2e0c4c4810f022a1f4c15f8b7d0b26086a3e9c22716fa0b442c987d316f2143c201800506be1eec0228337073a07ac2e388e3061d1f4e5c08ae91162239c2f782428f770d640a8809504a5128e55486b48807059c12341379312045409084a305a22df209ac435177e10da08ac123026a1aea050cdf7052637fc374404b8ebe089c6f080050f760c746e58dcd08c22f7c5bc8db70cfa193c0d28d270142089c0908aa90d7629c40d788b3116222bc0b38115170212f4201804b17021f543e9404b851e1f540254125824a04dc35d404b8d7606bc5be886f0fae11ac15f83d904a6012c21a47d796fa2e1c3fe84c1023e11aa3eac56307aa15ca3e9cb870fd62df23e6c2e509662e0457488b10d7604d425047cb97ea11fa3e2c0e701c6059c2bb8a708f8705940e547c189721efe065847e8f7707b42128db700621eec0d788b11702018425e87b517091eee35d80e701c615da3c4c6630f1112fe0a786e5097d1bb61ec89810dda11fa3dacb810a560d2c23c40318ebe349c32780308f670d6414341ed83da1d7e67e818319fd04ce7008e130ebd048609081330d751ec62f88a3f129d1e9e30e8ee68f3321c457384708f2f15fc5c242798ac60f142a58bff04f11e460a380ab08590a9e11f82a70c8907b60f6864e89472dfc2e388e3140e128a3c4c8530329184e471861289772e0418584bb0725009e0228027091d1e1e54e8c3f153d103e2b3840e8f0b19842cc4783862e159c2b947818882028c261477f96fa213423343ff9dde0ffc778477d815a10ba3bdc1df1c5238f22e7ceef0b9e3bc22e0c16b050110be2168bf9085d107e3bd846e85df06ac031423b84e2071421980a302a1064633482ef047617040c8841f1ebd077e33481de845319a4114441d8cd210720f7c66903dd140e3348502833f19a40cf41db8cd2076a26dc66909b5080e33482028ef730c4235460f9622183a3bcc657140e27d23bbc3e508d51dd624d8b828ee7035402d84948ee32df43a581dc8edb2e1c4c0846e8ed7195442688428bbb38b41c784490bb91da61f28b1f04951d962f487368803239c20047638be221bc08b47619dde258c778475f8526) (ReplayFast.packedGroup 6 0x18ce761884283c318cc0f0487397020e2c5f9829a90e30eac0bb486d916e1602042c08f010919f633e8b7908c119fe5c387f50cfd219e3fa846e9007089c3f5824c863b2e1c59c876c855b07b42798dc10ac2109418e88031bee083414982ac875f0b442bc41f5865a1de20a6c86f0299027e1d7809e80db01dc03681f490c70c7c04084788d8f02bc36343a5872e0e92430c2f90a3d0a961cb839d05490e9e1ac83a70e9120b60ce855b03e90aae0648146854b0aac15243a586160e4a075c7e5105a0e9407581210b75217e39287b685870afc161485d8e561d6a397c6cb02221f8201bc359006e0542256c85309591c365c387f50e1912b633284ac88ff118c23f42c38e5e0b0a42dc5a908fd01ce0398248872b214c32a84c0852b0a5432242af82a208fc02c8394829305245bf42ab855e0aac0a840919f8e104a01bc091006d215e04c83588d6b15dc35a47e1954a2a9c3f046c78be6018436346e99bfe1ba43dd485184c61aba427c059073a1b823b0c061097207f44ac83948bb7116462681f08a173b645c085150a163bbc77887611dce256c30e85db03df38a40f7484b82ca054219dc33b028d209e30e8826908f1b7407a41ad835a2e12224cefd0a390ec62dd8449076121161b68ec487530d9400383a88d672de415d86b290872e0476c836d0e7d21065c08edb0896201a407c4b70551022604481468de312dc06587ca83d317c4378417d82fa07a2159cb81147e0aca227cb81117628fc227445b8a1e116a0efc2ad101e077a41fc5f102211d46437874b0b261c9c3a8445b808e116a39bc5ef0e6d20f60d788bb0e7909de06e8276863719bc18d42379e9608da41dcac5154a29da41cc1ab046d1eae43787aa8b6f164c2db48378cda3b9a419c0410385204640883768d5302bc217469385ce2e4c5628a72831b21a43a685e9031917262c985c88cbb1a4c29645838b061aa40a741a183421972416cedb17023b3c1db8ee31d86112c3f2481f80de0542101cb7f067e080a267cb39099d202e394881e8c17182c405482b96fa1fac426852c876b3b145bf87e50c463bbc77883b509ad03fe07f8152905303ec21248279dce209677e85ca9047152c04b824e90433b0c1db481f968222ec3ad48039bee37fc26588028f0b3cec7a742199b9608646e643b788421f94311836d1db6135a1d8cdf7041a0a4c2dd42a78e920edc1d842a5854e0a943224765850a0a04375c0af059510ae2158dca8b133ee45568fba8a07372c3758dcc8773030406383b8841f140c107419f833e083a282c5030a0907ce0cf850482fb05f40f9451d8b1214723afc5891e4d172e2c48f2483b307642e540cd819a172a0f7ce4303dd16b66eb85ac880310045c0475d8ebe2df2270c4e116f9091e1238b7e804f009c5bc427984f22e1a2c5c74d0ec913d63ae8b80883b11042b383c10966029418b843887870f0c5c1434191c61e1207ec5f3031e03f4365430591ba162a0ebc1af03ad0bb62f186ca83370c1417640a78682066a04ec08f014d022604e8088880713d420e419b8336100a40ec0950189205642c884905cd11c659f847087d738a41564133902a04ca1d8c3b106b109de07183ea83bf09dc0ef481b970208fc0a88305053519c643d867090330c7426547ab8bd21eaa0abc41302ad06260c48236891f071c5d2848e8c473bec311481790d20d3a40ac80f1c51116e245837285ff0f04174c48508fd055e17f815702fa116c0f982e903d1204e2548b90902305a43ab480f8892382a26ac4d50839203655488b115410dd61ba836e8f7f12dc3df46b9896e1ae2405c0e901c6039c329480988463ec21dac95b076a10743e684d58fae1352340cec516fe2e0476d844b0e7d19867778ef10ec2198207cc0f90d3d0ef631183bd0d01201e77187e4900b060c0c04803852638a23fcc18303011fde1e0818509851fce1e08185086d1fc602081c88fdf08445c847ed9c8207ba17dc74705f515866ea85ac86770cec2b04791837a1e423f4c3970cf110ae2158dcc8fcb3be431147e1836a15da1d8c3b10e911f7e16382e08fbb3c8479a4331872e0cc213fcbe104fd09361268bcd049d1f6e18e8e008fb3058c0e447d7863a133235fc3c10a5f09c41f743659dde3bc4297896717250d8e1b28363092118d631a86be8fab3b3c77147d39df2188c79043a59dde0e9477847cf97020c2c1cb829a8f9b372c6e6867d02b61baa3e3cf350df10fbe21b843306160fba3ddce3d03bd0226044808486df0dbc5bf479786220bb22fbc5f70c450dbe1b88bab06dd1036206841c8f0f02bc16f47739f722ab47dd4691831e21a43488be1015a09fa2efc5411f4116de2ef85b68ebf1c9c270c86f03ca30bc0ca44db89b6076c270875988963b0a39fc4d709c111c643884708e7316541ae46098e0e1822391c7f7090f1c8c243460b984e182a304c60b0c1103e607c86a28bef3b6c5c08b7f1d8a112c2fb471d8bde061a070ca43145e0b9a06fc0e101bd19c652084708c17038c07386708c131824305471981c6182a06fc0df03811c1e06e80e50ce105760b5815c8dd71f1c3e781528cbb058c32e43d390de0f4a03ac2bf10a601d235fc0e701ca0f743688c110c11048670f81211c410fae1ee83eb0bc6306436846718aee2a8418188b10e42054a07fc0f701fe1eba027c173032d)) (q (ReplayFast.packedGroup 6 0x1dda18eca4d06390cc6010801b06610f561ea883c922b10dc21882e50b1d244e1a58b848637236c18d46b183060aec358868492232df44378306915b22b444884be921f385c71648b197023b641b6880684f30f641e282788e330f04458440d9bee0a4c20640db81b61c620bfc85902fd1c6606e8718921b1fd423a490b87ca0ac41fa4909818e0eba483c2470a5d0cc613882f506611b0e0b386c3189629ca16dcaab0e3e0b6a176c5770fc20bb2482c5690ac611d20d2c2f3034922ce254813483d328d44378b81089e07a42f888e711ca18ec3a88273029d04962308b78822b22cc09281150365240e5bf835f0a1e03c43f4815092032934406419982ea06620cdc2f103351b960a7832d0dc923fe38788428ec72e1c3fd831c8db71b6c51686cc851b29dc6118a7284ef21bc13b4275851a09d235fc397073a0122034c0690395171625986be8a7b15a429e45af970609c41fb41c1930e16ba026c5c5009a070207fc76301fd23f605780ad11f721bc33781e891eb1e9451884b091e3053c314873691bf2dfc2878337048d113661c844c82030444365810102a517265bc850f03ee070a0eec46916fa089c0ee874116fe2de4287866f08ce0afc3a782210446096c46f803f0b92070411a827e91bf088411184770afa15ec5bf8b7d044e07743a08b790a1e19bc23382bf0e9e096c0a38b7f17060bcc01683fd04e22e0c17983fd16f205940e382130422061232cc5670cb117265bc8b7f007e172401984908f7b0b9451c87ca8aaf155c5bc45e38cde28e408842a1970e293415042578bc61ef412b48d7896e0bfa46aca3911b61de2372c6e50d5d197e1aa8034875b0d541d6465b8cbe196c2a948d389863eaa3a1c0ad0f6514fe1f2853f08e919e61e08b828ce72e0425e83170e85190e2f081868a9b260451888e70ce627d457485ef0ce6190c5bf88e711a62e1419f854d117628c40c386790a1e17145bc48d396fa1d3213fcb830782228213ec27f04f919e65bf84b1129e061c1cf86788a8f089c2a346738ce62df2468c2fd1e95190e3218b7c8a8f151c2374643930219cc5038642903b029440e48cf862e12f421c48cd8dba03123c8c5670f2109ce2f88ae904e51a1615f84c080132b9400446498afe2e1a303c771053d0026521800889032dfc24084a48c0301345bf41bb8d0a06ea01ec649007a2de22e4cb79007e01ba289c14f0bd216821bacb7f066e180205fc0bf0b9107660ec8dcb019a064c6d18da117ba373219dcb7f17061214510433396f22dfc2898ad883a72dfc02681d280eb213403a42ad86660dd20efc1df055906960de833a8293052430340b381662dfa099c1a50265205e40b8b7c81d703ac5c044ad895a2df2428c0c710a122864508b828d8b1b145c2486d949e21b2357ca4f0d5d0e961d28b80829b19540a64395872a2df239bc74d0e6d213e4278b8088b70cfc22d447195ce11c2465c50f1709225e5c38475188e07c2409cb0d170d18fe1a1889687671d2c1d941278126049a2dec63f17090d461a685bc81930d4406447f390261fca464c09507ed1c463888b868647030406b8b8716720c8a463c57f1709231600d80170cf9230e010801d0cf922fe1ed87b28aaf011c2ab48bd97060bd421e83fc916b0f9458f82b10d550ebe14f83ae886b2e0c21e83fd00fe10d2310c58b0c4122c613881348c430a7c3bc4029872600a423c42c5970e2cec162456d8aee054c45986ba86eb0bcc1ba856c83c318840f041bf837e2de2410c82116fd176e2ed8b86914b22945c148af949a1c42433c867170d183e58b860e8ca71cac32948ab8bb62e1a038cb83012e0fd41fc8071013200da025c04b16f9172639285c914ca2a7a3e0c34b0f81092e0478223049505de3a4837b00aa05da446c3dd111922a64ab84a691030a340fb819687db17a433583ec80eb214c03a88808f271fac58f84748f171e4c3c548a794ca181233cc04d06d502ce5c182f50cf202cc1fe48a585e60fd2342c34b170107f65c0834b0a5607f2240cc0b090111765c1854f08ba1a12451c50f03d511fe25c847e9143025422083f88f8312243e0470d8e1a2e1a44fc2270fd60e1a1c8cb7910a61d041c8489b970e2604386c70d1896194244cc553170d225e0d7892f08f106ee5c084b30375224e11f82a5111f0254126437987ca152c23a429b97020b941bc8bb10535223635386a1013612741fa488b96fa19543bf48898e9e2df2443c9cd13a62e4a357c8950d5d221657487b08e8b2e04291831308f10eee574875a87671fec12c437385ea0dca153c28d051e0a9c1d983bb02a10c360a8823f061a1d12078cb7f0a1e005c00c80f091072df443e81dc87430e843a4483390660542131c263029e0a7c20248818aea0542155c465055521fe0b7882c8c7f14ac19b863e90fb1d3c246487b95a2123243bcb7d0b2607723f1c2b504a11b16292863e8b931c942e444eb85760d6401b81650671055e7d58fa11f5a13ac7e08156890f1f8c24343f797061b141fb45dd9bfe043c70c85dc8147007400b80a304e210ca405cae91015049e22080a3024e0312100c5f30be206ea027c15106b2013a099c1ed09e637042b08e01040204cc156487589a613442d4440f862a103a40bc593102d210e2e88acf0f15077e10681de8807382c201448f891e2de2333c6670b39) (q (ReplayFast.packedGroup 6 0x18045be42c790de144a042c223010900f60fc803c852f172c4b741f983da132209fc1f905720b1c09f8296801f003c2b0497785f214822d8cb7f1d8616c247ac8f517010dce1cb837291633b344588f2092eb19bc435859c92e71a64478482d8afe0d72174c33505d1016e02d882c84872e042508c430485236646c87eb111525c62c981e4904f3b0c5bf8b811db20db441348d9970a15fc5c345b19d9a22c224ec49d090a16c446c8b7e82f70b340bd464d8e52193214ac295047d1526796854901563ce2397cf2d0a52147c79c82fd1e2e0f1a055c66d01561d7a070c0e10e5d02a606980a892df3b645c08837084125b605284410d8125ae17286ca877b3b3c77183bc8cd32114334423b878212dc11d40e98042007c1ff40e781ce03a41bb4969802e00641ff4421904a21141e341ab9d862084210875e80c706ac03140878b52021a4b3c57f12b612ba14bc29705c1258640c894692bf135c79049439b82250a4adc7eb170d255e705895690ff21fc0a847db8fb623224acc7e50ebd190633186408dff0cb437f46a393d61a8a2e5c8370b950f1e76683c692af1f6c4ab40f78fb62062079c0f701e50f1e3f383c68f272e1438486c48d4f118c46b40f381e61a9a1aecb87149a1e4a1a3c569068e0d7218dca07053e0c6a37ac8d90de9228e28784850c4919de4518b7e8c832604320462d90de19da262c8af098901a60b28068898b36dc6938d130c9e131c26244d59c160a4c26a45cb904a18b42e546e985261ba24abce13128f0a4c3bd48a59bee251a403c8a500c512964098a630d7510e613883c10871111e6e58dcd0432111c33e441185ee1292190cb7f103a0c82054c0a9082119065038640877f0efc40349559d9e10824a9c72b0c990b4e59d82d28b572df43f585aa8eaf205426043bb96760eea039c07900e51cee266864e8deb22542a840ff8be203fc33b4307860e2df2262cd27098a1cea2bacb79033a143c2ba41ab9e5a06aa330cb8705821c321bbc3770cc22dfc2258b8087ff1d5c1ff86f48ca32e1c4c2865092a31124055851c929b1954437859e88c307b42308da28efb0c5c2b384bd0ef9223e147888e915f36dc45743c7904a172c055c1d51dc5021605583c70109252e1ab81468e771f6c30d84c88c03030c06387fd095917560c7819482f702b42288be102f516b62ea860083db07b42b085ad0e761092463ca4d118e2e1a4a4c27107f1251e40c82930ef5251616087109287158431380fa928312cc00d830b0e3124fe259833505fd24f63eb8627099924ee0fd81f70b89110e2218152860f214c18347ab8e9a1eaa1d3ca4d0c922e121d0c3a107560d621d0c3a1074d24e63d9810e86532df433783289193382c1498e1303dd03ee07d85610b5a1cec41448af926637042d684611b4620a2456c32b1191067e26587b309ee043c0cf40bf81ae02fa007c933001d172e77f85ca8ebf3bfc3af451d9dfe1472336cefd0ebd141e33685068fcf19b4774461d8c3a141a3ddce2b0f7507660ec8e048017076400540cd819a380a3d9c0cd1c09132e066800a807b00f426544cd807a1332264c03d1c0107b60f684c889e707b427940fb81f61322044c46301111dae456814e834b1ecc5c1401380260692156c2ad16fd144e3f3876a87ab158c1ea41df8e4e144a099c13303bd0ec61d88b7c8d33296c34c47e9915e2e1a21bc43716fd0c7618e8b868f271e4c5c345f78fd22dfa075c0eb0bed0276069809c903f030440f441f883e2e1a198c30b0661066611081988cbf035432f454794a6151a342c1830d091cde46e873681ff044407f493591c225fc357464191b619023bac3cb0ee9232627b88c8833f1fb40cf48c99192067a499c0fb09e524c67058293121d24be066800b1c0a13da48bc1a10cb1238e526890484e71d2c13943b18e960792139c86f04e5083610683b08c6718cc5bf409d879a027234cc7250d31100e48b8b8087630ec4201425582ca054412a88e2925b15fc5c248d18b462de2428cb83078222f2154c4b30551207e06b82c110a10bd65bc82f50a1e207a452cf19170614ec468486d8bd221bc2da4841970e2df432a864a903b174408943bd90820ef43f24623851e110440e445f91b6262443641bd8e9e117a044c1bd01110eee39483ba89af1f9431181d509ad1dd63ba88a48ed71d2c3b5492b970e261c3864929879a2e0a221c89d096a110c5c146438b7e190a492c2bb070d0e0e04b83829243060c0c044df89be2482491cedb1702141c28a87590c3905c651681709243139c23c4447843e111a1d1c3a3074106e65c084b3037104a609488e3808203d2226c5f10899162e471858a8aab1ff42aa4081970207f41a584b900c20204175408d96fe011c287848b067e023248fcb7d05a221da1a4cb8106220d2423c44619b6e118441148c98bba1fb21f7c2710a5e15a41f7485d85a205323d9c2711192054231cc8df17090fbe1f78135177e06bc185885d0f65145e31c85169237212442c8b92923317cc18f44f5970222ec57484f48a1b26041ec87828a0f141c28681d51dcd221645d8884922f018429584788e372e042f88ae90e96164c5c08a39116e1e94258448d95d21c6a212c1ed0849113651f86d2888b2e14287848c886f1134222407f80fe026421b48239b82158234ac69516f91dde04b824f1046) (ReplayFast.packedGroup 6 0x1fec3b840d396fe214c3a085d1159e207419084830bfa23fa01cc57f1a2613cc6fb80cd08c217742658dff00722df4082865501a623241078e0b1c260a4c71a877b068a3eac7ab822d1f8e3e6c451422d9e3237dc68984611bfe13cc06685dd0072132c5be81050caa034c4648e0b1c260a4c71a877b12de083c3c482f9068a3eac7ab8db7009e3f1c1928da3084a04947908f9b1279034e5c183c1090a22f45268b8115d23d5c5be8f191db237dc68984611bfe13cc06685dd1b6e202c305870316f2368c3e68425103238d44a388ad0fda3f1c41b896f0f12250406941059706344c2798df7019a132c23085dd1bfe2df401c8f571e323b645c08b7f1d860db4282851505f238d43f6882705fa2dfc0278f2d0b86147c38082391c6a2e047e383451f56034c70582931c261dec2d88f211e6a1be4404857f0825034e1a28a4d15d23eac43487f50776182c59d834f116e1c1c3a585930cca02dc1ea8516816f3e6c29b404f97022ba452684a3099e2aa445d86990e6e1bd416082d112e619940f0815304be179c2508a3d1456205423340399eae2df478c8b831db237dc68984611bfe13cc06685dd1b6e15fc2bd857d1c6a22b43f6878905f2013c24282fd078222f41168f2d0a3e02dc5c182fd1e32344c2798df7019a118471a88ad0bba1fb43c482f9045a3cb428f804f16fa19542be8bf50af615fc7ab8ed9170237fc6db88690fea0a8c1fd8fc7069e119c5bc8da3084a17c4327803916f2143c15f8675078212dc46b80d501a6041423187090986058c1e88445087610fc13886ef0a321fba01ccd2712c216244b785c30e0208e412c86f91e6a3c841c08db7084a2e0c1e08485117a3c642798df7019a118445685dd0fda1e2417c8f571db237fc4b0896f077a08346e58dcd118619f4223878d0f1e11741fe8f9b04d20d6c25484970072234a1c0c3bd1d8a083476688c30bae0efa12cc4130c023e6c7cf40b79c160e041498e131a4e1dec327832512de2de46d18661077a3c847e383e10cd2372c6e682190cfa111c10f845d014a188c5c880b7098508b65c1804f16fa195417e8f191a2613cc6fb80cd08c238d445685dd0fda1e2417c857f1eae3b645c08dff1b6e028c70582931c261dec4b785210702349c2f8864f10de28fc19285b5098e186c1da8b791b461b742dd88790cd2188c1de8fc70b9e3c843c2853b0e021be411c822d04b10f862e18701047213a42a08f350df20c021c0c6550cea2fd446b80ad01aa118c1ed81a107022de442987410ba90ed631b86d50899049676c8ec51d9a3b8c1498e0b170237dc1de83b5024a1352051c7f50e1a261405143019f4218041a2841284b315047d08601068a104a051c92b102d013e71a857f1eae3c645c18df71a2611846ff8fc7009e382c1498e130ef616c479082fd04b23cb479a86f90bbe3d5c5c182fd009e38d412c8f2d0ace0f045be8b8116fe3f1c2bf84b7015a0714051867d095a130c207809d1b4206842c8865908c6197c3e5835907c60f844018da3093a0c022efcd270c9e0c946d185de895b3c641498df71a2611846ff8e0b1c261dec2d88f211e6a1be46db842509aa18cc27484ac84b32df45c08b7f0e6e15fc37a82d115d2293459c81cd112e261c16085930e4a229c12c41cd949a0732330c2931c1637dc68985bb0e7513e632a886f074612bc31d81c10d061132256c4f31bee033423085dd0fda209c6ff8e130ef616c47908f3509f222b43c482f909ee1c0411c85411f4216244bc430190a61d042e88acf069e12b4180870b0f15013e5be8b8116fe3f1c39b8f191a2613cc6fb80cd08c2177471a87ed104e22b43c482f90afe3d5c5c18dff1b6e21a43fa82a3069e368c3a584250cc23cb417e851f0b861c0411c897b17062df45c08b7f0e6e15fc43487f5069e1d2c33083c111120a8c5bc857d0af612dc3c08567034202b404e840f038a130c0a384630cbe1f2c11d835907c60f840b28249056a1fdc2788213009d25ee693864f12c216c47908f350df2162420986011f363e7a2efc4f31bee033423085dd0fda209c2e188ad0f120be428f8701047236dc212861b0b7618cc1a284e90bbe104a30dc7d70c36133243cc5b502221b74311842a8bbf177c3004609949a2ba443c8b3b0c1108b611682b31d8925e630084138846104a4b0c94712c2186c01e46699db22e0433481da92e30d142e548d3918a1dcc13888d30a6d25163a08869069d24f64588b8288c313cc23048a39e322e0c3c4896f05f214de79682fd0a6d010e1ce80428df70ef42d845378a3e228a055cec31e5a2e042d88ecd015625442a484f70a6d06d60da81528c4f189c0f6466d8c9e24f2055c66d0df602aa4a0c44912a21bee1b686fa91471bf445148b185fa14843c28537840a14da209c41b0825189e3138822801f03ec313800e9147170c29b45299f3e14a23c4ced917021454422861c8dbf2dfc76188b08a6f14d4380841b0f8a104e0be8fbf0826047a0c8c22d1e9a0642118cf4b0461108e21185368c03108c7d945cb8dbe14da294c6df1f6513e679d8f5089ef3ce4294432b865613e2265c4cb09ed002e00584f68ac30cac27b441b9fe2106a276cff109d9047e7f8811e817f030c05f43a392e22df219ec33d114500564a28b868027005400943a187460e82289c78916f9008601089408993))))) (q (q (q (ReplayFast.packedGroup 6 0x368c03180a31706344c1a28fab03da13cc49c8df71bfe23241498e0b1c2638d43bd8ec31d9a1f9c3d984cb0a0a18744a88f57095a3f1c07640ab807211447ab8fab1d863b343f383451f8e3e6c05540ed9d863c641e38f9b0a6d03ae26a86610cfa03b431140a38efa2e0a031cec31a2613cc1928da303da1ecc26589390a0a37dc6ff88c90c3a382c7098293009a3d5c2568b7f1a4e193c26683eb1d9a1f9c4a8872f1c6a16ec1db85490e0208e40318fc71f36015e7cf8601068a104a027c16f093901362568b7d0146344c27983251b4607b43d984cb1d8638d40f9857b16fa2de47ab84ad170e2dfc70589390fda18740268fab068a2ce41ae8b831e3237dc17c82931bfe384c3bd8ecd078e08a40278fc71db63b8c02b80eb00c20a0a075cdb7084a039c7908f9b1161015e761804d16fa12b45c38b3906ba0a4c71a8e0b1a260c946d181ed1bee37fc709877b1d9a2dfc1148edb1dc63f1c27987b3099607cc49c87ed0c3a3c6417c8b83078e0d147d58b791eae00c40738f211f3622c2026cb7d095a150402684510072015c5c1404d97063b0c2568b7d0a820a4c71a8e0b1a260c946d181ed1bee37fc709877b1d9a13cc49c87ed0fce1ecc26581f30c3a25446938661035619544378b7f170e13e45c081bb0be616d436a8773009a03ac76d8f57083a204439f8f230321015e18b85670e8e02b425b857b0afa2fd41e08439119e015c21d843f06320eac1d08b91059209120c8c2fd09463e6c3808f190a763f1c0c842838afa0a0a1a9c1a1013a0d4a051c0a3170d15065c38b1f0fd6225c32d877e84532e1c5268b3907c21cdc37a8ae904520b441d98725114e225a27cc7370dea0b4427c453184621322205cb7f159e225420544599896116228cc3cb0c0513d638082ef09e9145e18b802889fb1c0427ac2390993202420944c783f2384a262c8c511861c62015c02b04c912b62bf8b8483133cb417e8188895322241a744a385fa1e1224ec1651101120e12683f910ae0fd222ec5f30b6910de2d6843688a70a4c1f540e99c6a03a2223c7b90e1e1d04421442b8c9e349c6898dff001e1312214cda303f237dc4b04427946a16ca211c1ad09450fc600b83f0880b184c42e43f1803e161c5e8873887c7029c04443e18ffa261c23743d59bee382c149866d0b750efe32a886b0c690cbe1828655065e0c6a1a6c98b11a90b7e2f288a88417082c43841b9852e0b7a02fcb810a62017c1a681b8861b0c345c043bd9a2607b41928da2876b0a2c3f1438196721db43b187fd07010a0e5c0834b096614ac3da86e10852109c1d08282870328d44c081f481d73b6c3dd85f501d508b66fb881904590ba625c82e886030c043cf82d286b70334265432188a6126c48b41c7857e214c0e343018fea21a41a742df9d9a170c77187010fca1f740c842a38c6e0b7a134c5d116fa214c50384c9065e207437f424382a209c446641db96fa1fd4434867f0a8606043a5829e824302742f640e99a260482073cdf710421f9407480e7048504866fb873f01d225a409081da8323148437c86fd0321076e32781da84871f3426a423b88922544225862a846f0a4c71a877a845b0a4c0f742298dea23c2108cda303d31d0428941e18df63c820e6c72905ba0c0a0c8cf9f12f100e65c2803902af15fc5c3403980722e12092c65510de0ed2026cd130e7500e65be8f1917063b645c08df71a2611846ff84f3019a17742658db70072198c11682691c1623241498e13041e1e2417c82111f560d140e68f2d05fa147c71a877b12de170c0268d270be2193c4378325020a131c0b685e316f2368c76281250dba3c843118f350856173c11b8191045208e421188091f8e055a026c22d03c207a42878039170209a45be821111fa29345c1833f090a027442883c1009a00044c4857f080a169445b84a507fa0da40168569007e0d6413883db0b82051a026c04d17062df401c822d07821214428833f03c207a42878a4d17022ba4168852d057e17c40ee827306be0a7c1d7856f107a06941f88242809b2e0c0f081e9045a2df401c8485013a0cfc2878b810cc603040aa874d11ce13f438e836905e616440a38163009a0afc02541e996f20c920f0c03917022df408241d19472236c31041cd949a2e045748663170628c44c08699099e07440f484f511762ce43cc8485039a1cac3d08691121223d20e6c23b039a239445e82d104f107365c08ae9117607343a084c90a261e8447a41cd96f22ce4518879909ea26045268663047623943d282d103c207342b785970aee08941af8003009108ee5c08ae90cc612c44fa879b13f61d5a108cf191a2613cc6fb80cd08c217742658dff04d22324107878905f2382c7098293045a2df401c866317063b645c08db71c6a1dec41b82111a4e17c4327886f14720c9408281dd098e05b42f18b791b463b1409286dd1d9a3c8411d8b7d042200e433181e884773cb4397854905fa159c2bf86231e6a0bec1ff842b046e064411482391f8e0c02108c22d16fa00e45c0856711fa2e0c33a833f090a15f404e83c1096e0c945bc850f034215ec2c881470cbe00fc0e182110c820da417b823b11ca154211dc15505a213e2108c23b0866084c108818484d32df401c88690fea150c1a7874b053e15fc12cca4d0cfd08b65be803917022dfc082c7370636) (ReplayFast.packedGroup 6 0xbe428f8dff00ae0d147d58f570092382c46482250526384c4138e350ef6170c2d882ef1f8e13f2026cb850156344c2798df706b63b0c5c18b7d018e015c5bf8e3503e619543278d2705fa3c641a28fab1eae3cb40668049064a3f1c6d1842b007a04dc4a387ed1d9a0f1c30e87e712a213dc2e1805b0cc2089402640ab8afe2e1a02dc3bb126e182202bcb85018e015c25b8b7d0092089c5c183c10f0202ac01c852502f602b44a284c316f210f4166826b081e016c1ed40ab818e2e0c3be8057818e38d468984f31bee03340dc842b026e1fb4693864f1b4600c42148ec306b607cc30e8ecd0fce25443978649009215147ab8f2d17063c6417e83c70b861c0411c80ab018e2e0c17e8f2d1c6a344c2798df7019a06e421581370fda3b0c693864f1b4600c42148f19078e170c1ad81f30c3a3b343f389510e5e3d5c380823907820124324854509660c5c7e38f9b00ae0bbc41081b70cc102ae2d882ef015506e65be8049044e19544298910836f159c074c26d0859035e2bf8b84818f2e142bf804916fa2e1c1138a4d16720c8c1f08593069e21ba02fc05f0e11030e5c3845908dd01260248b84809b0edc27a404996fa013425680490cc62e1c3f5877e817b09645c340a98e7e018a024c04d16fa12b40248b870cc629340ed404997062dfc5be804d095a2e1c05480bd020a3b6c76182931c6a382c6fb8d13064a368c0f68dff1c261dec7668ee3170213cc1ad80cd126214143f6861d0f4e08ec1a5858b01da15ec024809d0af604145c0834b0cc612f4437858b0a1a1df42be8523034228d43bc88e105a221dc4a685970a5a159c0e0863b0d061b4c2f9831f08f21d141d08463028e1c5c142849509ca06dc44140499f560d145268fc707021cbc056802105fa0f0406183c1004202b45c38a4d013a0c944378663018e1ff44c580a3129a165c296856f0d7214cc1af8049087e10ec32f81470d6e0f442be83b506f5030e48f80d711c22624356861903ea06bc3e68a3b037215cc1338db70ad21594212846b1e32039c26a8b1100c60ea439f40bd895a2df402680bd16fe2e1c331858b038a2e1c06180c701d107162a981da832f159c2918317005214ba074ca4d058902f65bf84ad16fa01342c58b87017a1fac58f82c7053e176a05ecb8316fa2dfc0268fc7032e23842568b871312295430c8345017a344c2798df7019a382c149890f085623242058da31c2608dc76180d703a22e041ad85050c3a3b6c3d3823b0e5e3b3406381f505ca1ab40d7847b10de193c69386630af60bf426281ab1f5606e46db840d01d20edc78c80639e463cb41e385c300c506e61728b810afa0a6c3da83a103ce078c2b841ab9702159c29182010c3e00a405785c50c8e1b420cbcb7f095a2df4026858b170e247c5bf84ad16fa013405480bd1a2613cc6fb80cd1c160a4c487842b11922e1c2028da31c2608dc761835b0a0a187476687e712a21cbc331886f0b160b442cb847b1e5a349c4c5834d1db63b8c0cb8fab068a22ac7e383e517063c64447835f05fa0f1c1ff85c30fca3c8479a81890472132411884e90e7e38d43304197970212cc291831700522e0c1af8718817b162c5c38981146a1de447082d1063902a65bf84ad170e2df4026866316f20e444298acf088e1d0413440a3818602f41d74063907213a429d82390a6101365c184ad170e2df4031804d167620b2026c4ad01520d147d5804d1a2613cc1928da303da1ecc2658ec316fe37dc2ee850501462e0476c836d0a2a38d43f687a708923f1c7ab8f19104e02da051cec31a2613cc1928da303da1ecc2658df70bba14146ff80a3096e12b45c3806301522cec1a28fab078201345bc8f571c6a1fb430e8fc7035602a40318729014612dc2568b87167629341a58061071214ac5be87f50caa11d452f8729170e2cec526806107122dfc0f284750f3e298c16981af0c7e065a0d5cdb7084a064476687e704763c641e38f9b0a6d06460c888a4832f1d8424040a3895a2e1c0318b7d03562df4031886b0caa12b45c380a9167629345bf80ed032e2e041df80090e5217c432681cd0606028c07041ab967620b20cbcec31a2613cc1928da303da1ecc2658d270c9e07e409b8505006212b4054804d1c6a1fb4214861d1d9a1f9c11d8ec302fe0f1c78c4191949a23144618271026a0c2c35e8aa90f9905fe7e383451f563d5c05b40a9864a05fc0268b79015215ec25b83c10f02159c0d080ad0afa103c1a98917038a1ae42318591006a05441ac817302ca0a241648185042613c40cb417f96fa018c0bf865510d621344b3417f864a368c6898d270c9e37dc01e8ec309e607b43d984cb03f204dc282806300620bf4256804d1e5a2de47ab8f1903223c641928da31a26349c3278ec309e607b43d984cb03f204dc2828b7d00c600c4256804d1c6a1fb4214861d05f205fa0c8c0390a1607fc17c822d1f36147c41386fd0b861c0405582ef0b6238d4452417f9d8621ac5c38fc70caa12cc1a582010c1a0c5c17e8f2d1eae2dfc2b3841d0b12187c4088a4d16761ca4057858f1f361b440dc86d71db61bdc2bb8937154503b658b8acb02fd02ae7e38f9b00ad028e2e687c905bd018e5be88d91d86344c27983251b4607b43d984cb12721414705804d095a37dc1498dff1192384c30e80631c6a1dec055804d064a)) (q (ReplayFast.packedGroup 6 0xd45c1813302f63eac12c83451eae3b6441b82291e3225bc7cd803d0dfa1c0429a87c5038a05f4048811e82670c945c280eb026614ac5c18021096600d419f8b79033a067c7d583170cea10740d0806d04a20aba0cfc0351a2613cc5be80eb11b237dc066893106b638d43f6820f0526382c12c83bd0b721dec2838b8316f207fc6d1803109aa070411483451eae3c642108f9b007a1bf438085350f8a07140be8091023d04ce1928b8316fa03ac5bc8035170a15d41e0833f02663eac2b386c509ce136402782710e3210c417286ea82673b647ab8b831c6a0a4c7058b7d01d623646fb8259077a16e43bd8d1309e6033449887ed106e2de40ff8da3006213540ed803d0e0200d41ad820f0a0e08a411c83450a6a06e40be811f01223e6c3e240eb84b22e1c5268b85006a2df407587f510d219541838b790a1e1ca459d8ae9091a17c43a787ad021f08745bc8b83090a0f042ac8379042a031a075c325026609d45c1877d1f560d147cd8f5705fa3cb471a8d1308c213cc0cf8db703a2043c3f682931c1609ac6fb85b90ef6141c78c88610dfa14d40108035127e09642258da3084a06e40be811f01221f1438085c3104a03ac0e0413384ea12cc01a844b068a3e6c71a8d1308c236dc0e8810f0fda0a4c279819f1c163d5c12c8b871e5a349c32783251b46131c3bd850717060bf41328df70cc2070411486fd1e32209401e87010b9606e40be811f01221f142948fab0df20c5c79a84c5026509d601c826a84df3eac11d426d84b22e1c2b4856715d2240451c86570be2044406d86e30e3e0f7a133cf350df2202429c81b904ce05f2134c7c5037209a2135c259170e0992134c17d0122047a015c8c30f9a17142b4802a84cf047c1a2809084cb2df43f5888a84b315fc5c24251807e172210ecb79008a08740e1414d89d219f40a642458e0208ee3e28090846f0b94354400b83b2002a0e8c1d103b108b60e681d881ef03dc4a342299e5a0bf40c8844b0355088e2ca83ee842705bc13a827d044e238a0feca3308e107e63d1875a81ff28fc07f41919db22e040c881ab108a17d20edced917021f540ed41f3897a15cc1bf890683cf1b5415141e392aa257a0f0ced903c1076e4ac884502ad05fe17e817e836317cc17d40a186b20a9c05041338fa604cc1068ecf03610746279862708c107364578933128507167df84ec81233efc04841c19d9e1f9a0dccfc7083506de17c84f68357112428f41918a3a147a0bfc51d0a4104de0fc813682af135c3af414d89b619a205fc0bf1705052619c875281db148c21140e987c22e1a009c97516f90046008801281cf083c3c440e58fda22b43c440dd8b22111206bc2a51126059412840d38b22003604e800c818f21440d240bf811e088c24140b7970e261452a881281570bcc28c400f801e1182054c78307ae12f4056832080db0c5c259879080c71c24222405d87be161448a405797060f042d740498e3e2ba407280dd05b61b8c2b4883c807b3cb417e85c2806b00d40248227111500d65c280350afe2e1a01ac03d16fe00d45c08b7d020900d60548edb1d8638d41498df71a262df401e86630092089c23388531b4607b46ff80ab149a08940ed8e0b1c261dec7668ee316fe2e14110822308ca3f1c0638057015a0d147d58b8305fa3cb478c84f306b607cc06685dd0fda187417c851f16f2212407683c1004202dc2b48b35165a14cc4b683650b22118c1ed867d0fca017401a806302a21cfc26a84251b6e14ac166806d009d02de01e8049044e08940618989131621da055c0c7170a015c3be8b82815300f45be866316fe2e1402b8b83140e031c024822711b6034c1e08b7908ce21243be8ae9044e244c0568b7f0e6e236c0768b85140e0894111822100b615a459a8b2d0e7a14cc15e83850b22118c1ed84370929016e5268265018602fc14f40579d86344c2798df706b6033401e8b7d0092089c0a68b79085604dc28280c71b4600c4693864f1c6a1fb430e8b7f020a3b6c3d384291d9a25447968f19078e13dc77186570b160ec414f834b0966119c4248b831f8e21bc2cb894d01da0bf411280c30ad2015c1e0865716fe281c18b8523032e08040d583930c3e05942c7889d12ca27bc0a440579f560d1405e8b35165a19840738365015100f601e80d7170d01366898d270c9e133201ecb85018e2e0c1e08f1916fa01345c08057149a12cc1a28fab1eae344c2798df706b6033402482271d8638d40f9803d0afe016c59d8fc7015607f40d78300815736dc2308dff0bba1fb430e82f9128a2de46d1842503220f1c05b405b970638d468984f31bee033449887ed1c163c6402d403d9a2613cc6fb835b1d86013471a81f31e323b6c06680491a4e193c1928da3085600f409b89470fda3b341e3861d0f4e25442a280c71706015c0bf404d970a01342bf8b86809b015c063804d096e2e0c1e08049015602b41dd81af04de10b2055cb831c6a344c2798df7019a24c43f68e0b1e32016e7e380c71a2613cc6fb835b1d8638d40f9861d05f20a4c024822500ae0d147d58f57077a37fc709877b078e3e6c29b404d809a055c5c2404d96fa19540638b830782015c024804d077618240d782e504de03a2026c0c717060bf47968f1916fe0db40268ed91d86344c2798df706b603343278d270072003c2ee85050a2a) (q (ReplayFast.packedGroup 6 0x345c0844b1db609645c38f2d1a2636dc23081d116fa1df47d58e3504d637dc2ee88ad068a29343f6851500562cec3fa8869017a0de41a78f190e821d2c3a688611b460a7c2128f57090a214413f867d01ee0a5c01e8701047214d40dc817d023e02447cd87c480570c9471a8d1308c22e0c1358df71c1616e4149877b006a36dc0068b8108963b6c6d184250092016c01e81890056231426a87d50fa63c62015cb83001a2e04024805b007a00d424281891b6e344c6d1842516f238d4230800f04d637dc70585b905261dec12c8b87149a1df42258edb005613543ea87d31e31016e6db8d13001a3b6c71a81d108c209ac6fb85dd0fda382c2dc82930ef60a5c78c40499b6e344c7968b8305fa003476d80351702112c71a81d108c2003c1358df7115a14542ee87ed1c1616e4149877b106e06ac12c83450efa3e6c7d582fd1e5a1f14048811f02fa06e429a82390b860a5c78c402b80420f04461802b0cfa09c404a873480630cdc2918062804702b416680a707b622fc0ba83e2801f0c945c2800d170201242958035066e213c5c18b790a1e003c011865704b22e1c2ac838d04e22cec526819d16fa1fd443580bd06f211d413c898907ee2c5c0d288bd012a00141cb830b06622ab425d849909260b6414d85f30b361b2c02e83df0dae137405c87210dc6015454d83630dde075c4608415082e1c4c36181390665008e12c8b87001e2cec5c18035001a2e040248a4d127e0f045be81830fea21ac0c8400f970600d40068b8108963b6c3278d271a2613cc00787b31b4604dc0188b79009207fc3ed8b851c6a255c41b8b7d11b20f543ea8959007a24bc10789230452008c0068edb1a26368c0188d270c9e003c5bc804903fe2e0471a8957006a2df446c83d50faa112c3e98f188047062411c8259068a008c7cd85cb0b7a06e423e817d010a047c02f826e80472e0c01a800d1702112c76d864f1a4e344c279800f0f66368c09b803116f201240ff87db1c6a255c41b8b7d11b20f543ea8959007a24bc107892304523d5c3808239127e008c7d5806c80932e0c01a800d170212cc02d8259170e2cec6db864f1a4e344c279800f0f66368c09b8031170a2de4287892f066e112c76d8b7d1c6a012432a87f50fda37dc21480bd07f60ec416b820f1246293441b82291e32043c14f8dcd1eae0bfc10680230faa3eac044405b80b6382c6d18df7009a349c689864f098e114c5c1803509e6003c3d98137125e0a4c0f7820f001a248c76d8837045238d43308b8108961f544ac803d04b20d146db8f2d00423c643e98f35031208e47cd82fd0b9606e40be811f01221f142948fab046210740a6406d868a14d412c8f9b04d1008e0068b81170a00d433a81bb0342008c036408985fa3cb44ac803d0e0208e43e9826680b709641328b86809309641328b86801b2df412c8b8701d6003405e898b13121fd440b400d96fa003442980eb0d290036006805b059a2e0c5c280350aea2de424280a710a2012411385950e8609c40a8817507860222024c035001a016c5bc8b850aea143c12c8b8701d62934051838d0091028e5c184850782031c138853d0d71016e5c180eb16f200345c280350aea143c242885106b2016c1c6816f0092089c2ca818f01d628e45be826d0ec9016e5c28035001a15d45c1848510a20d641e080eb147209645c38a4d16fa198c063827102a20f945db83fd02b6029412182f700b62e1401a8b790a1e0774117823506c206fa02dc3f10ad2159c48288130ff61ff44f882630bd61b2c0c788310ae2190c4a94049857e2df43318466801b00d45c28259170e03ac4158039066e2df447e8b790a1e198c06d8b83090a15ec010800d044e1fec3fe87a5022218e41ac804906be0ad409985650abe191433b83710b5a0bdc131874d0e39012612c8b8716fa03ac08887fd0ff62e0c0248b7d04b22e1c3fe87fb078203ac4158039170a00d4287856915f620f40f987370b05012612c8b87006a2e14075882b007202a457489010f4a2e0c1e08049004215ec24284b3066e143c5268b7d0cc618e448380c702a215942af83e502b6188c09781310792204c0a985ad13120a7c2f085a0801b00d45c18485170a09645c380eb105600e45bc80a916fa23f4574850f149a198c23382bf001a0d7c11080d300020bcc29985690af2028c02d89f10b2617bc39b8104801b2df412c8b8701d6198c2338b83013a0f0401a8b85105600e45bc80a9096623f4574850f02d61cdc02d85690a6614bc2c883d1001905ae01a8b83090a0f0412c8b8701d620ac01c84b3170a0cdc2878a4d0c72241c29e80c6826714cc142816b01a504463fe87fb08be23c2082c375030d034e04e8b8501a600d206dcae904b22e1c075882b007229345be8663170a041451c81dd10de17c406d8111170609b401086390b8a0d640b482fb0ca61d92075c13316fa09645c387f50caa21ac0758853095d03ae0998b7d10d609645c3865501d61fd433c8b3b149a06465c2803516f2143c2ba8b83090a0de42cb838d018d04ce099832482f73b6441b819082672e1401a8b83026609645c380eb02f612dc1668485078229345bc8575033e0084295806110fe110404a896d0e6a24141138ae90445067e68984f316fa03ac46c8df7019a24c41ad8e350fda083c1498e0b1b4607b42dc877b0a0e) (ReplayFast.packedGroup 6 0x7243fd88e3015e073c13e404f891200e6068803b0576025c423403781b6054401b815707e20f9447182e308d5007600e8225044e0c7200ec01d0afe22ec0168b87063a26042a687fb0ffa0b442c185a504050076027802d01b60aec00e8b81007200b4023848b0a1e0d2c02e8373170501760ce855b03860c9201ccb7f007229344c08b39146a15fc3b1813303e9013e1f2857f003f05bc5c3401d802e007400f8036807315fc5c3402d806a003406a833f0a1e15fc5c38a4d1672260401c819d16fa0c743b1813310262e0c11383e5090a223c016852b009e26042a686410f4a0b442d2836f073e2212027c04f0a560cfc25c808102560184166839d10fd013e51a81f501e217dc0a8807502d2013c10d80d309b206f2016c57f170e29340068b3913022df440983e51706035418e8227111e00d409987630cc600e40ce850f067e2e042a686410f4a0b443b585a5005a0f045c1402d806a2e0c24283690b5a00b4059815100ea05a4446403996fa035c06a80390afe2e1c0068035063a1fec3fe8b8301da0684055805d026e1b9409081a480bb035401c8035001a15fc5c180ed0156068418e8227170e2ce44c08a4d08d60f9424280d70a1e0cfc07885f706b209340478591028e00fc24d81a501aa00e40068a3516fe143c19f8b7d059609cc31d805d073e11a41b540ed801a15fc5c180d5063a089c5c38b391302293423583e5111e2c5c01a84850ffa1fec33181fd0072143c19f80ed018224d445c80f10bee240c25286bb06b203e2076c00d0afe2e0c06a831d044e2e1c59c8981149a11ac1f2888f006a12143fe80d700720cfc168854d0b26069407684b9057e0d7c481823f12320d02076c57f170e003418e82d10afe2e1c3a6804a81af035401c8035067e00340d685230a4e2df40fe86630afe11f4234847708e615ec28084ff118e2e1c18e80f303521bb43b180ed17062ce411387fd01720b442c987e901a6056c2a683e5162e0274077866303fa035a077c19501de21940898155006a143c2d685c706ce0ab40ae41138b42044c3d085a7153d05760ae814681af0afc42480d71206281c196834113ea17cc512887305ce06bc35d40ef93d603bc08941a981aa00e42918b7d001a2e0c18e8227170e260459c8a4d08d60f944478b17006a12142bd87fd0ff6198c0fe85270a1e0cfc0608935117217dc48180a1094a1aec07cc2bf049a12fc16e809b0d4503ce06a80390a462df40068b83063a089c5c389811672293423583e5111e00d4242857b0cc6149c287833f01e62e1c006831d0ffa1fec33189350b6e1b92079c5f71206028415f824d013603e407989eb035222e4252881e83531ff43fd82d10b7e1682069c663018a034a0d2cb7d0cae003451a81e701aa00e401a850f067e03142bf847d08d211cc4638b8711360c74376876316722e0c11387fd0fd207d42fb824707ca223c0a8890302d20afc05c821b037a138c0d884de829b2dfc023808d01260aec287819d0396156c31e81dc80ab2de402a814c833f00f45c141918e6a026448540bb9706153c12780bb07f1063e5888b86830f12244a4416b82d62e1c5c1812f04f20fe20bacb870fea04c413c873482df26043f4416b9706152c1e283f8818f2e0c24288c3118a0f0406341578ad22cec1f8414d86f6123a0a0c0d5007104c60988b8682732e1c45a87e8826f19040064133970e262c3fe846e81cb1774072413196762432035c8690fea2cec0358b85001a0d3c3a5874d058215fc061406b970a04c459d87f500d60594097873280d72de43a088690fea06040358183055104c652681310afe2e12098cb3b081101ae0358b850fea2cec2bf868f0153154c4c580c280d72e143fa8b3b015201ac59d87f506f204c43a08b7902ca1cca098c7f50d1e01ac04b8b3b06f221a4236892d10ce0a7c3918167058502a6006857f0ed901ae3fa8b3b0152107c34784751312262c14f88010b26121a033c06b00ce0922097ca4d06f1044633d82370da1043e5c1848907e5041634b869b05a903ae346830880a30d540d4805080df1d043a786b280672de415d8b7f008e143c2ab806f0066070a012c0f5005e009446a838a81b723645be40d381a602e206acb7d01aa2e1c0068b39105a2e1206ac57f1709034e006886f084d0316006865504ed02e62b6800c815315fc5c240a38faa028a053c29703aa2092051c9590eb2055a04ac03d1705024e5be88d881131d34200406d8faa078c3ac87d280c71b74316405f8bfe06d202eca350be22ba445d87a5129d00c60188b8480b718ec3724049868a0242019c25b0065008e0498457004500ae51c883e80470504062400f9e5a0bf43e3400d806a09645c3800d17022e0c0118b7d0fea01240078b8304b22e1c01a8b7d00462cec3fa8279170a00345c0802b0a560cdc42784bd074a29341bc81a50a1e06740fb8165038e14b449f841910d101265bc88530e0a24fc0c18466804700345c08035170a003c25e83370056008c02482cd0ce6100c0d7852b074a213c5be88530a5a1d041138513068e1ea40fc4023801a00d45c0800f005612f45c2833708060c445bc852b109e0e9403082cd004621fa024c00f015a00ac166800d170200d45c284bd066e04ac1cd839908060c445c1893f0d4e15f42bd80d502ea1d241ed828680572e0c17e800f006a)))) (q (q (ReplayFast.packedGroup 6 0x2e1a040c64b170d01fe3178b8680fb0b045c3407b930a2e1a039ca59170d01a64c38b8680cb2be45c340638ffa2e1a030ca4d170d017658b8b8680b72c7c5c340598ff62e1a02bcb7d10de0e52029c7670f6d01462bf8b848037021c0a34017861a005c00d829c806701cc277402d90de2ba45268b39101a03fa012c74103c9007e59c8ae70ce1004e0508b7e80170b445c3400796fa0094009802d16fe122c07880930afe2e1c0058a4d00660094009802d16fe122c0788093011a15fc0058b87017a0d6452682bb008e143c00380af044e13ac1f2801f08d615a41ab85330502164403485c5170500ce45583e505622e0c0198056804b11f4012402b87ca242c03e8064804b2e0c2bf8b87149a001c012876300b61d340284025805a002c2bf8b870d92293415080330af6122415d8013004212cc1e0857d00a615a4015881305160d6439a81850082101c28d802480a7004c259802d08f615f41e080850af60aec4378007015e171429984330082014c2c8869d028e07a43ec40338576059444f856f0e6500ae2b48579044e1dda009c033000e004c437866f020e2e040b6802d0d1a12ba009c013006621bc3378b81005628e402c80890afe2e1c02e805900262e042f8886f0e36045a02ec05d11ca247a02ecb810be228e424f84b10246040202ccb8115d101563fd83b080a7068c02940518c761d8c372832d0b8e0c3a017cb7f04060234287804705e607ac1ed8147005e058c2e940338afe2e0c1e084b7170600b406582bb0912025c094800b00aa0184455400b805a0f6400580cb006601445808af91706122404b84b7057604a403040518afe2e1a019c05d0afe2e1a005c00b00ba15fc5c3400b800e0434016800b0afe2e1a005c86f13e227cc4f689890ff60b440ef85e90d161b2a003c57f170e014400387fb001627b41f6829e8017002c5c140239702148c28b400b800e00b42bf8b871f361fac2bd87f5044e0aec1af838300a2349c4998013115e24e46db800b0526382c6fb85b903de083c47d89231db62e04437847b1e32008c003802d0afe2e1c3f58227057612243fe805111f62e0423d8a3507da0b442a98711126a0f9401940239e5a12cc1e082fd032e218471a8fab0ef60d1414b803d040a14d401181b902fa047c04887c5031201b426a82111051013e4b6828f0ad21dda011c0211b96373446282190cfa087c2e28359014a008c2b28b908067223c48140078afe2e1c02e8051005a19bc437846700fe00b42bf8b8700a223ec337886f0b3e2e04061856908ce018c0f88b39166a04f409d83e50b3a28a4027851b0a4e01ec1ab82b10586043c5c1816705ee12241e0896d0af61cd40198185000e1a4a027c9ef0afe2e1c016805111f62e04061847b00c607c459c856909662e0c02788df005206bc2c0865d00b1013e02888fb17020f044b6802d091215fc5c3866f08ce2c7c027407f8d1a1b3203dc66f03e21ffc2334063989a2e1a028c051096e00b4065857f170e0aec5c184890782025c094806100ba15fc02888aa80c32e0c04b82bb015a2e1c44f82710bb2054400f843480a300b42bf8051170d01662aa887680ab00b45c3805187ca032c58f82b117060aec24483c10e6609fc0c88254809f0f94364819110960b0a01bc1a301a21842009c0130afe2e1a00ec6dd01e9004e5c1802d006e010400e84770026013c02c8a390cde0aec04b848908fa03d4031403780b2007423b80db006e00b415d80970af612240308387017609c41fe82f700f61fec3fe826300aa00b424480db012e0aec2418357047a11cc02840558ba6015404188b280ab15f401680db05760674129814d05160c1402a407b88ee00b424480db003a025c15d8061070e09c41fe8483149a04bc29e815702a211cc03f407583f60aec284837b059e1d242fc4061803a11dc01b802d149a12241ed806101b62f8411382bb012e09c40b282490ade0172030c3fd00f611cc09a4059803a11dc06d8037005a0d5c15d8097149a15ec244857d08f62e04259802100c201641ac8051044e0f6c188871902ca09242b7805c80c32e0429580db05d60d241d083db0455017643785430c0d0146129838702c609c438c814700f60ff2027c02d0576025c24480cb096e02b40948435015a0b3406d82bb012e0d64093815102ca084c1f28248802715fc3fa8b3b0186013c009802d1706122423b850f10a20142027c9f113da27a4016801d08ee2e0c244801310d619bc04b87f51676013c5c0834b0a5612cc035805d1702218c363843480bb0144288805d17060164138816a80bb0bac09788a1021e027c20840519706025c3fa8b3b149a0de40ba88a10aba00e2027c32913d2004c0168b830912025c23b804f17061fd459d812e809f228408783f905ee02642ae80390a221a5c16a4039857606741c6883280271fd400940378afe00b41d6866f06aa15ac30b85f306a22e04068803b02aa036c15d819d007200b4068805102aa11dc0b2803716761fd45c180a906f2025c0c3403782ca00b4068805108ee00dc11a8233030e2e0a01bc165005a0d445c080d100a2055423b801d057611a4239804f0d922e0c18d871914ae020c01b404f811a054401b815714aa0b440544039807219bc2b586170be619ec0278b82807305345c1809709121ccc07a8039065e0c6c1f280fd0d9e) (ReplayFast.packedGroup 6 0xf9406a8b79111e003445c807b01822e140d0857b006a12140718005155222441dc803b11da06cc47988f711f2004a01dcb8307ca03545bc888f00ba00d45c28b81015606840038485001a237c01d8101031e0d6447582bf028e164412681a70412126c04d81d30db60cec34f403b868623a2018c3dd1706003408f80b707ca035403d8061025e089c447805d026e2e045c28523006a1abc44a88f311f21a8435282bf1092026c1af814d002e059c36d8692804f2e0c1f280d5111e00d45c280ab0a4606842bd84850a1e237c2fb8101031e0d6415a814701ba09342be803b09c6136433b83690c8a0fa413d4013864e004c0d182410d0d004e5c08b850a4600d45bc850f01aa11142be816d09ce0524148829506b2009c0c54009801a2df44378655023e2ba40708013013e0f74226863b015e049403080b900060f4c28188bb152e1cac0568377006a2e141928b790a1e043c06a8df701ae15840938931007e0a4c0f7820f1c6a1dec2838f191706368c0338d13090a0274018800d023e2ba40708013013e0f745be812500c202e404288bb152e17c400f886f0caa1d3439b85bf001213043ca881512ba129a018c14f000202ec2c88ec51f360f1c08686fd005e1c0409087d303c617d426a8ed9084a17dc24d8db7059a22fa009cb7d17060c945bc8067006a004c062803102aa1cdc004809d0f2500c60068b7d10de195400986d7089a18ec062832516f22e140d0812515d217c451f88bb1706019c01a808f018a003408f8ae901c22e0c5c2825f12c6040c33b803b0062053c2c9885e811f12840478b7d0caa0152047c14f0062068c24d4031800202740a34013801a047c57480e116fa0494437815303120504009891d04be04b405480090016048a009cb8503120504291800d1176047c574806116fa04942bb8aa30e4a1cac0708153000a28fc01a832516f2143c5c18067024e1ec40c8807d006221f427180e9011e18a43b284850af615f4009403183122ba400688bb0f6206440a08b83064a2de45c2818d006202ec46f403196fa21bc57481890be21ebc32a84c1001a22ec08f8061024a15dc55187250f6205040708153006a2e141928b790a1e007c03e815d026e0634000811d096a272c48d87d1031e1644018803b0385064646e8008831f00d45c1848507ca035449480be831b2df4437800b0245062600688bb023e2ba40308b7d024a15dc551872b01c2054c0028a3f064a2de44378067024e2e1401a85750f3a0d6401a8b7d0d8a138c1a782270ec9047e08f825c814b047c052406b823e01aa098c11f0261015608f8054803f047c00f4139823e04e20bac11f02e902f608f80bc81e7047c07940b7823e02da061c11f018503a608f80e8830f047c4204185823e12920bec11f06b902ee08f80ba8167047c0594015823e0052056c11f015902a608f80a882df047c495416d823e0292050c11f0141027e08f809e8133047c04c408f823e023a0b5c11f149a2e1a046c11f011901ce08f80728097047c0254089823e02220b4c11f112d057608f881282af047c3884087823e021a042c11f0109053608f8769170d020e08f80828103047c040407f823e01fa09ec11f113101f608f807c8017047c005407b823e01ea034c11f00d1019608f80648277047c14c4063823e018a09bc11f031d018608f806080bb047c02e405b823e016a099c11f08e904be08f846e80b3047c02c4129823e256a033cb85001a019c01a412796fa047c14c886b0247047c030800d04ba0d3c03980e90b2500fe06a8df7007e368c091811f1082382a091c3bd0b7100fe06a8df71a2607b42dc811f00c2003412e8e0b16fa0a640748651102d00ee01d803f0069019e1a18337089d00ce033803280732de42ad8038809314a44b8804900a104862518b82823f15fc5c2411b821600b208bc74110de0e52089c351129504462d4885b003a25aa04acf9b0e020814017cfab1f360d14017402d9e5a25bc04a81b70059043e0038f56821b3c645c182fd12ed015e5bc874100ad042e70586e8802f2e0425e8016820f0bc41fe40f596f20aec0b186d881df368c0c940e18e3e2aac1d3860481bf0aec0fd87f081a70a2c3ef402d8dfa00b2017c535005d00b629a802c805f08ec028402d848a0142004c0ef170a2df45bf8b83090a21441e080d3067e2ba42f581550cd61eac0c6886f0e9a002439587af098200b415f8b8307822dfc19f84850126025c3df8357005e018408d876f10aa1d9c0708a7514e60bdc485402f96f2011c2878203005e0bcc07a85a90b221adc06f402d801a05041928a3f0e2a15f45bc858f0ff215ec4658013044e15c4140810b0ace00b2069c0070bf62de2028c0d300a206e2080c093120503fe2da8110807300e45bc40dd81ba2e1202acb7d00aa2e1a07ec54b025e2e1a07cc56311c62e1a076c3cf01d900de1aa803681e709945c3407380e60c8a051c0a303b501b603681e081df15fc5c240ed85ee0ff2069c0d302f9035e06a8df71a2613cc06640d380a2047a016c02d170d01ae0358b86803f007c5c340bd96762e1a05dc6f5170d02ce2d58b86815b1a645c340a9903e2e1a052c6c3170d028616d8b86813f24045c340998a7e2e1a047c547170d00260048b86811b183c5c3404b80962e1a044c89f170d021e1d98b86810b133c5c340838a7a)) (q (ReplayFast.packedGroup 6 0x47c03980e90745006e002801700ce025c5be835105760164044801b004a0004005800516fa000439383cb091221b41388107007500a60908f1900d9009600280170226001400380db16fa0d4400d82bb044e0e0c2bd852b012e12240b180510ba61c5c1ec857d016a0e8401284ab08aa125c3e580d90009009614581768037001c002822700ce0d2c04b84890576010400d800100f6014412081470b52216c045801d0caa0b943c3401b800a016403187270016164c436868d0095005e002819d0a560d2c00d8b7f01b6025c15d8b7d0042005c1138025011212cc000831100161c6439b8028804b044c0b181990ba613ec3734017800a15f41a883c10966036c010857b033a14ac1a5801b16fe025c24482bb004a157c5df8905010600d41c7802b0e6610ec20382f710f6059438c80a5002e01d4556820b1721009600380050552032c5be8183096614ac1a5802502c6059408985c5062214cc01480af10de03ac2334025800e00141e0896d01b62df4154818309660d2c1a882bb0e6600e4002819d16fa009406f40398ba60f6c188813507ce1e5c43784fb0b3a00e200dc00509120d4415d8335008e006c113822107b60904179890b170a0674287816b008605a4099856912761f0c2e2401b800a036c04b892500362e1400280db05760e0c2bd823f07320e6c03e857d1721006e002804706a20aec1928b85033a0cf422d80f50aea0bd4120801a80fb04fc0024067800a001c06487c1079a0f2c1ec83db00cd01a6031866680cf0014155805182720012022c06116fa04ec05e80990089013607d87411b4501160028045170a2e0c04988890782025c24483f507f2061c002843b087e0bdc5bc82bb0af61ccc0b28271000601042bb80a50a2212442be8216808b2df409d834e807f3d5c003403b800a05440a18622806b1cd407c86c0806300145be8007170a2de42bd8097027621a42548489017a04f440b8175000209c442d869d0fb100be36f800e804f0afc0ca401390c2004a006c86f0019005e00282b7040e05140694013807a0252003c00716f20c92003c007170900365be88530e821302004cb83079a02fa002c005044e2df432a800d023e015416b807d0185001600280d51bee035c2b08127126200fc14981ef041e38d43bd85071e32002476d8297021a2e141928b79021e009c1928b79024e2df45c180d510de1954030800d023e03a400b80b70b26130415f83c100262e140038035090a035c498803f052607bc71a877b1e32002476d82971702143c6d180671c1637dc090806d0b76013404e84b908fe0ba42c883d102c604243e785d2804f1c041be802e802f2df4030800d023e03a400280d51bee035c2b08127126200fc14981ef041e38d43bd85071e32002476d8297021a00d45c0844b170a0c945bc810f003e21bc32a805d002e2e0c09380d5064a2de41f28005006a37dc06b8561126200fc14981ef041e38d43bd85071e32002476d8297021a2e045c2810f00ce0afc1af86bf004e035406b8931007e0a4c0f7877b1e323b6c14b8b81006a2e146d18e0b1bee344c090806d0b76013425c812b1b6e109406387d6804f1c041be802e802f1304233859300ca22e40c286bb01520b747cd86fd005e1c0409087d30bea3b1437988f30d41004e5be8061001a047c074865500aa00145c2832516f2001c01a8b83090a03546fb80d70ac2049c498803f052607bc1078e350ef6141c78c80091db60a5c0868b810896143c0878da310de019c705800105e60f2c0a7859307fa130415f835f1f361bf4017870102421f4c03685f50b763b14026811509720ba4009810907ca223c35f881b008a1892009cb7d10de19542608859109217a400280d51bee035c2b08127126200fc14981ef041e38d43bd85071e32002476d8297021a00d45c0844b170a0c945bc810f001a007c0308f9b0dfa00bc38081210fa617d4762859911e623dc47788ed023229dc41d83dd102a221c0b8400596fa1954030800d023e0014009822701d20e8a009c013000a00d45be8b83170a00245c080ab01aa0c945bc81a1001a007c437865500ce018408f83e500ba009c02a80e9029e164c0aa85e90b3213040a388f711de0afc04e824b10da05b436a87e080272e141928b79021e2df406a8df701ae15840938931007e0a4c0f7820f1c6a1dec2838f1900123b6c14b810d1c16368c01a8b83170202ac24281a1000e019c030800d023e05741ec847f009a16ec03681210e020df44378655000a01a42c984c110b2007c1a28055002a21b436a87e10d12077c7cd85cb00a2024429488070d0223dc4778a76800b003408f8b7d016e22e403d800917020c945bc801f0caa019c0308035025e089c01386af112a23cc47b88f9000a2aac38f8aa315c2023435286a101360afc0b6814c800b019c5be832516f200245c0800d023e02dc03d8061025e089c01380350d5e23e447b88f3112a2e0c1f280d5111e01745c28523003e21bc32a8031183218dc00b806716fa0c945bc80091702003408f80b7004e00d403d86af11f223dc47988ed112a2e0c1f280d5111e017445c8b85034215ec242801f0caa1b5c1ee87e1000a004c0d940178d4a1a8404d82bf029a0d7c0b6801705d900c60338b7d064a2de40048b81001a047c05b807b00c204bc1138027003e21bc32a80311706) (q (ReplayFast.packedGroup 6 0x12400782b28017001c0028b83170a0004407800916fa21ac1df804480032e1400b800d001600245be8005019628fc2f887410ea22de400081a10b51002e5be80170e82000c004801316fa001478c8e350196349c49980cd002e01340728b8305fa3cb4430800d0ace2e142ee87ed03062de40d085a900020c542f8886f0e9a0084005810b08ce1a3407f400d970a003400a800516fa00fc00980031706003471a80cb1a4e24cc0668017009a17743f68f19104e00f407282fd1e5a218404a400d80060acc0028b7d007e000c0098b7f1f5638d40658d271266033400b804d0bba1fb40728183170a3c645c1801916fa00145c28b7f067e005c5c184890036018c00f800516fa060c5c280f50019007e2d4800105e6163446840199f360d14030801905e616a407a808102350066009800516fa00fc0018b7f1f362e0c1e08b85067e38d40658d271266033400b804d0bba1fb407284891e32242c2d18131003200b200dc00516fa047c00b8b85170601cc07e801b0b5203d403080e90b19006e0028b83012e1dd200bcb7d10de2df400180050026060c26080cb1a4e24cc06684cb1c6a2e1478c8b83100a04ec49887ed01ce007c2d4800100363cb417e88610042042c07d8da3002e00545bf4021802200fc0018f9b0dfa2e1478c8b83052e00f43808095009219d4017401f96fa001400980cb1a4e24cc0668805027624c471a87ed170a006c00f839501e9007e009803f00063e6c78c8933019a132c49880e717060bf479688610dfa2e14413803d0e02025402481a1001e006436f401b830613045be80050012032c0c18a3f0d1a18b200cc0131b4203ec71a810a802b00545c1401796fa002443785f100d20c1400b814e802b2df400a874110de0e5200bc00916fa2ba43a0872500a6021a00ac007000a004c01f801100122df4001848b07821bc46938933019a21bc2f882fd012e38d4796833f16f2368c07a82bb0caa011c07d80150222039433a82f3071e0184098810b02f6025401e82971e3100560098933019a03ec2ee8e350fd9004e6fb80928023000c76c40099702000e0798b83000a0c945bc801b0012007c0c1805516fa21bc5c2834b0966000c29181a110ea008c2d480010022146417b88f100c6167c233887b0209000e002803f07820bf404b8e35002a005c6db81d91bee17743f688ad0012231400f80cb1a4e0c946d1882901ee141c5bc801b16fa060c5e1801300c6119c78c868d0032018c004886f000617c457483090c5a16d40578631126e249c01a85770142110a00ccedb106e0a5c010897709aa02540b7803c8027001401f82fd1c6a005400b8db703b237dc2ee87ed115a0024462801f0196349c1928da3105203dc2838b790036004c0028b850afa0f04259801f0196349c00b8db7064a368c414800916f201045be886f0d6237dc71a834b0032231426a813b05ae00c2009c1c100423b6c01280bb1e323cb4009402596fa007c0c18055064a2de4478801a804300fc05187d502fe0254014401f800e00145c282a91705006e0028b8500122dfc24580f0802b2df400488c5002e36dc08b80ef104500265c18007000a00945c2834b16fa21bc00485230036001c0028b85002a060c154401b8efa12cc15483c1062e159c1008719085e033c0c188750b5215f430a857b02e602bc21f84ef0da213c403b80790fe6052c00d8b790b22057c15c826105c1006e002818310de1d0405980970d0a058200ac00516fa018400d801510de009c04b800909122e1400f84d302f2058420e83c1062e159c13881510eaa02c41fe401f800e00140128b850b520aa200ac007000a2e145be80090e822de40d080250b520aa2004c005004a01842448b8516fa21bc010811f003e006c074809700561d043a5874d0b262de400a80731172019c1f2813700ba089c41a86bb00121aac5528aab1552051c02f845d006d00ae0158007000a2e140c182a88057001c0028b7d00c2008404b802509122e1443780550302009c113802b00ce022415483c104e216a439a805100660052015cb79064900860038005004a01842448b8516fa005c437802105520f040c185a90056001c0028b7d0e822de45c282a9004a16a4068802110de058c1ed86b101e6174a015c4e112421a14113809706b21c5c127816102c60f940a8827116f2056c02780ed04ae1ad2012c005000e2e145be886f07961f04693802b01e637dc01c8007000a2e141e587c100c203cc000848916fa21bc08f80e90b2601fc15f802500aa06040a7822700e20f940198156807312cc15482fd06221c640358039000e00145be886f170a0aa435880970112015a01cc7f9000a00fc71a80171b6e073411685dd0fda22b408585071e5a2e145be874116f2059478c806f10c23b0c04a83c7033d004e0538012806726e44de83ec805700040308b8506962df429184d1015614645bf82f7005605640be875d150a222443d828c80572e141e580ab0a322dfc1a584d103360c4c000806106b200ac0028b7d002e21bc08f80e90b2601fc15f802500aa06040a782270eee1c5c03281670e5a29fc54487aa8057001c00280970a462df443784b30552159c38c81350d620f9c0194025800a0afc04b882f0e4e03f404381670e61006e094805b02d1005e00b8b790649005e5c18b8500c22df432a80170036) (ReplayFast.packedGroup 2 0x3800916fa00145c28b830002203c24483c10f7a025c1928b790576000c0238655003a18b2001c293000e0014008803f0006004c78c800b17062e14000880f1a4e24cc06689311c6a1fb41928da301f6042c14b86df02421c045bf8f9b1c160cac073810d0dfa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40004a00010000000008000a0000000080000100880000004a0000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40004a00010000000008000a0000000080000100880000004a0000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40004a00010000000008000a0000000080000100880000004a0000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 55, 58, 87, 91, 100, 123, 157, 159, 175, 212, 229, 231, 234, 250] 0x40004a00010000000008000a0000000080000100880000004a0000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j7.mp hpred)
