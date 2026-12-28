import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1be33c4784f)) (.fork (leaf 0x1da1b43284d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1101a7) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1d2394628a5)) (.fork (leaf 0x10f18d) (leaf 0x138840))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1da3ac728e3)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1b235c6a859)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x105e04262))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x15a29416825)) (.fork (leaf 0x1e22c4578ad) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1b62744d893) (leaf 0x1408d0))) (.fork (.fork (leaf 0xea1b432825) (leaf 0x122814)) (leaf 0x2023045c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xee1d439853) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x4f01e)) (.fork (leaf 0x1da2c4568a5) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x13a2644a893) (leaf 0x12c651278))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xc0d7a2f2)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1c23746a89d)) (.fork (leaf 0x1021fc3b85f) (leaf 0x110619430))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2023e440879)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x14e29451883) (leaf 0x146685508))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xdedb624c)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 13 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0xde19c2782f) (leaf 0x12c828))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x10ea1b)) (.fork (leaf 0x15e2b45582b) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x16224447889) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xb7d68236)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1be36c6985b)) (.fork (leaf 0xfe1ec3583b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xba15426845)) (.fork (leaf 0x1e22c456831) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x142854))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x124898)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ee3646b897)) (.fork (leaf 0xfa1d439865) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xd212423809) (leaf 0x12620c09803)) (.fork (leaf 0x1622bc4782f) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23a4728c9)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x133e604be))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xc7d8830e)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1d639c728e3)) (.fork (leaf 0x1922a444809) (leaf 0x115623444))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1622bc568ab)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x2023c4768b1)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x128820)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1c2344678c9)) (.fork (leaf 0xfe1bc35867) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1d22a452889) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1ca31452865)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x11a804)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1b235464859)) (.fork (leaf 0x1021e43a869) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1622b41882d)) (.fork (leaf 0x1622bc48831) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ba2744d88d) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x123896)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12f82e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x79072)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13065927a))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xc4581300)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x14624c41803) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1ee35c5b897)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1de39c678af)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x102169) (leaf 0xe0dba372)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(bitC h 51 0 0 (by decide)),(prev h 13 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b635c698c3)) (.fork (leaf 0x10a16f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1762bc5588b) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ee39c71867)) (.fork (leaf 0x340580a012223846010) (leaf 0x128649276))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xbcd722e2)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1b632c4d85b)) (.fork (leaf 0x102a03) (leaf 0x10de14266))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xba16c2a853)) (.fork (leaf 0x16a2cc51833) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x10f1ed)) (.fork (leaf 0x1422744c821) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xdbdb024a)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x103175) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xda1341680d)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1b22644b889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xe619431823) (leaf 0xcbd9031e)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1da39471865)) (.fork (leaf 0x19626c45883) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1ee39c6b8c7)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14785e))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xe7dc8250)) (leaf 0x1a233c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 12 4 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(bitC h 57 0 1 (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 15 7 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe21bc3584f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x10613d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1722a453889) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea3b472865)) (.fork (leaf 0x19e2444788b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xb1d5c2b6)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f23646b899)) (.fork (leaf 0x10c177) (leaf 0x107607262))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x620bc1682b)) (.fork (leaf 0x1622bc54831) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1d638c5586b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd1d9c244)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ea35462855)) (.fork (leaf 0xee1cc31853) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x5b036)) (.fork (leaf 0x15a2944682d) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1d239c728c9)) (.fork (leaf 0x1aa2744a893) (leaf 0x13d84a))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xc2d7e23c)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11161b434))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1de33c5788f)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1662ac51883) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xdfdb836e)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 0 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 9 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 13 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ae35469893)) (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1d62ec568ab) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ee3a473867)) (.fork (leaf 0x1a224446889) (leaf 0x126645274))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xb9d6c236)) (leaf 0x3703e0600b916c2a04c038)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b634c6585b)) (.fork (leaf 0x1f61ec3985b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xba16c2684b)) (.fork (leaf 0x16e2d459833) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1da3ac5686d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0xd95ab248)) (leaf 0x10e1c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1ea1d439855) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1322240c809)) (.fork (leaf 0x15e29c4782f) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f63bc768eb)) (.fork (leaf 0x114197) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xc9d8c240)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1d6394718a3)) (.fork (leaf 0x13623c45883) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1722dc5a8b3)) (leaf 0x1ee2fc5b8b3))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xe65c5388)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 2 6 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(inc h 11 6 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(prev h 15 4 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1c234467851)) (.fork (leaf 0xfe1bc3584f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x11318f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xb5d64234)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f63746d8d3)) (.fork (leaf 0xfa1ec3983b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xf61cc1d833)) (.fork (leaf 0x1822c456891) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1422744681d) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xd5da4246)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b235c69897)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x640a813024043084)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1f23a473869)) (.fork (leaf 0x1ae2644b893) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xc658523e)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x2023846e8d1)) (.fork (leaf 0x15224444809) (leaf 0x114621440))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ea3945a8a5)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x114a27)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xe2dbe37a)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 14 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ea354698c5)) (.fork (leaf 0x1021c434851) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x5)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16626c49883) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x11d88a)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1c23746d89d)) (.fork (leaf 0x1021f42e83d) (leaf 0x134838))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xea1cc32863)) (.fork (leaf 0x3643c85b0b416628849032) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1822844e821) (leaf 0x145683504))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xdcdb224a)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1dc39837) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x13a2540e815)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1b22844c889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xcdd94242)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1da3a4728a5)) (.fork (leaf 0x15a2744688b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1b235c6a8d3)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ce2bc53827) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0xe95cb252)) (leaf 0x1be33c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 89 [90, 91, 81, 73, 121, 25] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 12 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 8 4 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 16 3 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1da1b42682d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ee39c6b877)) (.fork (leaf 0x15229c52889) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1d239452865)) (.fork (leaf 0x11518d) (leaf 0x11de34270))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xb0d5a2b2)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f23646b8c9)) (.fork (leaf 0x106a0b) (leaf 0x106605262))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xde19c17827)) (.fork (leaf 0x1822c4578a9) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1b62744d88b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd0d9a244)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xea1cc31833) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x5702e)) (.fork (leaf 0x1da2c45682d) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1aa2644a893) (leaf 0x12d653278))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x11e80c)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1021fc3783f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023fc4087f)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1de3ac738af)) (.fork (leaf 0x15629c51883) (leaf 0x1448d8))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xdf5b736c)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 0 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 9 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfe1bc2782f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1161fb)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d239c71867)) (.fork (leaf 0x14224446889) (leaf 0x125643484))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xb8d6a236)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1f637c6d85b)) (.fork (leaf 0xf61cc3583b) (leaf 0x1338b6))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xea1942a845)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xd85a9248)) (leaf 0x3883906a0cc19031442044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ee35c698c7)) (.fork (leaf 0xea1cc32855) (leaf 0x130830))) (.fork (.fork (leaf 0xb214424809) (leaf 0x18620c21803)) (.fork (leaf 0x17e2bc5388f) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x10e1e9)) (.fork (leaf 0x110197) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xce19431843) (leaf 0x120810)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ce394718a3)) (.fork (leaf 0x15623445883) (leaf 0x1368bc))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x17e2ec578ab)) (leaf 0x17e2dc598a7))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x2023c4748b1)) (.fork (leaf 0x1131a5) (leaf 0x14685c))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0xe5dc4250)) (leaf 0x1d633c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 11 4 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 15 3 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1a233c64851)) (.fork (leaf 0xde1ac3382f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1d22c454889) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x11018f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xb4d62234)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1b23544c859)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10960b414))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1822c4568a9) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x17a2844e88d) (leaf 0x1418d2))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xd4da2246)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x610a212422843084)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x16a2744a815) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x10aa13) (leaf 0x11f80e)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x116a2b)) (.fork (leaf 0x18628c41803) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x17a2d4568a5)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1458da))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xe25bd24e)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 10 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 14 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b635c69853)) (.fork (leaf 0x1021c437851) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ee39c53867)) (.fork (leaf 0x13625c49883) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xbdd742e6)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021f43a85d) (leaf 0x10e615266))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xf61cc2d853)) (.fork (leaf 0x1762dc59893) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1131ed)) (.fork (leaf 0x1c22844e891) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xdc5b124a)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xf21dc39837) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb613425843) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1722644a889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x121892)) (leaf 0x1161bf)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1378be))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1de3ac678cb)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x129822)) (leaf 0x1de3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 12 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 8 1 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21bc3382f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1622a452889) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1da39462865)) (.fork (leaf 0x19e2bc4788b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xb2d5e2ba)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1021e43b869) (leaf 0x132834))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1822c457831) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f63ac5586b)) (.fork (leaf 0x17a2844e89b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xd2d9e33a)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe618c29833) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x6a054)) (.fork (leaf 0x1da2f45682d) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1d239c72869)) (.fork (leaf 0x16a2744c895) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xc357f2fc)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x14622c41803) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1ba3544e895)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1de3ac678af)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xe05b9370)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 9 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 13 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b6354698c3)) (.fork (leaf 0x10116f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1762bc558a3) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1d239c53867)) (.fork (leaf 0x1a228448889) (leaf 0x13b846))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xbbd702de)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1f61ec3583b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1762d459893) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1822844e899) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x12581a)) (leaf 0x1151c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1ea1d432855) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x19222424809)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1422644b889) (leaf 0x13666527e))) (.fork (.fork (leaf 0xd619431823) (leaf 0xcad8e240)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1d639c718a3)) (.fork (leaf 0x19623c45883) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1be35c678c7)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xe6dc638a)) (leaf 0x1be344678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 12 0 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 15 5 (by decide))⟩,(up h 103 [104, 101, 111] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e234467851)) (.fork (leaf 0xde1ac2782f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x15e2b45588b) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x12223c46889) (leaf 0x13a844))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xb6d66234)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba36c6585b)) (.fork (leaf 0xfe1ec3985b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1e22c456891) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x13a2544681d) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xd65a5348)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1be3646b897)) (.fork (leaf 0xf21d439865) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1622bc5388f) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1d239c54869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xc758723e)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x202384688a1)) (.fork (leaf 0x15226444809) (leaf 0x114e22442))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1de39c578a7)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x2023c4768e9)) (.fork (leaf 0x1ca2d452825) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xe3dc037e)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(prev h 14 6 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xf61dc3a873) (leaf 0x12e82c))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x7)) (.fork (leaf 0x15a2ac5288d) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1a62cc49883) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xbfd782ee)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1021fc3d86f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xf61cc35863)) (.fork (leaf 0x1141b3) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1e23bc758af)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x145e84506))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xdd5b324a)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1422741081d)) (.fork (leaf 0x1822c4578ad) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1da3ac5586b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xd219431845) (leaf 0xced96242)) (leaf 0x2023045e8b1)))) (.fork (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x15a2744680d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1be36c6b8d3)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x148860))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0xea5cd252)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(bitC h 24 1 3 (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 12 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 8 6 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 16 5 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfa1b42682d) (leaf 0x12a824))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1131a7) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1d239462865)) (.fork (leaf 0x11218d) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1de3ac738e3)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1c23646b899)) (.fork (leaf 0x104177) (leaf 0x105e04406))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622bc56831) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1762744d88b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xea19422825) (leaf 0x122894)) (leaf 0x202304588a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b235462855)) (.fork (leaf 0xf61d439833) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x5602c)) (.fork (leaf 0x1da2c45688d) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16a2644a893) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xc157b2f4)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021fc3785f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023f44087d)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1c629451883) (leaf 0x144858))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xdf5b724c)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 13 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x10e1d1)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x110a1f)) (.fork (leaf 0x1762b4558a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1d239c718c7)) (.fork (leaf 0x1a224447889) (leaf 0x125643274))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xb8569236)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1be36c6585b)) (.fork (leaf 0xf61cc3585b) (leaf 0x133836))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xda19426845)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1428d4))) (.fork (.fork (leaf 0xde19c31827) (leaf 0xd7da8248)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1be35c69897)) (.fork (leaf 0xfa1d439855) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xa212422809) (leaf 0x14620c11803)) (.fork (leaf 0x15e2ac4782f) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x10d197) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xc8589310)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ce394718c3)) (.fork (leaf 0x11e23445883) (leaf 0x13683c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1da3ac568ab)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x2023c4748d1)) (.fork (leaf 0x1111a5) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x1288a0)) (leaf 0x1d633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e2344678c9)) (.fork (leaf 0xde1ac3384f) (leaf 0x12b826))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1722c454889) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x10d18f) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xb4561234)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1f23646a899)) (.fork (leaf 0x1021e43a839) (leaf 0x10960b264))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1622bc1882f)) (.fork (leaf 0x1e22c457831) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1422744a88d) (leaf 0x141852))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xd45a1246)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x2102202402803004)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e23a473869)) (.fork (leaf 0x1aa2d44e895) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x10915f) (leaf 0xc4d82302)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1be35c6785f)) (.fork (leaf 0x18624c41803) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x17a2ec4e89b)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1de39c6786f)) (.fork (leaf 0x16a2b4548a5) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x105169) (leaf 0x12789e)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 10 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(bitC h 51 0 2 (by decide)),(pinD h 14 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b635c69893)) (.fork (leaf 0x1021c437869) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ce38c53867)) (.fork (leaf 0x12e25449883) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xbd5732e4)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1f636c4d85b)) (.fork (leaf 0x104a07) (leaf 0x10de14426))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xea1cc2a853)) (.fork (leaf 0x1762dc598a3) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1121ed)) (.fork (leaf 0x1822844e891) (leaf 0x143856))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xdbdb035e)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xf21dc39867) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1422644a889) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x121812)) (leaf 0x37c3f8600bf16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1962ac45883) (leaf 0x13783e))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1be36c678cb)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1478de))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xe7dc838e)) (leaf 0x1be3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(prev h 12 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 15 7 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe21bc3582f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x10813d) (leaf 0x112a23)) (.fork (leaf 0x1d22a453889) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1da394628a5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x11f637270))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xb255d2b8)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021e43b875) (leaf 0x10760740c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1822c457891) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xd259d338)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xee1cc29833) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xca13424845) (leaf 0x6604c)) (.fork (leaf 0x1da2b45282d) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1d239c728a9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xc357f23c)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x12622c41803) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x17a2d44e895)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fe3bc758af)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xe05b924c)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(conC h 8 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 9 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 5 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 13 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ae35469853)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1d62b45588b) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d239c63867)) (.fork (leaf 0x16228448889) (leaf 0x126e46274))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xba56d236)) (leaf 0x1101b9)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1f636c6985b)) (.fork (leaf 0xf61ac2d83b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xbe16c2784b)) (.fork (leaf 0x1762d4598a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1da3945686d)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14267d284))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0xd9dac248)) (leaf 0x10f1c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xfa1d432855) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x15222414809)) (.fork (leaf 0x17e2bc4782f) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1de3b47586b)) (.fork (leaf 0x13225c4a889) (leaf 0x13f84e))) (.fork (.fork (leaf 0xd619431843) (leaf 0xca58d240)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d639c718c3)) (.fork (leaf 0x15623c45883) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1ea3946a8c5)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xe6dc6250)) (leaf 0x1a233c658c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 2 7 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(inc h 11 7 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 15 5 (by decide))⟩,(up h 103 [104, 101, 99] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e234467891)) (.fork (leaf 0xfe1bc3582f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1762bc568ab) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x11518f) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xb6565234)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ba36c6985b)) (.fork (leaf 0xfa1ec3585b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822c456831) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xee1a433847) (leaf 0xd5da4346)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1d239c64869)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xc6d8623e)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x2023846e8a1)) (.fork (leaf 0x19224444809) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x17e2dc578a7)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x2023c4778d1)) (.fork (leaf 0x16a2b452825) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xe35bf24e)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 14 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x85)) (.fork (leaf 0x1d62ec5588b) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1a626c49883) (leaf 0x13c848))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xbf57723a)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1348b8))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xee1cc33863)) (.fork (leaf 0x10f1b3) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1c22844e821) (leaf 0x145e84286))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xdcdb2362)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xee1cc33837) (leaf 0x131832))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1622bc568a9) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1b22e44c889) (leaf 0x13866927e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xce595242)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1da3a472865)) (.fork (leaf 0x15a2744888d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1ba36c6a8d3)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0xe9dcc252)) (leaf 0x1be33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 12 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 8 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 16 4 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe21bc35867) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1622a453889) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x15e2444788b) (leaf 0x11e635270))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xb155b2b4)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b235c64859)) (.fork (leaf 0x10a177) (leaf 0x106e06262))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xee19c1b827)) (.fork (leaf 0x1e22c4578a9) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1d638c6586b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd159b244)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ea3746a855)) (.fork (leaf 0xea1cc29833) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x5a034)) (.fork (leaf 0x1da2b45288d) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16a2744a893) (leaf 0x12de54278))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x11e88c)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1021fc2f83f) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x17a2b44e88d)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1de3ac7386f)) (.fork (leaf 0x16629c51883) (leaf 0x148689288))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xdfdb824c)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(prev h 0 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 9 4 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 13 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ae354698c3)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1762b45588b) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x16224446889) (leaf 0x125e44274))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xb956b236)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1be36c4d85b)) (.fork (leaf 0xf61cc2d83b) (leaf 0x10c611266))) (.fork (.fork (leaf 0xde14427847) (leaf 0xa213c2684b)) (.fork (leaf 0x16e2d459893) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xd8daa248)) (leaf 0x388390660c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1be35c63897)) (.fork (leaf 0x1ea1d439865) (leaf 0x1308b0))) (.fork (.fork (leaf 0xd214424809) (leaf 0x12222408809)) (.fork (leaf 0x17e2bc5382f) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1101e9)) (.fork (leaf 0x111197) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xce19431823) (leaf 0x120890)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1d6394718c3)) (.fork (leaf 0x19623445883) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1f63ac5d8ab)) (leaf 0x17e2dc59897))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x2023c4688b1)) (.fork (leaf 0x1161a5) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe65c5250)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 11 5 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 15 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1c234467891)) (.fork (leaf 0x1de1bc35867) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1d22e454889) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x11218f) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xb5563234)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1be3746d85b)) (.fork (leaf 0xfa1ec3985b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xee1cc1b833)) (.fork (leaf 0x1622b454831) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13de74282))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xd55a3246)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2402803004003004)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x11f88e)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x2023846f8d9)) (.fork (leaf 0x13224444809) (leaf 0x11462126a))) (.fork (.fork (leaf 0x106151) (leaf 0x1da394568a5)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1de33c5786f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0xe2dbe24e)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 10 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 2 (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 14 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1021c437831) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x10210418821) (leaf 0x2023e460881)) (.fork (leaf 0x1d62bc5582b) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16625c49883) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11d80a)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1021f43a83d) (leaf 0x10e615428))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x20238440861)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1161ed)) (.fork (leaf 0x14227448821) (leaf 0x145683286))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xdc5b1360)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfe1dc39867) (leaf 0x103e00260))) (.fork (.fork (leaf 0xd613425843) (leaf 0xde13c1780f)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1f63b47586b)) (.fork (leaf 0x1722844c889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xcd593242)) (leaf 0x2023045f8b9)))) (.fork (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1da3a4728c5)) (.fork (leaf 0x13a2444688b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1f63ac6d8cb)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x1298a2)) (leaf 0x19e32c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 8 3 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe21bc2782f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2023e4748b9)) (.fork (leaf 0x1722a452889) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1da39452865)) (.fork (leaf 0x19e2bc4780f) (leaf 0x139842))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xb355f2bc)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1021e43b859) (leaf 0x1328b4))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1e22c457891) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1d632c5586b)) (.fork (leaf 0x1422744d81d) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x123816)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xca15426845) (leaf 0x72064)) (.fork (leaf 0x1da2b44682d) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1aa2744c895) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xc3d802fe)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x18622c41803) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1ea3545a895)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fe3bc738af)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14968b514))) (.fork (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xe0dba24c)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 13 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1b635469893)) (.fork (leaf 0x108a0f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1d62bc558a3) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1a22c448889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xbc5712e0)) (leaf 0x17a2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1f636c6585b)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1762d459833) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x10e1ed)) (.fork (leaf 0x1c22844e899) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xdb5af24a)) (leaf 0x19e324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xba1340e80d)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1722644b889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xe619431843) (leaf 0xcb58f240)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1d639c71863)) (.fork (leaf 0x15626c45883) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1de39c678c7)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xe75c738c)) (leaf 0x1de344678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 15 6 (by decide))⟩,(up h 103 [104, 101, 119] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a233c48851)) (.fork (leaf 0xfe1bc3382f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3f43f87e0fb1e43685d07a)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x14224447889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x11b806)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f63746d85b)) (.fork (leaf 0xfe1ec3983b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x20230440841)) (.fork (leaf 0x1622b448831) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x124818)) (leaf 0x1ca31461845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b235c63897)) (.fork (leaf 0xf21d439855) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x109147) (leaf 0x11620c05803)) (.fork (leaf 0x1622bc5382f) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xc758730c)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19226444809) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1ee39c5b8a7)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x2023c4768d1)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xe45c124e)) (leaf 0x1d636c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 125 [126, 127, 121, 109, 93, 61] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 14 7 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1ba3646a855)) (.fork (leaf 0xee1d439863) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x87)) (.fork (leaf 0x1da2b45582d) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xc05792f0)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1021fc3b86f) (leaf 0x110619268))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023c440871)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1e23bc678af)) (.fork (leaf 0x1101a1) (leaf 0x146685286))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x12681c)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1b235c6a899)) (.fork (leaf 0x1ee1dc33837) (leaf 0x105603262))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xda19416825)) (.fork (leaf 0x1622bc56891) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1762744d893) (leaf 0x140850))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xcf597242)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ea3a472865)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1d239c728e3)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x10d1a7) (leaf 0x1488e0))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xeadce252)) (leaf 0x1de37c6788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 8 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 16 6 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x24da16bce6702e239a216aca410436033a091c0b702450b3610c82a0859338dc71c895b12ba0572163ca41044a033a162c0cf148103265208a7b01910b0e30f8996811b023452042c19b3a36ba0b7cdfd02de37fa15bce87056d0afe520821f01910af6144886e85770dcc22742b99566115a0b9c1731d210ade0b98e8e856b119422c42b394861d5c3148a430caa039c32942af8d56172a156c9cd13290aae30d8767055319f433a42a78cfa1a0452e42a59c6e0f0471c42a3911229720b9ce8b02e63a32150c1b103d506360c68a44817b02f4074815c8247048c0ae428b8516293214fc45314a109ce139826d02a901365278387071e01341de8158853b059c2e786250b950a6e4398af110e10a660c38a44852b1c6c34d878485271f944e18802852311ec227428990f60a22146c2e505ce0552145c11b10a20a2643f815c850f11ec142c08b038d0a0e522867715ba19c2140c0d101a6056213fc9f508ad09de413882902ad09a60e88a870399099e1a6887b10e9046e526884d02362142132c2e305c20552131cead1d7907960f28d1a84c3079468c425f83ca345a12ec1e51a29096e0f28d1282f705ec616425982f630aa12bc17b185109560bd8c2684a705ec61241a18342307a122c1a11839090e0d08c1a8483068460c423f8342305a0d1c1a3180108f60d18bfe8477068c5fe423983462fea11bc1a317f108d60058bf083ab07545d4423383aa2e9a118c1d5174908be0ea8ba2833b06745c441a7834e2de2116c1a716ed06ae0d58b6a830306ac5b4417d96b605f40c08b4c845705f45a4422794761e92110ca3b0bbd087651f8560842f28fc2884215947613fa07bca3901ed00fe51c803e8427094c3d18a4e841f1f0449b420d948a19dc564867483eb17b433a41f38cf6174c32c41e9800e1d6438e878483cf032452041e59a1e000468841e39806176c60241e183062912012ca41018a009406541df80ea01ba0eeca430cb22b1c32b41d797022e0c0dec555148d068e5fa816717ed06866098c15021f17e4522810e8313300c5408c0482ff30bc6188137826e050c5218621148905ee610816d184505e65f18be114fa2efa005c00b17a62f7a005c1d703ba07545d581bf173a06f45c681a716fe068c0bd817f031206840bc800b1d763ae4587400b80162c720bcc179165506860d08b34831306245a1417f82fe2d4a0bdc17b16c5068e0d18b7083bb2eb45de41d783aa06fc0ce8bcf17a22efc5d68bb917522e6c5c48b8114f22e0a0bec17d166e057c59c417d82fa2cea0eacb9f02d62e820dfc19d037a2e2a0cec1bf03aa06740c0817d16ba2d7c5ab8b4b169a2d1c59d808f167107560d58b6c837f069c5bd41bd837a06ac0d18b6e837b069c5be41ab96ca000c5b341a796e605845ba41a382f606745b0417b82fe05ec5a8417f831205fc5a041898342062459941a18342068c75c8eb71619068e0058b1a834305e4594419d82f606045a7417b82fe05ec59f417f831205fc59841898312067475b8eb5161506760058b18831305e4593418182f605f459e417b82fe05ec597417f82fe060475a8eb3161106060058b1682ff05e4592417d82f62cb40be817f1d623abc582417f80162c4a0bec179164105ee0bd817d1d663ac4583417d80162c520bdcb2302f328f458f400b94722c42004c009158a002a0bbc0091586002a0b9c0091582002a0b8c009157e002a0b7c009156e002a003c009153e002a002c00514da001a0b6c00514d6001a0b5c00514d2001a001c00514ce001a000c00114ca000a0b3c00114c6000a0b0c00114c2000a0afc00114be000a0aeca3f147629620acca3d1472295a0abca3b147e29520aaca39147a294a0a9ca330015053e518800a829b2834005414993c6002a0a3c9e1001505164ef800a827b2774005413993b6002a098c8dd001504ae46c800a82471f5c00341218faa001a08fc7d3000d04763e8800682371f3c00341198f9a001a08bc7c7000d04563c0800a82271ddc00541118c2e001a082c615000d03f6309800681f3184400340e98c1e001a073c60d000d0396305800681b7182400340d98c0e001a061c605000d03062e08002817f15ec00340bd8aee001a05dc575000d02e62b98006816f15c400340b58ade001a057c56d000d02ae2b58006815314bc00340a38a5a001a050c529000d027e2938006813b1494003409b8a46001a04cc521000d025e28f8006812b1474003409389da000a048c4eb0005023e2718002810b001c27080048107001c26f800480ff001c26e800480f7001c26d800480f3001c26c800480ef001c26b800480e7000c26a800080db000c269800080d7000c268800080d3000c267800080cf000c266800080cb000c265800080c7130c0044061896e002202fc4930011017611b800880b708d4004405984660022029c22f001101460918004809b047c002404982320012022c1150009010e07480008077039c000403581ca0002019c0a1000900c604d8004805f0264002402d812e0012015c061000900a602e8004804f016c002402580b20012011c029000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x37bc12e42579bda095a0b7cdeb02de0e5c6fb416f82de380a1e2cd6d073f0e446ac42559a560952121cd290485090669382408737348c11c439184b60e6c1cf8d21072234c21cfc39f1a7d0e6e1cd8d4c83cb33c40f2422f99de08ba116cced04590e8e674822a84b7114412d83a319ce0f1467b43a387463412228ccd1089f32f4226cca708973244224cc7f075331a4129cc55047f05fc620423797ce061a0bfc39502fe094c11f8c0717ca08da0bfc17f18650e565ea8263975e2f020c0cb47030108ce5a2818083ab098c0ea82331d4507560ea8eaa84c7098c1ca82331d410e560ea8ea885af0b5c73283951cb50b5e16b8e6e84c3098473183951cb1098616b8e6c84bf097c73083951cad097e16b8e6a84bb09741cb8dfa84bb05bc703425784ae0e5c6fc425782de381212ac25504ae0e4469c4257873e351a12ac39b1aa9090e1218255072234da12ac39f1a89090e1cd8d528483090412183911a69090e1cf8d4284830e6c6a84239847209041c88d3284830e7c6a042398736353a0f2c1e504720f1467f423987463432117c261045e0f1467e422f8746342a116c25f045a0f1467d422d87463422115c25d04560f1467c422b8746341a0ebc1d704ae06ac605824283af05fc61b4187830e095412082391811061e0bf8c34830308bc0c381d7045a060411583a8888f1774523430990fa21e41848288864f11f4193444380021f6c3de879686db05842a2853e86cf291433d836c869b0d9c1a68a4086cf225c18e40eb82ce0d9c07780ea86e7290c33f837286330584045806e862f25144a38319062d11060b3813b021203aa21ec9a11372265a0f9c1f3148510ee5288a05036e113a21cc5a3159a16a221bc1ed151a07c221aca470da22b3c367443394a2115a066ca5108b1032606480cc85570aac52244318ce22912216c45714a110ae2278a508853116452844278d9a291a212c6cb148d108e3688a46883b001c3c2441b8ce6291220cc6751489105e32d8a4285ef0bdc526441580021e5a209c0050fb105de0bb84ba882305ac2be440f90a62932205c84f14990876046821c8813043c51f85fc880f214452643f9800614c21c3c387149d0fde0b380ea85f70bec52643f382c201ba135c00504d50e3e1c78a4e870b0e14527438b8716293a1c4c389149d0e361c68a4e82e305c421d4185830a29120b4c1691485058e0b18a4282cb059452143f182ce172a1f6c91b149d0fae3288a4287d3196452143e78ca6290a1f2c177145500260048a3487c71b2452340c7818e2902062c0c514810f862288a508477058429f4231801213220d5c23b04622fac0bc8bed17a62f5c5e18bad035508c65e9823087bf370c17a8dc487bb1d442a985a482072914081819103190f6e632868318cd032e0658a4083eb291433d81f487530ea45ac423184622f6a1c9c3931d010f661c98e7e83af075c5c24187830e2e4a1ebc66f14890f5672e89c71cbd0f4e65c871319750f46523870d0ba61b421e7cdc3110237121e4c691035205741e3c00502b10f1667a822319e500ee6638cc9197232ec6568a9b194900d601d803503c1015e02b8a408317062c52243c3863a2aa21dfc9cd064626421dec87d10f229721d9c82b05230a4452843b1949e092c1de838a8757189431581568447088c5204235837606e40aa41bf948a17dc18341a38c7218ec0ab41a182be13d20cec6350c5e055a0c4ca470da22b64366417b8ba21b22005c189075605ec0d081a71822068c0058bad033a2ed411a8179178d002e11a8179037e2f2c5ee800b17e50eae0bf8c3a8313313c62683ab187a062461f43ab834e30341228259047b05fc61c41a7847a0eac1188bdd034e06fc5e643ab97de08c45e98bda8463069c5e48bad035705f45d841a782fa06745db417d84620eac1d881a703560ea40be43b183ae2e1a1d5c18717290ea65208b5500ae2d5a1d1cd01000e340a1cfcd3b000a34f21cdc27d1a950e5e5208df1069a37ca1cac397072a293c72989ab1ca90e5e5218e53080a39521cace53080239521c9ca511cfa0ce473d42339d3a05dc74f41d59d4a002475341bf833a2eec0ea8187037e2e620cec2330726075c0ce4393830e2e5a1c8cd2d0f8634ba1bfc5d90d91061e5c7808d1721060e5f08be30b6e16c40ae4045948a060c022818686f705741bcc16b02b10dce27d865a86db17b4339435d90220d721b5c9bb1342265a1b2c54d0da50d863678a4686bf38dc1e18e3886bb205c0ae435b934a265a1acc10f011a1bec0e343578646200a1aaca450ce20d3c054815c86a7293c48c8aeb12350d463638a46869f291418380d90ce10d1e16982cb02b10d0e65c8cbb0e4e291a19cc4670652293a19ac45514a10cc647388e902ad0cb632a8a42865327cc52343278f8221d2192c10b038d0c8e3ee87e302ad015e287805714890c861de83bf02b10c7e4268a4c86372454527412390ea048c43543198b6616d452e43179296251c4a2894902ba16b42d78a5c862b38dc4a68e38861f224444a815c86131a2c52e43078cda2912182c21f024e07ba180c5b90b76297217cc69b0d42297217ac88b110e0572179c8ed11d6055a178cc6b190103360668a4085df215452642ed90ea2b4443942eb8792296a14cca45031a2a1414c42e192762bbc49f40cf9482087c06742d98be6) (ReplayFast.packedGroup 6 0x102a1eac49107aa14b2248ca4f07aa38c424e855709c5115e1ea84e287270f541c944498a7e124212fc3d504bd05be29f816e83c7078c22b439b89e60e6a120c4f3048106060f1818108923362121c4f3048511c6279847083af078c0eb41ab83c606aa0bfc18103c605fa0d3c1e3034d08ae0f184f3030208aa1d4c1e303020ea211cc18103c613cc11c8d96872306040f183908897078c0c0844a893f06040f1844919a508fe0f18181047d08de0f18181046d05e60f1818102f1094e0f1818104a632ba24ac3d5093d0b5e1ea82d684c30f54130423384661252249c2330925095e29f825684bb14fc6f1825c8b1708cc7074589846638422bec57f0b06055a085c10b07ed15ee09d813f02a915e608681ce8aef00ec6468c968aeb267c4d18a5c8ad7290c1b984fb0cfe15aa2b9c7250e4205722b8ca470d461c3c0c4456f82ba12cc3db893c8adb290c20b856b95ae0cb22b3cd7f06f636022b2c27504f605522b1c55b10dd15860ae87b10245157e43f80af10e1155e18a8e3e8aab290c27c875d07cd151610d81f08a7b06040f1823705e208fc1ed8c5288cf232c45a431b8f3a0c6a005c1e308ce151462885430a7a002a2a2c1d70015150e28f8c3c846738244778e0a83c7300c1198c03180a150c0f18a468a8703d45214233949e111c60241818a86060427e82328a87290c119803d030114fe6f3833f1bc914f60d581a68a770f6c61f419f822e047c439404b8cc2067c025829889d313a4522429d82ae0bcc2fa829c8a73047c08b88748a6f273440145359486055c1d585cf013d0bbe56682ee8a67047c08c840a8a631f044a1452f937205244a040e987c603a4213433f867e2314526445b814602842cf420d948a19ec2f5820c810f11ec22d406f811601ba038c08700e113be33d815c816f21ac2778875016e0572296ce31093a138c71f8e41054a389c715452b8f321052294cc65033e319a293c3db18a6096a0c3ca470eb21c2c21a417d948e109456a842682f305f40bc81868a4b052452e451183fa144452345239abe35ca290cc650d2e319a28fcc650332319a28eca450bda24fc08284188a37386c715451998ca1a446334517991e325a187c50d02ad06be6e1830f1b8902ee05f80bb080d06b60d681af02a90eee4038aed10110ee61dd83b88a2b21d405b886a8a0b1c2c28245118bb2290a287c0f906c1141e520821f018914163888a5c89ff36ec6e6407180e20fca27ac07b00ee026c1aa44f39a3a084c68f44f184f609d411a44ef8f6a21d408f880c899f133c144887089db086c15044cf95a2156c267409f87ce027c1f444eb9342269c52e44e9938a06fa273ce2f1c7d13963e089c31019138e24f826102e6114c11e82b704b10ee61dc8a5a860b07f418244e18e1e057226fc21b1481137618e8aaa89b7325c65644d789ae2bb426cc50b139a202226bc50b139a201a26ac54b0475134e05b832689a3030c21a44cf851205743da8874899b151c11d44cb83d62a2c0f844c98aa61d742d044c79482086c062432993ea0ca452644c587c602ec1b04251903a206452e42138426094452644c3939200220b4c1b108d904e609c81451329058e521816314fe05a2260c6310c5a055a25fc79b0f5e105225ec6270c46055a25dc633139a264225cc3ed023a0c6a25bc8e311ca055a25ac74f0c521d2a259c94912960572258c629134a267222cca4d04a226b41138459136d12be21584ad836e06d40aa44ab820e0fda254c37706ea05520c8c191032a0562236c21903fa049c0fb4329865211b45274037948600dc0ca8164894f1eec20a44a59b4a36e2251cda51b6912866c18d96890b356c6b743a39ab635d21cdc3a30735114665f8cd2889f32fc66c444d992632a21e2cc93195d08fe11f8c8082ff05fc62e439f988631721c8c17f18ad096e6218c56847308ac1e28d84845708ac1cf8d7084570e44115823904b634921c8c3911ab908ae225822b08a233aa225c449089e3352224c3a9089a33021d4c253089632aa129c25308923252129c23f0752320a11fc23704a631b211bc17f047e31620efc161002209940ef417f846e05fc6224295801e0034139406f82c201d40d7806e800f1d64003829486f70b4c40a881f05960dea1e4c689034a0f22157c62d11ca059c2f985d1055d116646a87ac88ab2764301442f9416178a1cbca230a290e56510896484c728843d44041885e010207dc48501f50206242808082fb05f422c418782fa2f5c0c3839517d108de0be823704c62f621c9c39707250b5e16b8454893f0e5c22a449d9c6a391224dce331c89126671a8e42892f38cc72144959c263892249ce131c4512466f0825c891f37046e9448d9b7e374a245cdc11ba112266df8dd0890f36746d844839af6363a240cd7d1b1d11fe6be8d9088e309546b341e599be0792237cce103c911ae65b8cca88d332dc666400b801631e2233c00b18ed11665eb823682fb11640be8bb288b32ebc5e241d59d2a075212cce9303a9091674a8e98847b3a4c74c41a7834e31820ebc1a718bd002e0d3800b18c506ae0eb8c46834f116411e8259048a06ac0d38c0e88b3075c625445783ae31220eace9703a905ce7448172872739e41c944559cee0e4a1ecce7507b1114e73983d885af394416b43979c9e0b5a130ce4b04c1097e724825e84bb))) (q (q (ReplayFast.packedGroup 6 0xb020bfcbad02fd0ea65d686a907510e465d6839088972eb4354844a893f2eb4354849e847f2eb4354823e846f2eb411b4179975a05e2178c6a905e1094e3548bad04a5002e354800b191232820b9c6b102e50ade35882b68dbf18dc6cc46dd8d52321a36cc6a919091b5e31b8d9a88cf1f7c23346d585e617d449b445b88b60a240ae8119081d1b4650188e10d9f1f044a046cd94a210a454b83e08d97281431246c781d20a2a362c45b09b1046e08d80bc8d8717b44a5867489c31c3427040c78112031a1fbc0ef07ed1626501858881f304441a880f9018619d2360c0f507c51afe07a8350820304041fb4467917a286c2c384668473286c2c3874a8223036c088893c84571aa431b8bad0456128435982388d7b06b4236444f889e08b235dc05703c11ae64d2867a8d6f0ffc14b46b38bbe35aa358ce83140a3a1231bcd930c6e364c4158d948c6f293416f8d94807732cc01d450f8222143a096c637025a291205ec3e3017a109a357c0ef09551aa663d81b318f915de6528cb10aed1a9e528846505b60f82346c0670a1a1a32341ca510d0610aa350c59d1c5d1a763ed87e102ad1a6e228839a807b13f401e8a428b6b16143f085b4822f045c09085928d3332e40ec8cba8d2b086c26546938966293a348c1570b7e1052346c323077519f65d6867c8c9f3264656864e8d0f14cc6bb4685865e0c72341cab906691a0635586ad02ad19f65e981788cf7266457b89968cef2714470899683db144439681ec888312a422043f18c720fc233ac93d15e224fa339cd7f068e3602338c22d1986335a337cd7f09c63602279c5f712850ac602b82b1100512760778386809f015c0278808845b13cc116439b89e60e6a117c4f3045d11be279846e83cb13cc0f2422b89e608aa11cc4f304710f56527846506c60e3a12ace2704aa38bc1ea849d1c36115c70b83151c7d19b610c81ea8ccf11f4107446388be118c0c9466588c605da330ca4100aa141a32fc8e90c11145e663803b07a6145a200c40111e223bc1c3441b948a142c20d465b88fa11ec49c46598ae6291a32bca030aba189232aca450bda1a1420c465398ca1a7c63346519afe207c6c0464f998a3234226464d8fc2192e28688028c9324dc57f89388c8b38dc71c895d057503d607a8a468863142c33f84308a9f153c5264643800a05722a7c54f051518fe28883e28adb293443d856c8c7b2904044821b05aa00cc0e6463582860b322f5c0890bd50db62ac836c89eb13d426b46318bea0fc2202c401080a293c4d28a4289e733942888ce2834f13cc0d382ef18b5069e0d38c7285df31946338c531526314215dce3705de38e2126c24d0709065e3578a5108f60b6c15d4193832e064c52d45498a9208ea316ca5d0e2227a4213462590d62be4436462393362b8c4c846218c9619341f1461d846a17fc1fb461b987e0e7c5218c6f18e2147c628825a8c1b24d4713446b948613ec23542a391060a8a301ca430cf617541f445898bee271449b456d8f421242249c28902ba1ee443a446b813215b2234c46b08d232e465d8cb1194a2a6a05cc5a30172168212ec603149d08ce12e823284830974249422d845a09020ebc1d718e513ce0d38c748467162411942558b123882121c24309e609546b445af84863592299c2431ac5095e6ef82568a231d8c52344d58662183225bc7b3096d0f9e03584d4840707f4101851107cd0ad652888e111de0ad452741df801a077a14ec0730539138e40a8347103e138a177c3cd0b5d047e08c8a4d023e0bbc299433986720cd2113c213044d01f60de8a3900f90e7e0f1839e8197290404480ca8c331fa43f381568c2f234c465831c8c2b173c1f146139bba095a308c8ef07c1183e52289c5069d18360ab819d0be21a94304460b948613e429646098ba20fc2303c219020e074220dc67f083518164f783e48c070e241c780f508020f9a043c1b1010d180614e81568bff0dbc1b881548b8b291c2e283e289ef13dc0d0429d80d6019c352829c8893112424945fd877a10643478687051117866ab8d5e859f0b3c2f08a5a8bf708dc11f82f10a3e3142181c303079e29322fcc8bd149917ae52080cb14ea0b12258c8e1138612c22c5cdc902df162c6ec816e85f3319417c8c668bcf037452045a78b4a2b1c2d344ef8cfe13ba2f2c6b50d66055a181cdc3060637122f1cbe317c2037452045e19afe0b446c044b7896e1e6c20a42cf9b0235fc16745df9afe2abc6c045dd8fce068a2edc63911da26422e5c8bd116917263e0829286530ca452345c79482086c065420f9386083a2dec5810a8e1a9c2de4133825e04cc0aa44d584ee13522e2cae906a1170e6568cc287af29142f689d107ae2b9420d45c1948e1d741e845bf906220cc0ab45bd9066157411d45b58a1a18741afc4f903410bae71b8e3906be0baa2d9ccb90ae632ea07ac0f50bb6290a2d7c3cb02b2256c2c7459f9b9a38fc6ee8e2f04ae16762c48e1e8a9f153c0ae459b811a21aa2ccc08d10dd03c652380ef01e2290c3a783e28b2b232c435459392822b7449d45918ea2154c2d0458f800605722c6c7bf0829155e0e78a7b039514fe3dc886e888f290c0b280f581ea111c52741a99ad636246ab8484834b319463381a50352056206bc0d501ae296a296ca430bb226941f344e382da0572248ca4d05de) (ReplayFast.packedGroup 6 0xe7c3ac85270db117ae52080d10bd50f166468c97078a291a035c06b0ccd17464f885d10aa61d4436447ed9482034406547eb998608ba3f4c5ff149d1dfe20283ff0efe1cc23f0c8ef13211f6e4a08adf12790e5e1cb82168baf01e42eb87b68fb3238432f47d78e8a1d244c847d581be056231fc67d0c7d1f4e6c584868fa31a6c1e98a468c7f0e7c3ac416382c6111c31f44018376132a021c0430801136640884d88f9f0d241e141af80ee06ba0eac3c107a905ce0b981d48f9b21c4576886e8f971d4411c47c58f8a291a3e4c3290d991dd622787750301095e6e482568f8f16bc6bb41b7836e0c623e2c5530ea203a20dfc1bf14891f0e15781568f732f8c1808be089831a8c2708434878b0f1423e41bf8982055c286876b037d1e763ce858c8f6f1a8c27086d2896f0d442b9855684b303f4144423d847a096214ac295096d197e32f856e8f6b0eb41d2842a8f672aec1f0426d852a09b411a462f948e1aac3a8862e894f239c253433783fa049c19b44f589ea29123d8c17904b51ebe6c586dc8f5b36cc25147ab851a0a423d4c08b07e5153e4f8854e8daf08d40fb46518ea61b7c32884850b661a6a35ac1b70d69130e50084c28d6b0894143461d8aae290227bc57f0d6912de1a48471851a0f0a237c58300ca13da00ac01500221872220c1b9002211021f8c8ed0d560fc2036c06900da12da121c46f048507960f28242848b11bc238417382e6091211ec1730479121e36b84868f4f1b5c6d646dd8dae36aa0ebc1d70db9069e0d386dc845f337411746d998e21b6222dc45b149909761fe825c8bd317a4528478f8f1e294205dc0bb14991b9e31d87a68d4b238c37344a7904e129a346c0650d19199e23d866687cf01941f342078a22081a280c3710a01177e47285de8be31a942f841ed836607b2110c0f5044103de07a80f680d701ac03382f28f031abc1c2439b8f020e6a3d3ca450a1a1dac2744385870a293a342c2db0d091e9652287670ca91e8e16d832f09b9134606d84d08f430eec272805711a603123cfc64f04f505ee0bd8a468beb17d4371479b836a06dc2b245e78cea25045028358825304a40928154893f127c1cd41d1839a0744087866689cf139c71b40c79482179c06347978bae1b223caca1b0fbe2642327c2e70c9d1e4e3b586a30e951dee0e3802f039d193e14685ff0a01135e661844e88fb1dec32744139b6636da116c2890966104c0ae40a38146135c05085a8824711f40914181830208b23c8c1b1043607da3c7c46504ca1b323c6c5ff07c11e2e46584e48def16042c28156868732e465d83430ded14fe50184e1051214fa3c4c1051271115e24b84568f0f17fc36642f185e20f1212acdb71b9a09523c2c8cb0c991e0e10d81b109951e06646849e8eff2384527477d83621a52209c7b90f42104a30dc61b0db11b7e6c486de8ef71dd46614779846e1dde5f180df17c113563f487e709a90ff6527838f14fe0e2218fc32908ca0c7a102c3fd08c2081219bc21f03ed081619b820502ed046e1948465023515262a481568b77291c2a985b90b7618b63168a468eeb0f4c652445188a20e6a1bcce371c720b241e683cb06f11dce1128a448ddf32e465d81d90ddd15d64a487b7128114060928500822b04542ba4771844a03123b1ca5103621a0a2b7c08500f6020c2b741db997232ec2d981db03b20f1a3b0c7df0ea9085e02b821683f307e40fb45e98bfe1a9a228c2b708a1177e35285e8870b0e2c55c83848a4b35fc6c086510a49027604e85a083531b7c2ef81a88eb7336c117475998de1b623aac995160226423a9cd870dbd1cce66187328e9b096c17847339ae6335c1168d5e8e63265c573899a89cf1abc71c42558c26372412a448f891e3734224861309cd0f661788c9884ab05bc12a42b785e2113212fc25f07b20ada250c4850cde1282397cdb70e5b361c36f8da68e57335c116472985e23264656444b88960e6a273c4970b3a115e27384568e0b0dc42b246af87960f340ac4431886229122f4c5f50c1111f63e0866708fa1c121f8c5cd0bd20fc2280c1b50d5d0e5e1cb85008e4717bc4ae89388e3f174c21a471993ee250238bc9ef13d2297220ec41d14b9154624284a08177291c2a880bb02f9048e09189408e2b1e8448f437f948e27c41bf47079972076c65d470581ca2502381cd7f04a23602380c7b30a55180e521861f134a180a37fc08d0c491b061c7838b06521b0237bc71d14b9158e43f85628d6b1ad437b46fd93ee297237cc5d90b8919fe521867f09f60cb2374c4890891197e56f86e88a77314429d8a44813b02742d2462f8aa605ee4f8817a8be318bc2f8865e8b131f042c446f78aba152237ac50d04ed14ee1c8853a8de314340d044a78f3a129a377c1db02b114ee178853b0bf5119e41284668dd301ec04182e08dcf1e743de84148d13291434483d68a9f15b42a744f78a12068c27b815685c312cc4a082e10f6e17bc0ae46e39406083a36ac16b02b91ac636a81568a4b20540ae44738c960bca22ec1310a4910a6528845d08e610a226cc70f0e1a1414409815c8147028c26c445388a60ada354ca5108ba11d4216463788ba118452d4387865227c41c342558d6209522fdc6a9175a17ea29ec6a9175a14f222bc6b108ad128631b84a083032eb43548180890f18dc24342c18c6e)) (q (ReplayFast.packedGroup 6 0x100e2188a4487ef0dc41fb412d80ce04b2075c12501d50db6414836c86770cec201479d904e1e72007c13b001d1ea603c87a88c3729443278210893f355c1e24337866e13c20f2c75b03c90f1624f8245078a30fc0d581a7191a326c28b861b17a605e23b0c6330ec1127e1e28c3f0356069c0058469191a326a1e2c7ad0016323464d8469048a145c52881b1093e0f12293c17903c5127e5e98178878b078c293864d08da30f2084c7071036194c1e240eb821203aa1d4c3a9093d031652082250189213643f80af0f99106e52289d108351f463ee858c816f06a405b459b83ce234c2cd449f8fa2127a07eca4714861d3c2e9843501fa105a1e3c5e30eee0f1c0c141bf948a27440df484b808e0b1a41bc0b509651b7e5208bd30d2a05e461e85268637293c4f8831a835320dc401402b83521d4a013c027005603222fcc7df106a0b6c2fc88b4890b1d4c36f86b309090bfe470835a85fb0bfc17e8192886310c456d841a8a2314443a781f09093281415c466f97c62f842f185b10cdd1ea60428658835b06b43d44185830a0782332c28909210c9623d83248c9b291462883db1079177e03480650bbd03165208849100e031210ec0b504390846256829083f308440fc446f88de11322cac7bf0d2112063e089d10c9911fe3e08594880707fc201866486d329441f088ef06d219420e2c47f09021acc6bb41c383860714062425b8cfa096a1c3c387081d04d63a8855313e204d21c3c213070d11c613d8470909301541a480c48b9720942e5483d98b61d6241cca5105b60cd2410c1011abd0c6e52788e306351d864e687608dab29440d887aa8baf194c36a45ab8aa616aa1d2c3a50bad13ce4e284f28ad312cc3ed445593861f7c3984409881211542b447579042291211cc757047120de04d880c847318a411c45718ea215c2419c15d09c2156c384482f8b7a068c3e5482d8bde252c470893a9047291402a8a450212208621081e0903f19641a847ab94a211ec15c47958f56294230ac4410d61177e0d1844e89771f7c25d44af991a094a0e3c6390bbd00be0e381cf005e0642227c9c30f290f1634c83c70b65060631989c5132104062228c8d089a19f429383c5148e113c0c087070b6600140cd40ed8c2a291a06dc0ed0201030e06180da879328142578a5081cf039c07e86d286c3319c6328cb919761c1c39283c881b7036c1b047ff840207da2e8cd730ea617446c0454b8e0e152a3ddca050d05152e2d980030d32056211dc1a30e8a152c414855d04751ece5288a05085a06c23d6c1a70cfa078a1f7ca030f8224e20c5ca45031629dc0c642c391d61f9c4cd41c987de2714161402d805a00cc0e446d58a421b540cd40d78696035a336c6290c3e04dc3368a448eff270c191899682ef08040bb42c387fe10141618a428eeb055c3dd869080c306cc148405f948a2734218405380a6017c0308a5a87ef06e41fb46cb94a208d427e4571948e15342b844bb943612ea25cca4f0bb2269425c429f94a211941b1829e83eb29144e281f48d2f00742b34651938626422fdc26f0b91175e1d381e08ba31d4c32888151afd14f62e98697082d14ee2ad82a310ed05be0b787ad1b95129e3ee84a689fb29443d9833489bf187c3ff446f8cfa14ea222c53d0bf6290a05fc0bf096510fe02b84df0189075e0eb8c65034e06ac61f8c3d1522319a01fca4309fa00fa10ac03d04290fd635585d084d3111421f424d849a293a129c775148d060611f818083a309a40e8423f847e094a1f4c3e9148504d604285d6825b01a423740ff826a04b2007c00f01fd0b8e1fa877e802b003c00a410b86ee06d408542b994a20ae421541b785c606da27bc2230d95110641484f6869b003c220433f867e0d32293c5270c35206e00d801703350076010801d03351d3630f835a8a831d8c52741a58a8206922eac5d503b914ee29d874c849b1abc12681588a5b290c3ae852c865f2934197807505ed20064008994830b2a240c248199406156c3124081840e0204104443f948e0ca421f83510e4a07320dbc075036d168e21c85a90b4606f419f82f68e9b31445228a43187a0f6c3a642d991da271416c47ff91c21ffa40bc3cf1b45203e4e88648809b293c0ac824b0099202e46582ec8b37166c16248099b9605ba403c0571005127624e8a4e900b1d9c3b783bc8a1f1314287815c853f0a7c52848019606264a096c127025a29143ffc9c50cf5145e64b85771966145a37cca470eba1be235cc8cb0fbe1f04401447d826e1ae2129c67d03c6316c3ac8c9904a611f452342d784c20b5a11dc6ad0475198652083490cc11fee4948e268eeb0ea43ba449f994a127a3b8ca4101161dc2294c34b068a064a16bc2d708a608f20d2c5590475066e6328c67034a290c1ed8a450a52066a365c08d01891a7e3e086ca853f11ec14f43f98d3e0fe236bc21f0dad0d4e52789a511c20d4a118c2c1091108a6114823086a7293c2ea894b06a51e76471879c8ff3280c2b143e9948e174c1f480fd086913062e984c08fef154c1bf47f58aaa055a063ca41018e1f520cdc19b02b10a1611282848fe3148432984928e5f05bc3978dc881ff03b407f801484b3234c14d409f886a0fa404f82588c2b1aac30a47ef844a1fba258ca1b0fbe12c23f7c47b021a071a2bcc47b0af1170e2e1872a8a4f) (ReplayFast.packedGroup 6 0x1db43b285530f820a7419185dd1002269c1e185c10c5a234c40c835d09c903f639e80fc8227044c2e88521056d044e6ab8d730ba21d4c34b82b681fb09f43a88553148618a4527873b036212f413c85dd043a270c4c887c11386293c52182e70c52154c3a8805704de0c2c2b284f709560f9c07a80f105e610d407e811302a6232438b421d8362119c13c866b0786234c3e4855314820d244e187c10bb613943dd87630c4a05f43e280b5016e05744148121043a102432d45cf85120574193827f023d03f6174815f011e0a3407e84ab016e03c419487b2897b026404a8097082e03d42558048865b026404a832c8863209c218441587b2105217ac2f510d90bc61ec82f08157290c25e87f4814f029c0554097812e173a281c37d0ad110be04c809507d50886460862c842b0854110842f0a051ace4f888e10bb22694369870f0e290e5e04783968cdb1fdc10245f9991a136c2fc4631994a32b43f5822f0212182664682b68bf3058c084867086ff1d442a9837e8bbb26ec4d089948bb7270c2ed439f812e02541cf45d7892e0b5e3d782d6872f02541cb449d86e212722e7c0950b51111e223842285f72934127846505f50e5e1cb82148b572394304459f91c217740d1899b11ee16321dbca4d049e119417b43af875e0edc0c2458f811a141a2b8c27d138626422a8c9f10fd21f222a2cbd302f2323464b8cad148e290408084d70eee076a25dcbd31aae1ebc102866f10410e3e4708a4f14860bcc0b08a510c6629142b2850081a3290404480d105890a0652785ff071d006e00d801914820a04425443b919617e2115c4450d36355c2a88697045509565268da1079e369c12a42598b6202bc12c80c885af36ec2cf82d6882b32b40b143a393861ae20cdc5e303350e7e3a885aa872b1194366437d8ae2291a1adc157034618c2004c9c113fa002205dc0bb0d8203a42c78320865f096c15b869b1ad61544337822a84131a6c084839a81f735841d140f781ee081c07d820886331f4c040848685df072c3268c3e85a71ec415b42cb98a220ba163c5d7056d08163d786dd01031acc6b9407d888a1a6a02cc03100b2020403e41eb8646188a0e5c39f0eb21b64177825a836f087c0f54185830a29120b1cc8d148e19c439583d3194a0ada079ca4307fe058a06bc6830856293c477835a8093159413d828d04de1e6c199804901ae291413c8027149e23842b2816104f60a34137833309760c7446985c9148214340db8a4d148e129c3e140d784f2009c52789c30f3609d413d827d00a21af452140c584260a5a05fc329066902ae5028851017e21b2053c83710a101c62b9871d0e4e204452e40518cda0bfa013c0270aca09ec146826f0f360ccc024c6170b92290402b85450632022c05282d4804f159413d826f0666009c024802704de159413d828d065e1e6c46986830d3e172404680570a1a0fcc52280a7058d01264e1827d051a1f04520808b018a0c72013c279004e290c314856504f60a34197826f138605843cd827d05e6113c36783c30d06234c502869f0cce1f0427280e50352048405b815d148e209c13b80b50d021d3c2e78434804f0ffc01c833301560a5c429856504f60a3413789c30f3601c40b0827d0f8201241ff8039066602ac14b820504de270c2b2827b051a1e6c13e8a410116009c52087c1138609f446985c9101a0ac4341850d05a211d406b8a44804f009c165868d0ee61e82013c3ff00720ccc055829710a6159413d828d065e1e6c038802702b205b407983850d5e1b3c2b2826f0f82270c13d828d04fa23bc21d83c3104a0c42024c2f30092234c406834705a61a0c079878110a101263e083ff13862904013808b06fa0d1c07983850d5e0c84028804910a21f6c0e5437d89ca232c18e40d781ae0b1a188c8cb016d02ae429856504f60a34197826f04f21e6c19980ab02c20bcc4e1828d04fa1f04520808b06fa0c44062437d863a234c2e4850d02d22912055c28d1386058413e8731082a286c3678683063a04f4502866711a61f0407285c90352203431280b70242209c0ae80b501560df4286816914890df652380e50d02055c2f980c1042e109428987c913d20e541be8962818b232c3c280c51489105610989c31322176c31d81a30f7a09dc20a485384f60a3413c89c30f3609f4470873111f61b3a197ca4d049e11941974851940a11ec4a046cf93861a0c502847b0d9d1c560ae84b30e29213e3ac854302f1102e15b854308890bf652689f1081509ae12482fd04d50c960028572836b06d419242bd94a20ae42158a4d05d20af237cc67d0aed136626c84e0871b291c2a989f10df10e261c68aa30711170e6ab87af0dba159c6b9801d0d32357c1ec85c28a6f1f7c29b417982f21d6436c82ef0f6120be2938c5b0db2193461f87b08c7f290c61e83db0c7d0796226867d08d215dc0f2417f8a4e05fa36ecd8d0db91e9e6c687a6890f363424345af9b161e9a0e2c5af03891fde2d78d788a6714cc0e2422f998a08ba395ccc50e55075e0eb8c9a8fa3075c64e400b83ae002a0d3c1a7193519f60d38c9c889b069c0054445888a113229fc44519310e7e33e839e83c719f40f1417982f20e7a257c6a3105d08fe11f84ae84231c3429f41ad84222942006c00d03591dd634e877484a708fc12947ad8fee291a218c8eb0fa1)))) (q (q (q (ReplayFast.packedGroup 6 0x15c0ad80410d6e0bcc125808f0a1a16a408187d4806730fc0e586f9192e091465684830582122422484570b3a184c6e68dbb0f5e1a1c3f580ab033500167238a4d0d061eec3a88553012e2efc5e98527089a39c41e78da1148630f40e5867d0df211a412280410c220bcc230808f0a1a32342d48c53192e03843d880050c62357c3e38205038a0c646b9848b1b76112423c847508f60b3c3a98254805305542bd85ff001e041c2808607002a0f24366803300b60e042308383068e081c14b820b005200fa055c77903b501063e089c30aa61d44107894103a2064c39880e5024205742b985b1086a191c2d4403f808200fa031ca43134a176418d80aa805f29440a78a510ea2018c356857f0432151c0b0832b0186015c16d8279036209bc1e1827d04ea09ec2b288d313861f04406857b020e06a406f83c9149e238402887311486101405f8103031a06240a8811106f60a5c12480a7005d018e5288062834b13841b2406380c6053e13789c305b60cac3a887c10c2e09e43f2827504f606a42728235029e293c470865f0da215a439888f911ea0d720a7ca030f82270c23286110fb61b8c072812102ba20642ad82f505f5018e031858305e609e44e187e50fad02fe16d8669017d018e528827900c61aac19189c3029e293c47081938e7e1d0c4c8414f85b6018c23286ab064606cc39f874306d1018e13787c113860b6c19580c30ea2015c10c81b10c2e09e41e187e50352203406f8a4f11c201443988a430676049c05f810f0cd206140c68063029e0d1452040bf91c2270c2b786670cea02fc47c850e829f118c0c984750669052e28687c281bf008c16d87e504f206c410c87c11386015c23287bb0c22083c4a08731021e19a4072812111f61014520815d02d6037c2a6812105b61d443f289c304f206c423286110e62093c13d84b5134e1a9c1768a1906e2012404581d10ae605f4211814d0c8e168c2d6845c81bf290c09383c9020606340a581950499030e0d280df0c52290c5288a1b0b0e10ec4e1802306fe02443a880c302c21ab42a38219036205a404b827b05da293c470814e834b119c526414f8f8216fc0d284cd0966179a061c46701be0244011837f02ae1ef4179862914861f7c4e182e31436161c3a8827904de115446585bf0eea13940d488b50232051445f84590b3e241c48586750e7e030c262815c81bf053c04983d5143629444e182db08ce037c3aa827881bf09e406f43d588ce29320a7ca1b0ea2008c2c3874b0d561ab4528814f04f2293416d844f0662037a1e4c21903ed0ed61cb83d30fd50eb6475868085af0e5c29986870582122422484970c7a19cc16b439787b2066a1bfc6ab0c721f2a0a7c8cb0d3a172a094c14f0df9008e39a8022805f05540948107005e0632043c2db08ca021a1b2c36502b90df63a987a686df14f4521435d8a9a1eda176ca5108ca1e1a011c02314a10a5613c8570845b0e841ea41139abe044a016ca41011200b41624135826a154c3a8837d031213641164247826a154c3a88a430c5211ac35941ad8c5206b2011c73d004508a61bf8a42835b09f43cd80d6804709e401188e10e7215c20cdcca5195a1824117416388ee0d2c114415387820e2206fca4d149e1194227861109e1008e13c80230e7a23bc39c857080eb293419e8075076d008e5278023149a119416d86cc800b30f4652854501be001461e87b11486323408082b70a42060a06fc7b1194a32342a2810103360ada05ac6710212058a01bcca50bf1008e01b8127006e008c17382e50af5008e521802304f21cf40a94023806e049c0118279148623bc314873d0ae1008e5208037024e00dc01182e705ca15ea011c66b18a62f4c61e87b1148618a473887c10016149c62d884f0fa211a46ab86f9048a32942338dd5006e0f3c2a98e17149e09e47238db304461d4402b87c90d9a1194646817d07c61f146d08c97195a18c429982c10912112413e8aa9004609bc13a8d6b079206b439e873b027615ec30b88010092022c31286410c8e0b1405a8c670b52149415b80df06b9044e6ab8112840b357c33640fd994a355c34385c3040a14840b18d5e806f00dc07e8553149e1d4413d86f30db6193c12386e311de1f24213424786c61f2421340378e7a0bb452780fd04f21d442338037048e193c13d424794820dbc47787c113861404335805704f61c1414a8397095a05843b8827d0ae2012434187bb11a6176c39b8091034610e43338851035209dc42684d10ac100de02b8751044619ac2a980fd08ce091c6ea8e71194a147c5e98c530a4e316c42782ed187e1ec41ec8cad00161f442348d570df20914527850102060ffc1e78e1704f2391c6d9827b0c9e1e3c3e48da1191a0f8c3e282b701ea159c11780370a660b04244844906ba35ac137435d9b42389c70b8a4f1b661a1c3d78dbb1b9a095430987530b3a35cc22b8d5f09ce1c1c26b4247949e0ffc1d2810d03c20e6436082470c3609ea176c0fd149e18a413c82ed11de15c2176c2790c52154c13d864f0f921884400827c81fb1cf407e41eb938607aa07ec0fd11de290c31482790ae103f639e835d05d2290c07e87650eda09e402b84410c521f0414e8a030646177440089a7077a0bb443788d30b1d0d7652180fd04f21cf40a9421d875a0ed40f041538ea218a4233826f0882) (ReplayFast.packedGroup 6 0x19603b80790a49006604180850a49005e00b80190ce5018e6ab820480b70adc2f1839080831fbc2f3403980720cf41278aa70d6d00fe1bb8048805b270c36840038006016c020806500b6000c020803f005a018a01fc05b0f8200141b186a70006280c3518a410afe160c020855300461d4423d810d044a0a441d9827f0f3e109c52182470e261b84314860103a600fc3e68431011201ec196883b0426101405d4065949e071c253857c80c7016c3e089c3000a000c35185830afe0bcc02085530ea2015c1b18a030386234c31286e10df6109c21a8943065203d40a9402d838e129c2be400380b6160c02080030d0200b40338002805b129c52740038362016c0208063000a016c52087ef011a11ec086855700ae0894016857f0082154c011875106c61a0c3cf827f1486109c1f186290f5a03b40ec80f513860c8c3e0806500060cb40ac84050761018e52783f5094e15f202dc00500b61a8c086847b0d5a1aac0d980410aa61d440338a4f00c627c4253868102be14245208557050a12a43d583b30f2a15b409286590d7e042a043ca43187a14841694067800a1a8c23d81b300821a0c35686ab0646270c3e0810d00461d4402b8a41044a1e7c3f785570ef6290c046862900ca000c04c80950a1211ac1968321082e1a0420280f50862084c1c240658ea2154c1b1847b04fe1a0c3cf8a4300c218a41d986a7057a0a24145893113fa27dc14d88c31182234c13c8731087a13ac38e83510c8207a418080c880c31c842e9835080b71d440118041000a06c402d800508f601042a9875106c61a0c13f82e705ca0f8c2bd80f50216159202dca4f094e0fd402d84410476055c3a585091432285409a405b93e2154c3d6805b0d92290c3da80f5024e09ec085828c80b727c410c810d08f6154c02b81cf0ef61eb4521812708da063c2138097064a0642020ca4d0082001452682db00c223bc0cb86ad0d56270c19181928083001416d81b100820864002810d0046015c11c87cb1486198c3da81848083086423d82db04f20f0c4e181ad1486049c19d810d05b6015c27e87b508be063c2948a4080630d8c043402f81b21e22002ca510ea2001435680230afe06c410c806502c200bc526855300ae20a41f3836d011a141c33088d313861f040188ae7008223bc4c188e112da1e840d48a4f0b9e0fa413d879f0aa203a2020c02f149a0014356857f10520f9c1b68057011a141c46986610f82270c10c81b10bce0c2c3e089c30082016c34940318f82270c0d882190e9612d4521838f02d209ec2f380970966293c327805a804f329420a4005800a00bc5268027149e071c47089c30f82129c0ab85090a05009e01780051386293450187c1004e23ac3ee8827086200cc29587f902ba00c413c87d68063026c5208a03073e087c137883b0b321e82013c0c3005e00145268a410f82280c4e186a30aa6008c3a88057034609bc358806702be024c2c1808f0a121d2c10f8a19142a009c17382e505d215ec01f859b0dae163c05688d30062133c4b6879f0565009e520821f0f82280c35185530ea20f0c469827509ca189411a808d058a270c37d802707de16a40a485ba807f280c4378211051217bc3844005805e2934002803f149e129c317857c80b71f044e186830f76048a020c1a904f900fe002858305e61d2401f879f1486010403981eb04f10106173857d02ce159201fc02f149a00142c182f3138600fc3fe82710fad00fe0d887490e8a1d043e080c307861eec01f81b1005e29342a987510d06199c06086c906520da413e403f91a600cc1918277016d00ce3e089c31282039410740318f8218944e1880d012e2504107812101ca057405b80af04ee023c2d44005948200bc5268005149e129c0188337006500c60178a4d000a293c25389f111c21f044e185530ea2015c04b803105d215b431780f902ae0a240ae808f04b216a2018c751005e29342a98097000a293c253814b18a6002c5e9852718b6213c33e84691aae1be412288e1062a38540618db3043209bc6b587c1138639c41e781b11b42375471380570786234c13e82791c8e01440c98229187e147c09381030f62062405382d6800b030c0178a4d0ea206c42a98057000a129c018879f006500c6013809713e223843e089c303621eec34183c31282234c48280a706a1001610c826f0f82270c0178a4d0ea206c42a98057000a0cdc13d8a430c52009c17382e505d20a342bd85ff02ce041c00a83c9097a0c8c07a80ad019e079c04688d30061001610c802f149a154c3a88057012e001417382e505d215ec13e827904f60c2c2b2864f0bfe131c0f3800f020e0054521808d0c5200fc047850d0b5206342d880c706de190a01fc16713860bcc0ab81930b1a03c419488410f661f32019c1a30ea2182c3408228804f0ccc3418617004e1a7c09d808d079202b40674031901a1a7c0cf827f096d00a63d980b6800b00bc5268e17018609bc3e089c30362015c3dd83c311a6189404680cf04ea09f4554827b101a00a41f9827901860f0c469826f0f82270c3a8802f149a154c0d887bb0c4a09f44068aa900ae023406783450d0611d423c8097177e2f4c293844d1b6608646b58e71079e32946d08dd51aae389c72380050a3e049c0fc83c9191a07fc0d382eb059e296c23482d1006600c43a88553012e)) (q (ReplayFast.packedGroup 6 0x1f7c114818f0b7d03ce523855311860882075ca43043e049c0fb81ff03f20d8c1ff80eb022211c421484fd06960d1429483290c6e0ee4079840d02e20a3a088c27b01d60a32008ca19002103b613b857d0a9102fe2c58db71b4e02fc242408182222912038cd57177e357c0408d7301da01c20acca4d0aa607cc33f828a80b73294377815900b61a6a114c8bd11961f7c37b88b4831f232c0c7421194861d7410840cf90b636cc067422589f2132203ac075033d0846315860a80232344008420b93e21f12103c5ef1406252c4e188e10a61080e34c867080fb0f1c03e420193861f6a0fdc73d0e8e10fc1a741018202146411f40bb977e072c64b8cad0fd608bc05d844481c32f4c6528bbf04b6323415b80e104a506b65e98a41103606b20f5c54d0b621692023c047195905be2c5881702dd07a63538a4d03d20f820e9ca4d077a074a09bc137148907a619487c483bf280c2fb876b106507664e887c10d8617b44778849101d075e10f84ca826f04dc0db41d38e2e101a0e7c4a90f5505be252816e8293104c0a441c585ca0b9c2bd81b68387055c1918700832b234c1a480b681db03b43a94111832a044208ec10d043211ec3bd40dd823a1242065ca4101ba032a0e0cd6b0eb61a1c03187af0ce200842b3402b8056369a0d9c66f075106b63bb83a8834f143404f41a38b16202418184a10945067e0f182ee83371f442bb4003800629420cbc7030e3614920c7c5850b9503062a580c0831b087c41141698d42391c0b4417788c205da054ca13015105fe2ec89a50e2905464d284de829705440e541439c8e09820a0c7df0ca104d6232878c822720d414f40cf9b8a13fa054c8bb0ebe1812001c00304dd010e232826509f9000e0018a41043e010c0a082a08087000c520821f0542270c0018a41060a290c0a180a9027e04ec14680428153293c17f827c814b1c3438f40438362000c520821f03e20c1402180cf0006290410f81f10f760c1409d87c10086119405483a3104a015c23f859b011a02941f9857b04e9033e3dd87e5027e04ec4e187c109fa0f8430885ff0066033c4128310819f1f041e180a911a61bfc0ef40a984021f041e188d30b9215943128057011a0fcc02c80ce8103178404040438086000c0a08a41043e0a82050c0a1015101c66ab8112808729040218a4f00060c1452189a50fca13c413a81b7086e050c2bd820302c213e419889c3132d010e0018a41026a13c409d81b6807301c4409857280231db426140038006119c00840038086290c526814b149e00e400883a314a2000a0bcc36314a105462a1883c80eb05e42a181508087294413c8011143618a452682db0296293c232824f00ea09f414a85651002010c308416981a638fc11e8261018d055624d8155054a389a0a9ce1b02a5056e6ab853282ab167424c41538b3a38c20a4cdbd1b9d04b66dd848c81bf36ec6e740d9889a11a2005c00b08d1034e7388494818f39c4229403f8bd600fa058c59502ad02b6179835a806f00dc5234059814a016204fc58301b101ee1c48a4e80df04bc1fb40618fc604b2023c1cb0a7d00460088a50807f1fb406888d3100d006e16e806e802305a45e98c3d02f2323464b85270cfa145c0a4844d08d2290c314874f093e29040a58a4f007e389c0308ca5195a06c4024837102761e4425580f500221fac06f8cb900421ec40568c5306e6076c14480470036032404681c111a61d8c415829a8023293c13d8049036209e472380110bd236846ab85330582355c520826f1ad61a1c13d804902761e440fd81b1149e00442f48da106e208943ff86a9001e041c6d98e7106660f3c6ea8e17013e20ac058847901a60b3c04687af003636ec063848f00f61fb2069cdb3079e281423c869f0f9a0b3c469887f0f5e1fb46dd8645091d02c67388a41044a355c6ea877b018e034c023830b0191027e6d98e710f82270c52082251ad60f3c6ea8a4f04fa185c3b188030d3e015c04680d10036031a03dc34505d501863e08a430c521d3c19981490296293c3518a03036201241b8813b095603d421a86e10c4a234446486171056027a01fca4104de270c0a48a430e9e0894199814b149e0d8c23d803f05ce0b9403d855300061e6c216827f0af201842bd80490f2212ac06d80b107060e0414b827d06f60eea004c8d114321dbc004407b829200fc415826f0f82270c52186290e9e1a8c03d8a0304fa02dc46888c90092027c07a834c813f290c0c384350e221b84275809f0f9905260a487a3149905265268149000617220a5ca51029605a20a8c17f0eb1053e470899f13721cc201fc03f0f360a420a5ca4304f218a44e182ff0fc9052646988cb0d0904d652682db00ea1592092c10d0d69048e6b58d57065e148411540a981520faa088c0470319042e24e8a4e81d706e407540f997c61ee418b871881db19bc11b40e594a20b6c1ca40e181321512063ce17048a14cc34382c10dd2031a06fc7eb07a618c206cc62706bd031e70b8a4f0ce6139c2eb40c3801611a464681d681830b1c34d40bf8ea619bc1cd40bb8eee02640ed40ab8d32159a033c0670f5d02062d780810f4d02665f185b717c1025631989cd0ea9024e31982ac811318a44d38a15100101ee3a78079010a1302033c7eb0d0d00ae6b08d730055008665d87a91971007e010801f0ce5) (ReplayFast.packedGroup 6 0x1df4520402980b600a42c2858105e602644e187df1166188a014c05b14a206c452688bd013220942a9875d013a03242d38a41005229144e187df11961f0445a87830c6a01f406b87bb08f6020c019802f0ba625b40ee40c9949a293c1a9854e817f389c125409994a2290c520878280b7016c137407d8362071202dc0bf149a00a45228a4100b601f404c88ef14a2154c0d881c507861d8c3e488d30d3e1b84376817c8133290452881b1038a0f0c3b188d30d3e1bec333407d871a293a02dca51148236cc0148a45043e2f4c6298bbf019230f412d8d6b017e29341e78dd503c6052c33e80d91b42333c65286f9036218d43ad81c504420f0c11888d301ba1eec3b1847b1c4e01f45df81e3029619f406c86f90eb608841188bd304b6238470b8c8d006e112403184ff0c260964350858b093636dc069802b047a06b4063823f1c6e38e41bc83cd0796194c02d407d806602646ab89f10d0e323401b8e17004e170c224807c813329343e08625011a36841e78db3177e078c0a5867d01b21be43ad82210462329461e825b14a2270c6b58dd50aa600cc0e88d570d0e323401b85c309fe184c11980991052209c06f875d134a176410885750a6a207a06fc07d004d02666d98c3d0a2a1fc42498525013213ec29640dd9386293c028827c80fb02a400e810900f903265288a410ef902fe5218a510efa2902054cda1005636dc06f861302a60962041c55f0925016614e88bd0dee0894300403b81062932014ca510362097c01d805904de1f0446587df149a22f44128a4104361d7430f89c5015223bc47688eb022225b40ac81f3065200a2054c7df02a2293c52680a9117a187c2a98141087a285c45985a70f82232c3ef8a4d104a22f42a985370f16015c09881d30b7203242cd830d0f7501665208a510f0500ee5288a4104be27145268059053a00ec174882904ee0f0c46983490f8203ea01dc03b04dd020e1458289070d00ee02c825f053a290452683cf17a636843e080bf11c223ac3c18c3d0c7e00ec0418d5701ba071419f85c90cae0c3a06ec3d31b6637541ed8ccf18a2323406e403b8362290412f8059017e1e0c31f8c3d11de29343e08a031b661d7430f8bd3199e00ec0e283c30f92234c0aa86ed0c4900ee6ea83db191a238470b8da1149a0f3c5df81e30cfa0364628825b00761d6c1108231089235ac1e982f10ce2018c27f861304b2162c6db802b075219bc3968d570a45037670b8bbf03c619f406c825b00761d6c1108231089235ac178867100c6148c27f861304b2162c6db802b03661cb205fca4d00b229043e087f91406097c2fb861f138a16242988083017e293c1b1875d149a154c333829104fe07142e284030ba6057414480dc810706e40dd856480b329046ea825f17a627145268ccf0362086c3be86df00b20ba441483c311a60d243e0808311da05ca041cda1149a0f3c6d981e30cfa036437c875b044208c43e08d6b187a0f6c4e280fd177e078c37c875b0c3e355c3438c3d194a36cc3ae89c5149a154c6d089f10e9a26942ec86030ad605fc19180830be6060c33382370d060cd421585c31c2a0fb413484ff0892023430986250ff605a207eca4f004e1eec3418c5108f6199c16c866906ad0166520877d187a086c0d881f10dbe13b46d98dd5149a0f3c12f83db17a63684667826f0f8203f44708a4f004e31440e2817502761eec308859b0aca118402c800c81fb2934520826f0f82097c3be81b1187a1b7c6d98dd5079e0f6c5e989c51b42333c05f8a4f004e31440e283c30f761a0c3f281950bda199a07dc3230c9502fe4e2874d04f902665df825b1baa081427f861304b2162c6db872d01f60e6c3bb809903b61a6c64682b6804f355c70b8bbf03c619f406c86f90eb6088411884491ad6329412d80270e5203f429184ff0c2602fc12c4173864611ca0aac7c1149a154c0ac896f0d8a1b1a00bc52309fe184c12c86a10b1605546db80d30e5a08f400b80c706f208fa0a1c72f0285054e0d7807f0345050e0a9815501a6050c0b9425f94a2290c520877c805735ac0154259949e385c12441af9b4229342c581af034735ac0d1424982a60554069823d0287031c11f8143054a389c28d419d8be223841df83230d4a06720b4ca4f1c2a0c540b4424785b209da03ac1270599011e0f180750cfa15dc6528237008e0e5c1b087ea82931a1c291837d025a05242248da3092e0f3c12441498e5a09640a482468477290c4d2823a83f327b40fc424d8eba1764126423b948613bc2ea815c84731a846db823f0b1608e428d823d1c7608ea12ccdb3045d091e224824682d3125c0b44247892e091a12ac6870f5e13fc120849701a608f4063823f0d42184c12b8dd51b6e286c3968ccf0e65094e3d7824a849b12e40d2424b892e092627f824781a6184c11e86a1047e031a0c6ca45027606320a5c1e30296067a0a1ce41028508fe71f81428477391c12f40d39c8e034a11cce47072504b63e9812c845f121c096422b890e122201dc3d9007508a62428da883bf1a8c0ef41c385e6070a0e7c1cf14a104d609a8a508087010c52840ad8bca02b20fcca1303f1082e1058a46814b02945234163881611ba054c9a70151004e20f8162801b004c00642218486056a0ffc1b9037615920fcc8bf13460f920c7c125039d05c62c2835e8223))) (q (q (ReplayFast.packedGroup 6 0x1cf43b385db06d2055c076830b06da023421f87a1026204e422d871700d10116526800107ba1d442a9827d008600d45278681023606c4520821b0c6627143a5805511da1844076830b0089015613e89c500020154398406981ce0f5a02ec7630f76200c23d850d048d00ee14685ff026603bc0b286890075016627282b10ec60164269869e809f28543a88a4d0aa6010c520821b001218cc4e283c301960114173804f00fe17b43d284e3083213940a388c903a5013e3e08a4d0aa60a24145815d10de27a40f585ad0f66079c128804f0bfd01660d884e3103a205431e815d064e1e941de40558c661d44340874b142a00245268553138a0f7402a88d309ca051409881d30caa16b422d40558d02290410d8a4d0aa627143a883c3008a03b40b3828d04f5011604680af0f4207ec22d40438f82028a01ac0010f8209f452685530c6627143a888e1055e27c404a86770f3a064c39e84f5005a1bc404788030c1e234c14483c305d20bf448583e2805b29344f885530ea209dc0ab856d06da1e5c0ae402983621d8c21982e70bfe09ea013c82b04ee23b42f985ab0cce1502003c7c105b20c8a000c9c3006a009c5018001000e20c447587e70f7e24dc2f7826f14060c42003c26f006a29440148007149e119401385bd005a290c1d5875d0c0213e4127804311de097414e86190dee01640008a030f821c8c3e08a4f08ca093c16d832b05ee06f4188889b0b41010e01a80270b7a00b4521829d0c32180437b83ab09f206843ae80010c4610f41378a171426280c3c588cb0f8200cc2848941024205742a680b90b5222642d6853a805b00a40038a4f049e00d45288465005a23bc1ff810b004e16f4179815f0f1d00b60148007149e093c01a8a5108ca0ffc04c80011482009c2de826f148a049c527821f14061f7c46587c100661b8c3c581a90d620804087815f024202040ae816b08021abc1404001800e293c5208099148a087c01a8a51004e16f45018029005a290c14e861900ba01a4000883111d61efc2c6806d00aa06342cd8045027e08d4021406d94060e8c3c588cb1016026c29c884300d9017601a80270b7a00a45208a510132001c0168a43053a18643ae8a4f06c611941278a45043e0eac300815f09f205c412e8057073a0e841cc81e1027609940664045831a29142108055149e0d8c232824f043e01143ab829903de08b41d0805d07f603dc03d406d842e089c1318512805b293c1b18465049e291410f812707fe01d41fe822d07460e6435d4007938600d401385bd005a290c14e8619042216fc300806d11c216343df875d03f217644d28a410132291410f8a0300520b0c23e8a17000e291410f8a51012201540c6821d074a0ae40dd8272812316f4521829d0c3208442df86010f7e280c4658207016d001e41689410c922514481831711fa043c050818b01220574270824d0a9a156c3728411000e0a8a050ca430b7a084430087bf14060a742df8619105a0c42048ca43014210bc27d83f8805b09bc0164075948a09b40eb402d8132291409388e1006a009c2de8a030746270c3ef88cb0f8206a40168099148a049c01a83a300ae290410f83a500521b52016c02d0bea1f6417084e10a9a032404880b111fa240403a40c98cf623e447a80748133009c01a85bd01320bcc13780c88133009c01a8a510b7a00a406e8035004e0544521826f01310376527824f01be290c14e86190392037206fc029004e2944527824f07fe037652785f7138a280c2c481d50a6103264658480813316f426a85f111c217dc4e28a0307461f04298850b0a1a1a444a484b311ee23f448084e10a9a03fc03ac5c503da1092038cd6b0456355c291403594a229040138a0300520cac0ff82db04de09ec18e827d11a613944e187c1035200d4265821a806b290c0388a4f08ca184401a8941006604840ae855b013101c6470874d026e0bfa01ac46505b61b2c13a402f843204ec08380350029009e1378027005200bc52881b100e2035c23287c111961f7c4e182db0f76184404188ab0c45009e0178071138629440138a4f11c211f40d881b7148101c65218a510efa290202dc219024e040c19d81b1021a04741d78299030a0d1c0c8839904d500de1d287aa805f2944137805b00520b6c19581b11baa355c0138ca5199e2efc0f18d6b13861f0430b80c908ca00c43dd80750c2200cc4a0820f187a072c37c81e50eb614cc3438db304fa17ec40681a900a219a409083df1c2e314c0c185b304b62f4c6468037024601c4291802f045208bc27f8db70892184c0b782488193270c02d81b1149e09f402840998c4a21b444582fa80b706c45218695148100be5df8209191a058a013c029004e29140178151149e016c47780e480b72914017802702a2293c02d8af7005229440d885b511961f04064826f0f82293c23281b1138a02641b18083140a20e206bc3630f55032616f81130b7e1eec16c40998f821b544248083806602da02dc029148a00bc0138151149e016c47780e480b7291401780270c3e0502013c0291baa2914017861f07b627140cf8c51199e016c52880e503620b6c0188db304fa09bc47780d70f760f0c3a6866711a61f040198a4117a617cc14981a9032a0f7c3be850d04ee30f46d1802680fb0394527405b948a271452788e10e9a09f2017ca4314a2) (ReplayFast.packedGroup 6 0x2f4c17c80bb01c20884343820500e2148c27f84490c260964054858b1b6e1cb400f80190cde152c225400d9552185c3b185fb08f60012004ca4d0aa600043a888e113e21cc40c983e30416242c332400780021d444e28633000e0cac16d827b09ba0f0c13e8275046a234c02c87c1001217ec27281a90a1a00a4006876b0bee280c3c98a1509b21c242ad855d05e6162427980d70d2500360008633000e09f44e2802705b60cac26e83c311a617ec28687c103522f4c52080091ad609d413d82351b6637545df81e3194a00b401d8c51033e285406186f9006a06f42a68547001a0edc16482f3039e293c70a8e2703b20bfc0a78d570a4a290c61f80f9048a120c0238101029100d600089c50c66001c13e82db0656137401d873d142a290410d827b04ea08d41e188d30bf600b4286802900ae1f040d484e5001201643a8803d03c6000400382db065609ec13a823504fa137452083c311a617ec31989c5005a067c37c8c51018600ec50a850d00521f040d484e517a600246b58db30ea20c5447082ff029e355c5218c3f048a0624053803905721d8c30e8e15021e0e9c3248001142a329400482db1baa2efc50289f710920ce43dc8047020214cc01a403d949e0a7c23282ed0f761a0c16c861102c2022c01e86670efe147408b852f05aa074432e804f02ba07ac392814d0b6204ac20e403d8f8214c42c9810f050e073a01dc7550fc201f201ac00100121d4421380e90072065c30e8149074e389a013c001138a001c13e82db0786234c2fd850d005218cc013800705b60cac26e83c311a617ec28689c504fa1f040d484e5148209d413d8235006a17dc40c8044806b00044e2850d0052015c5208633005a00d439e87550fc201f201aca410436154c00080090f82271402c88d30c661d443a580350262154c5208001138a016446986330ea21d2c50a803b05b628144fb87bb06720ad45278427022a1cc201dc59b032a21d42dc85ed0bf900d650a83dd0f8220fc4238873064e023401d81cc805b063c0024029875a064a003c001000e2934415827d14821f3c02a40078002293401489c5005a160c3a48059138a0004319844105e626642028a030bee1a8c2a9875100121f740038531033a02b409e8a4f01ea05e41e0838b00f6084c194805d063d00b613780010ea229342a98029148200b401a86330f26285450c8441140617dc351876b138a1f042b18043008a1a3428681a70de2136433c8a43007a06641718127088d0176213870b01e501163e080010882280c35185530ea20bcc398820f0a6210142598a4f06c60f043608213086202b40ab85cd02ce065423840438f82280c2fb876b0c66271427484190dce0bcc3988531028e041418481950f9a023421f403584de010a016ca4d148218cc3a8879314321a8c3b58553138a00b42208a030f820c8c0b383f103be099c238402d8bee025c04e86790d1e1a2c079402984de00044e2827d00b2293402a803500021d44526855304fa010c3e08633138a00a40d386f1011e290c40188d307861e7c52788e113e219dc0c980e907c60a2448582fc805300d40008751149a154c13e8043138a00b4527802900e623ac2c687990e62064c0198845009d00a63a88a4d0aa6010c520821b0012271413d8029118601140b385f3051a01ac3b1404584ea09ec34081b10ea2055c0768161011a15942ff857b0f4212ac30380f5008900a655486810ea229342a980431482086c3e08633138a0f742c8811b007a00a4502847b109a001416c85fb077603b4469861708b62174065879f03e6103c2718405018901662c1857f05e61f5a02ac7c10c66271441588270786234c401850d0d02009a019c5530ea20f7408d8029140a11ec426803302b9011601c8434807700e4213402d949a271400088e1055e1e740c9802c806b1f0413e81b1149a271401a8a4f155200ec415861700b900ee13a8aa904f600d470b8a4f177e078c0cf86f918a2030c0008751149a154c13e804317a606c46b58ca5079e36846d98633138a375401d8d57048a01140d386f1011e290c61f803d0b2e17ec1718be30c2e011c173828d0a661a1c2ff813301de01bc11884bb0202036c0b2810f089213fc2918689060e184c2b3873d02850116526803b006a00043a8855304fa010c4e2804500e623ac2c687990e62064c422804e808b293401d88c3118200d452780010ea2154c13e80431482086c00487c1138a1a04022873d0ece024c2ed815701da0db404687a1028a2014094871710ea047c3f9806902b9011634081b11482086c00487c1149a18cc4e2805511de23b417980ed02c20db404685650f42011421f830b0f7607a40ca4045949a0d541838283023e043c4f4806f008901563e081b1138a0154469830b0ec61eec23d808280ab09ec31989c507860a340b3815701da0db404687a1087e06d42fd835510d2045a027c0bd01d20f8c2d48647042901161538a42807709d4554827b006a293c0008751149a154c13e8043138a164401e803b149a00042c8803d07ba2aa401a8a4f0ea2154c13e804300121f0431989c511d616343cc81810e62064c0e48213142a1cf408d8297009e234c1858058807701140d3808f148617ec171861705ce00ea022ca4d00020f7401a8a4f0ea2154c13e80430362290410d80090c662714340811b008a)) (q (ReplayFast.packedGroup 6 0x7f452880050f222902002c003025e29440244003800e290c002833314a2000c522861f041a0024527822303621bac28883d1014a06f400f8a4c801300140018a43148a187c042807f00f208ea003c26f000629140028a430c3e29440d881f5044614443018e171aae0f1461e81ab0c9a31440cd83db17a61ec41cb853302da27141b3805701a219cc6d98ca5002201fc03c82c9004235ac0048687149a36843d783cf025a13fc12080071ad6293c0b68a43148a187c0fa8223138a0d9c02b80d10ce636cc5e980111aae29440108c5108f61d8c646808704f2135c291872d1b6e095c12c858b1baa0c4a003ce27092e09e412a80d3047a031c11f86a10c2637540a088eb11da0442002c26f14a206c452887c1000629144e68a430c3e006c526800508060a7450182891482002c003800d05d220a44138617043606fc05981f0801b000c5228a430c3e27343e0801b149a001414e8a0308060a24005800711a223242fb80130ac621bc0ae855d03861a3440981190e2e1242005c7e3064609dc2ae886e800f200c37a84ce800b09f46ab801b149a0f3c6d98da10006290c61e81ab0c9a31440cd8005148a0f6c5e987b1072e090c0ad82310046232c6ea861f139a09e417f8e170892293c3e08a41043600fc6b58687001a001c03b806508360aec3d78933017d001e0068003148630f40d5864d18a2066c52283db17a61ec41cb8d6b0d0e294400d802304f2232c46983c305d2187c4e682ff149e01240058a4d079e36cc6d080050486056c1188dd51c2e1124520821b0f820a24437808d004a06d41bc8e27000e00542ac81a705e500360018a43187a06ac3268c51033629141ed8bd30f620e5c6b5868714a2006c01182791196234c1e182e90c3e273417f8a4f0092002c52683cf1b663684002824302b608c46ea8e170892007446888c9194a00444cb8991087a269c1a1800d00ca017c3d7873d199e00646468451015100361b886a91482086c1e787c11b660a24437808d0b8e00940da80d506f2389c107825506b211e4167400b949a0f3c6d08c8d1aae291452183db18a230f45e987b1194a0adc4fb8db3035619340cd8005072e090c0ad82311196375430f89cd05fe385c22488d1119200446b5800d019e184c12c858b1b6e003c6678017126224847138e390015005e0448a450c3e273417f8997132210f4275873d06860aac02f84d70c1a005a011c01b149a000c52289cd0f8206a414488030a1a290c528861f04f20bfc52780230c3e273417f8a4f0f82200c3dd82e910e6023421f830a804702dc17482770d0617cc035401b94a200260018a450fca290400d82db139a290c13c8051149e04d413d4007948630f40d5864d18a2066c0028a4507b61ec41cb824302b608c42248497194a00446b58ccf000e006464684ff0a4600243098238801732946d983970486056c1188449092e034c11e80c7047e1a8430984ff1aae002a00fc2db076d00761a083fb02ed00666528c51148630f400887b10169005e70b8a4f00c6005a00ace170a4a0b241294013948a1da41544011859631445228a43187a0f6c3d88728801f35ac05a85230011003626d8d6b00160074084856700cd002e26d8d6b056e0ed434380630f5e02ac26b4001800209e2004c02b0e5a007c00c80c0800f1d6c0318203038100163e8800a8003291c0048007000200345278633148a09bc52883a308ce00140188a4c801b00040038a1b13861f7c233803b14990026137800d148a2384000800714361d441d189c30fbe232c3e084550bbe008c2ed81a90b7e002435184af040e110c25f890712160692004c00714a200043ef800d148a0e8c0028a41002612c452180090f16015c02d400d8002001c50d87608013000400384671499001e5288001000e2914004832b05b609ec26e83c304fa09d411a88d313861f044018057000a290410f89c3148a00c452780511486049c01b4009938600040038a4d001e280c3518553148a1d44004882b15f20f0c46987c110da1b840068189149d00261378001000e293400786a30aa62914008802702be18ec2c187e300c20024527800d05ce0b94146879f0af6041c00a8a4301ea03c41128555030e27a401640278002003c0088007149a29040d884410d46154c522875105e6009c02c8029001e29343e087f91406234c0ca81a90bde0112014c3c30052293c3cf8a430c520a74300808906d6070c2c6802f118221142828426805f154c3a8809d006500b646084ea8053071c3ce8156804f1f042208a030d46154c3ee83230c2a18040e380eb149d003e5268007148a00040d8821904fa003c41583c311a629041a489c30f82200c02b8005076604941ba857b0749003e13e8007148a08640d88001149a154c3a88a4104f609d44e18059004e18ec0308009149e0034173830b051a1e7c2bd85ff020e00540078a4303ee03d427c809f0aaa16a420b8057000a1014065804b005e0afc0098579009a10340718052804f000413e826f13861f046b5827504f629046d981b1177e001c629814b03c61be46528a4d079e154c6d0867d01b229146ea8029004e000401482190362154c3a888e113e21e74398817b07c603b447c808d0081009e5278e17001a0b9c146879f0af617fc0838015148630f464680f1011227a413f8d5708f6001440188d11192) (ReplayFast.packedGroup 0 0x52380010006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4088000809000000000006000000004000000084028000890000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4088000809000000000006000000004000000084028000890000004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4088000809000000000006000000004000000084028000890000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 52, 55, 59, 75, 77, 86, 91, 122, 157, 158, 204, 207, 215, 231, 235, 242] 0x4088000809000000000006000000004000000084028000890000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 37 ≠ false
    have hv : Q7.OrbitH7.ext p d 37 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j7.mp hpred)
