import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17e2e45b897)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1021fc3783f) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1e2344678c9)) (.fork (leaf 0x1d61ec3686b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1be2fc4f897) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x17e2ec5789f)) (.fork (leaf 0xea1a432825) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x10f1ed)) (.fork (leaf 0x1aa2d44a893) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b23544c859)) (.fork (leaf 0x1e61cc31833) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xc214426811) (leaf 0xba1540e815)) (.fork (leaf 0x1d22a453889) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1f22e45a839)) (.fork (leaf 0x1be17c2b81f) (leaf 0x11d80a))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239454869)) (.fork (leaf 0x19e2bc4888f) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe1bc2782f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x4e01c)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1ce1bc33827) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1762744d88b) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1d6394718c3)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1622bc4782f) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 91 [92, 95, 75] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 87] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xba1542681d) (leaf 0xb5563234))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13623445883) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b235469895)) (.fork (leaf 0xfa1b43282d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x110a1f)) (.fork (leaf 0x1c22844e891) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c631461883)) (.fork (leaf 0xd219c31847) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1de33c5786f)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x1ea1d432855) (leaf 0x10760740c))) (.fork (.fork (leaf 0xea15422815) (leaf 0xde19c17827)) (.fork (leaf 0x1762bc5588b) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1822f45d89d)) (.fork (leaf 0xe619431823) (leaf 0x11f88e))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1d632c5586b)) (.fork (leaf 0x16224446889) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee35c63857)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x11620c05803)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1d633c658c3)) (.fork (leaf 0xe21a433849) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ea3945a875)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d2394718a5)) (.fork (leaf 0xfe1ec3985b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1622b448831) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17e2dc53837)) (.fork (leaf 0xfa1742d855) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ce38c63867)) (.fork (leaf 0x18628c41803) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x10e1d1)) (.fork (leaf 0x1d61ec3584b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x112a23)) (.fork (leaf 0x1c22844f89d) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1161bf)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd159b244))) (.fork (.fork (leaf 0x10b13d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x16e2644b893) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1181dd)) (.fork (leaf 0xf21d439855) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x10c151) (leaf 0x13a26c0e81b)) (.fork (leaf 0x15e2b45588b) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e2ec5589b)) (.fork (leaf 0xd619c32863) (leaf 0x11e88c))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1da3ac5586b)) (.fork (leaf 0x11218f) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ae34c63857)) (.fork (leaf 0x10a16f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xde14427847) (leaf 0x73066)) (.fork (leaf 0x1171a5) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x1d232463889)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12689c))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x13a26c4a81d) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021e43a859) (leaf 0x1348b8))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x2023f44087d)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 5 (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(bitC h 45 1 5 (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 5 (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(filled h 50 (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1722dc54839)) (.fork (leaf 0xbe16c2b84f) (leaf 0xb956b236))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1e23a4738c9)) (.fork (leaf 0x15a2744888d) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ea3746a855)) (.fork (leaf 0xe21bc2782f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x2023fc7e881)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ca354628c3)) (.fork (leaf 0xee1bc33863) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1722644a889) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023846c8d1)) (.fork (leaf 0xf21dc33857) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xba15426845)) (.fork (leaf 0x1da2b45582d) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xe61ac31843) (leaf 0x120890))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e23b4758e5)) (.fork (leaf 0x13625c49883) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1b235c6a859)) (.fork (leaf 0xf61dc39863) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x7a0b40e80d)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1de33c4784f)) (.fork (leaf 0x1d21c434865) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1be2844f81f) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1d239452865)) (.fork (leaf 0x1021f43d86d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x1ee39c5b8a7)) (leaf 0x3d05e0b816a2904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1722dc53837)) (.fork (leaf 0xc21742d855) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x14622c41803) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1e234467891)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x17e2dc5789f)) (.fork (leaf 0xea19422825) (leaf 0xcf597242))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3b83f0700dd1b43304e05c)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d22e454889) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1171b9)) (.fork (leaf 0x1021842c851) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1101e9)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x10116f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x5d03a)) (.fork (leaf 0x10f1a5) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ce35c638c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xd219c32863)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 91 [92, 83, 27] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 23 [19, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 110 [109, 112, 102, 126, 78, 46] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(bitC h 27 1 5 (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(filled h 28 (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xc217c2d857) (leaf 0x11b806))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1962ac45883) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ba3646a855)) (.fork (leaf 0x1da1b42682d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023f4768bd)) (.fork (leaf 0x14e29451883) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1c634c61883)) (.fork (leaf 0x1ce1bc34867) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x2023c4768d1)) (.fork (leaf 0x114197) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2023846f8d1)) (.fork (leaf 0x10a175) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1622bc1882f)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xe619c31843) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1a22c448889) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf61d439833) (leaf 0x12f82e))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x12222408809)) (.fork (leaf 0x1ce2bc53827) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1de3446788f)) (.fork (leaf 0xf21a433829) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23dc798b7)) (.fork (leaf 0x17e2844f897) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x102a03) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x16e29c4b837)) (.fork (leaf 0x1ba1742d84d) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x15226444809) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1e6354698c3)) (.fork (leaf 0xda1ac3282d) (leaf 0xeadce252))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023e4748b9)) (.fork (leaf 0x1822844e899) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x2023045c8a1)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de3ac678af)) (.fork (leaf 0x16e27c4b893) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ea1d439865) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x14227c1081f)) (.fork (leaf 0x1d62ec568ab) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xe61ac32863) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1de3ac5586b)) (.fork (leaf 0x14224447889) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1021c437851) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x2402803004003004)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1b234464889)) (.fork (leaf 0xf21a433865) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x109145) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e63ac71863)) (.fork (leaf 0x1021e42c839) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1de33c5788f)) (.fork (leaf 0x1622bc54831) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1822e45a839)) (.fork (leaf 0xfe17c2d81f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1d239c64869)) (.fork (leaf 0x11218d) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1bc3384f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1111c5)) (.fork (leaf 0x1ce19c31827) (leaf 0x12581a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x1e639c728e3)) (.fork (leaf 0xee1cc33837) (leaf 0x133836))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xee19c2b847)) (.fork (leaf 0x1da2b45282d) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1822fc5d89f)) (.fork (leaf 0xca18c22825) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x16a2644a893) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c23646a859)) (.fork (leaf 0x1e61dc39863) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1131a7) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d21a432849) (leaf 0x128820))) (.fork (.fork (leaf 0x109147) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x13e26c4781f) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1da39452865)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13683c))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x1be35c678c7)) (leaf 0x3d05e0b816a2c852034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17e2e45b837)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x20220438841) (leaf 0x117e2844e)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1c234467891)) (.fork (leaf 0x1d61bc35863) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x17e27c4781f) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1ca1a432825) (leaf 0xce595242))) (.fork (.fork (leaf 0x104139) (leaf 0x1161ed)) (.fork (leaf 0x1aa2744c895) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xe214426811) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d22a452889) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1141b9)) (.fork (leaf 0x1021842f851) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x19e2bc4788b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x5a034)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ce1dc33827) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x17627c4d893) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ee1dc33857) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1b235c2c857)) (.fork (leaf 0x15e29c4782f) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 91 [92, 95, 27] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(bitC h 27 1 3 (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xfa1742a81d) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x15623c45883) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1da1b43284d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1822844e821) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1c631c61883)) (.fork (leaf 0xde1a433847) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x2023c4778d1)) (.fork (leaf 0x110197) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1141df)) (.fork (leaf 0x103175) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x620bc1682b)) (.fork (leaf 0x1762bc5582b) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xd619c31843) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16228448889) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1e61dc3a873) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1d633c6584b)) (.fork (leaf 0x1d21c434867) (leaf 0x12789e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1f23dc798e7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea39471865)) (.fork (leaf 0xf61cc3585b) (leaf 0x13583a))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1101b1) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(bitC h 57 0 1 (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17e2dc4b837)) (.fork (leaf 0xfa1742d84d) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1de39c53867)) (.fork (leaf 0x15224444809) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x14227c4c821) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x2023045f8b9)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1de3ac7386f)) (.fork (leaf 0x16e27c4c897) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c237c6789f)) (.fork (leaf 0xfa1d439855) (leaf 0x105603262))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xce19431843) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1de3ac7186b)) (.fork (leaf 0x11718f) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1021c43786d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2102202402803004)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b232462889)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x103145) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17a2844e88d) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1021e434859) (leaf 0x110619268))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1622bc56891) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1722dc4c839)) (.fork (leaf 0xbe16c2b81f) (leaf 0xba56d236))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23a4738c9)) (.fork (leaf 0x10e18d) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1aa3144a855)) (.fork (leaf 0xfe1bc3584f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x2023e478881)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ca35462845)) (.fork (leaf 0x1ce1bc33863) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1b22844c889) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x202384688a1)) (.fork (leaf 0xfe1dc39857) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xea1942a845)) (.fork (leaf 0x1da2b45288d) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xd219431825) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1a626c49883) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e61ec3b873) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x13a2340e80d)) (.fork (leaf 0x10d1a7) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf21a432829) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x105147) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13e26c4b81f) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1da394628a5)) (.fork (leaf 0x1021f43d83d) (leaf 0x11562326a))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x17e2ec578ab)) (leaf 0x3d05c0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ee2e45b837)) (.fork (leaf 0xc21742d81d) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x14624c41803) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1a233c48851)) (.fork (leaf 0x1d61ec35863) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1101f7)) (.fork (leaf 0x14227c4e891) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1121bf)) (.fork (leaf 0x1ca1d432825) (leaf 0x122894))) (.fork (.fork (leaf 0x2782f03e04007a0e81a01c) (leaf 0x1e23bc678af)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x10e1dd)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x104151) (leaf 0x4207c0e81b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17e2f45d89b)) (.fork (leaf 0x10218428821) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1de3b4758ab)) (.fork (leaf 0x10d18f) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ee3646b857)) (.fork (leaf 0x10716f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x6d05a)) (.fork (leaf 0x1131a5) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1ce33c63847)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23d4798b5)) (.fork (leaf 0x11719b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1d639c718a3)) (.fork (leaf 0x1021e43b869) (leaf 0x10e615428))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x2023c440871)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 91 [92, 123, 27] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(bitC h 30 1 2 (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 14, 62, 94] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(filled h 44 (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(bitC h 12 1 5 (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xc217c2d81f) (leaf 0xb8569236))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d239c728a9)) (.fork (leaf 0x13a2444688b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xe21bc3384f) (leaf 0x12b826))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1c629451883) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1aa324628c3)) (.fork (leaf 0x1ce1a433847) (leaf 0x124898))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1422644b889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2023846e8d1)) (.fork (leaf 0xf21dc39857) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1722dc1c837)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1822f45a89d)) (.fork (leaf 0x1c61cc33863) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x13625449883) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e61d439863) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x15222414809)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x19e32c6384f)) (.fork (leaf 0x1d21a433849) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1be2fc5089f) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1da3a4728a5)) (.fork (leaf 0x10c17b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1ba1742d81d) (leaf 0xb4561234))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1922a444809) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1e635c698c3)) (.fork (leaf 0xe21b43282d) (leaf 0x12a824))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1422744c821) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x19631461883)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x123896))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1de39c678af)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf21d432855) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x15a29416825)) (.fork (leaf 0x1762bc558a3) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xd619431823) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1d638c6586b)) (.fork (leaf 0x1a224447889) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1be35c4b857)) (.fork (leaf 0x1021c436851) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1d236464889)) (.fork (leaf 0xd219c32829) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x10d1e3)) (.fork (leaf 0xfa1ec3985b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1ba3544e895)) (.fork (leaf 0x1622bc48831) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(bitC h 48 1 0 (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f22e45a899)) (.fork (leaf 0xbe15c2781f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x19e2444788b) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xde19c2782f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ce324638c3)) (.fork (leaf 0xde19c23827) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1e638c69873)) (.fork (leaf 0x17627c4e89b) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ee1dc39837) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xba16c2684b)) (.fork (leaf 0x1da2b44682d) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xda1a432845) (leaf 0x121812))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x16a2744a893) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23646a899)) (.fork (leaf 0x1e61ec39863) (leaf 0x130830))) (.fork (.fork (leaf 0xe214426849) (leaf 0xde13c1780f)) (.fork (leaf 0x1622a453889) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1be27c4d81f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021fc3b86f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1ee39c6b8c7)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1a233c64851)) (.fork (leaf 0xf61bc35863) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ee39c6b877)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xd219422825) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x102139) (leaf 0x1121ed)) (.fork (leaf 0x16a2744c895) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c23746a89d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x13a2540e815)) (.fork (leaf 0x1722a452889) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3703e0600b916c2a04c038)) (.fork (leaf 0x10aa13) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x19e27c4788b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x5702e)) (.fork (leaf 0x1ca2d452825) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ce1dc33847) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1762744d81b) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1d6394718a3)) (.fork (leaf 0xee19c2b837) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 91 [92, 95, 123] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 23 [21, 55, 87] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1ba1742a84d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x13623c45883) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ba35469855)) (.fork (leaf 0xda1942682d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023f47a8ed)) (.fork (leaf 0x14227448821) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1a631c61883)) (.fork (leaf 0xee1bc34867) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x114a27)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x10d1df)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x132834))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xee19c1b827)) (.fork (leaf 0x1d62ec578ab) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xe61ac33863) (leaf 0xc658523e))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1a224446889) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ae31c4b857)) (.fork (leaf 0xf61dc3a873) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x12620c09803)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1d633c6588b)) (.fork (leaf 0xe21a433829) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ea3545a875)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1da39471865)) (.fork (leaf 0xfe1ec3585b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x14227c4e89b)) (.fork (leaf 0x3603c0600b11582a048030) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 88 [86, 84, 96, 72, 120, 24] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xba16c2a81d) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ce38c53867)) (.fork (leaf 0x13224444809) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d61ec3582b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1141f7)) (.fork (leaf 0x14227c4e821) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x118a2f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ae2644b893) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xfa1d439865) (leaf 0x1318b2))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1762b4558a3) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xe619c32863) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1de3ac718ab)) (.fork (leaf 0x11318f) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee35c69857)) (.fork (leaf 0x10c16f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x79072)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1a232462889)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ba2744d81d) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021e43a839) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x2023fc4087f)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(conC h 11 (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f22e45b899)) (.fork (leaf 0xfe17c2d857) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e23a473869)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ea35462855)) (.fork (leaf 0xde1ac3382f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xda13425845) (leaf 0x2023f470881)) (.fork (leaf 0x16a2a4528a3) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ca354648c5)) (.fork (leaf 0xde19c31847) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1722844c889) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023846c8a1)) (.fork (leaf 0xf21dc2b837) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xda19426845)) (.fork (leaf 0x1da2f4568a5) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x17a2d44e83d)) (.fork (leaf 0xe61ac31823) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1a625c49883) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1b235c64859)) (.fork (leaf 0xf61dc39833) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xba1340e80d)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xf21a432849) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x101147) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ea3b472865)) (.fork (leaf 0x1021f43d85d) (leaf 0x114e22442))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x1da3ac568ab)) (leaf 0x3d05e0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ee2e45b897)) (.fork (leaf 0xc21742d84d) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1d239c718c7)) (.fork (leaf 0x18622c41803) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1e234467851)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3ec3f87c0f71e43585b076)) (.fork (leaf 0x14227c4e899) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0x1ca1d432845) (leaf 0x122814))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x16a2744a815) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3b83f0700dd1b43506605c)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xee15c1b817)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17e2f45d8ab)) (.fork (leaf 0x1021842c821) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1181e9)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ee3646b897)) (.fork (leaf 0x10616f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x6a054)) (.fork (leaf 0x1111a5) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ce35c678c7)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x10f19b) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1d639c718c3)) (.fork (leaf 0x106a0b) (leaf 0x10e615266))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xea1cc32863)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 123 [124, 121, 127, 107, 91, 59] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 110 [109, 112, 106, 102, 126, 46] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 93 [94, 95, 85] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(bitC h 51 1 5 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(filled h 41 (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1722dc5a899)) (.fork (leaf 0xc217c2d84f) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1d239c728c9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xe21bc3582f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xa213425845) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15629451883) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xd219c23827) (leaf 0x124818))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x2023c4768b1)) (.fork (leaf 0x115197) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x2023846e8d9)) (.fork (leaf 0xf21dc39867) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xee1cc1b833)) (.fork (leaf 0x1d62ec558a3) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17a2ec5689d)) (.fork (leaf 0xe619c31823) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x12e25449883) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61ec3a873) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1322240c809)) (.fork (leaf 0x1ce2dc53827) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x19e32c6388f)) (.fork (leaf 0x1d21e434867) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17e2844f88f) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1da3a4728c5)) (.fork (leaf 0x104a07) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1da394568a5)) (.fork (leaf 0x1722d452895) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ee2dc53837)) (.fork (leaf 0xfa1742d81d) (leaf 0x11a804))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x19226444809) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1e635469893)) (.fork (leaf 0xda1ac2682d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1c22844e899) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x123816))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1be35c6785f)) (.fork (leaf 0x1ea1d439855) (leaf 0x106605262))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xda19416825)) (.fork (leaf 0x1d62b45588b) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xd619431843) (leaf 0xc4581300))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1d638c658ab)) (.fork (leaf 0x16224447889) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1021c437831) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x640a813024043084)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1d234464889)) (.fork (leaf 0xd219c32849) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3c43c8730e41c630851062)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x17a2d44e895)) (.fork (leaf 0x1822c457891) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1722d454839)) (.fork (leaf 0xfe17c2b84f) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d239c54869)) (.fork (leaf 0x11518d) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12c828))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x85)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x19e324638c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0x12589a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ee3cc69873)) (.fork (leaf 0x13e2744d893) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ce394718c3)) (.fork (leaf 0xee1cc2b837) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xa213c2684b)) (.fork (leaf 0x1da2f45682d) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1ca19431845) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1da3945686d)) (.fork (leaf 0x1aa2644a893) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b235464859)) (.fork (leaf 0xf61cc31833) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xc214426849) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15229c52889) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d21a432829) (leaf 0x1288a0))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17e27c4d81f) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1ca31452865)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1368bc))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x1de39c678c7)) (leaf 0x2f05c0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x12622c41803) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1c234467851)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xda19422825) (leaf 0xced96242))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1181ed)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ba3544e85d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xbe15c0f817)) (.fork (leaf 0x1722c454889) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1161b9)) (.fork (leaf 0x1021842e821) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x108133) (leaf 0x10e1e9)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1be3646b857)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x5b036)) (.fork (leaf 0x10e1a5) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1ce19c23827) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x17627c4d88b) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ee1dc33837) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x20238440861)) (.fork (leaf 0x17e2bc4782f) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 91 [92, 83, 123] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(bitC h 27 1 4 (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(bitC h 24 0 3 (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(filled h 26 (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1822e45b8b5)) (.fork (leaf 0xfa1742681d) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19626c45883) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xfa1b42682d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023f4768dd)) (.fork (leaf 0x1c22844e821) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1a632c61883)) (.fork (leaf 0xde1a433827) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x2023c4768e9)) (.fork (leaf 0x111197) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x116a2b)) (.fork (leaf 0x108175) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1622b41882d)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xd619c31823) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1a228448889) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf61d439863) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x18620c21803)) (.fork (leaf 0x16e2bc53827) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1a233c6588f)) (.fork (leaf 0xf21a433849) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ca38c52865)) (.fork (leaf 0x2f43e83f07c0f61c83503a) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(conC h 10 (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 29, 125] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xba16c2681d) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee39c53867)) (.fork (leaf 0x19224444809) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ae35469893)) (.fork (leaf 0xda1ac3284d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023e47b8b9)) (.fork (leaf 0x14227c48821) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x2023045f8a1)) (.fork (leaf 0x390360680ca18822024) (leaf 0xd259d338))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xea1cc32855) (leaf 0x105e04262))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1422741081d)) (.fork (leaf 0x1762b45588b) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xce19431823) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1de3ac658ab)) (.fork (leaf 0x12223c46889) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1be35c63897)) (.fork (leaf 0x1021c437869) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x610a212422843084)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1d232462889)) (.fork (leaf 0xe21a433865) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x107145) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x17a2744a88d) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1021e434839) (leaf 0x110619430))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1622bc56831) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1822e45a8a9)) (.fork (leaf 0xbe16c2781f) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f23a473869)) (.fork (leaf 0x10f18d) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xde1ac2782f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x2023c470881)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xee19c31827) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1b22e44c889) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1d639c728e3)) (.fork (leaf 0xee1cc33857) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xde19c27847)) (.fork (leaf 0x15a2944682d) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1822fc5d8af)) (.fork (leaf 0xea19431825) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1c23646a899)) (.fork (leaf 0xee1cc31833) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xda1341680d)) (.fork (leaf 0x1101a7) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1d21e434865) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x107147) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1be27c4d88f) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1da39462865)) (.fork (leaf 0x1021f43a83d) (leaf 0x115623444))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x1ea3946a8c5)) (leaf 0x3d05e0b816a2c84a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17e2dc53897)) (.fork (leaf 0xba16c2a84d) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee3a473867)) (.fork (leaf 0x18624c41803) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x1d61ac3182b) (leaf 0x129822))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1111f7)) (.fork (leaf 0x1822844f89d) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1141bf)) (.fork (leaf 0x1ca19422825) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x10213d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x13e2644b893) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1151dd)) (.fork (leaf 0xf21d439865) (leaf 0x103e00260))) (.fork (.fork (leaf 0x109151) (leaf 0xba16c0e81b)) (.fork (leaf 0x1762bc568ab) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17a2ec5589b)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x11e80c))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1da3ac658ab)) (.fork (leaf 0x11018f) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1be35c69857)) (.fork (leaf 0x108a0f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x72064)) (.fork (leaf 0x1161a5) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x19231c62889)) (.fork (leaf 0x398370680ce18823026) (leaf 0x12681c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1422744d895) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1d639c71863)) (.fork (leaf 0x1021e43a869) (leaf 0x134838))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x2023e440879)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 91 [95, 83, 75] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 93 [94, 85, 77] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(filled h 49 (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1722dc5a839)) (.fork (leaf 0xc217c2b81f) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1d239c72869)) (.fork (leaf 0x15a2744688b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba35462855)) (.fork (leaf 0xe21bc3382f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c629c51883) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ce1a433827) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee3d479873)) (.fork (leaf 0x1722644b889) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x2023846e8a1)) (.fork (leaf 0xf21dc39837) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x20230440841)) (.fork (leaf 0x1d62ec5582b) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17a2d45689d)) (.fork (leaf 0x1c619c31823) (leaf 0x120810))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1a625449883) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1b235c6a899)) (.fork (leaf 0x1e61d439833) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x19222424809)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x19e32c4784f)) (.fork (leaf 0x1d21a433829) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17e2844f81f) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1da3a472865)) (.fork (leaf 0x1021f43d875) (leaf 0x114621440))) (.fork (.fork (leaf 0x109159) (leaf 0x17e2dc578a7)) (leaf 0x1ea2d452895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xfa1742a84d) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x11e23445883) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1e635c69893)) (.fork (leaf 0xe21b42682d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x10ea1b)) (.fork (leaf 0x1822844e891) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1a631461883)) (.fork (leaf 0xde1a433863) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fe37c6789f)) (.fork (leaf 0xfa1d432855) (leaf 0x107607262))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d62bc558a3) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1822f45d8b5)) (.fork (leaf 0xe619431843) (leaf 0x11f80e))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1d638c5586b)) (.fork (leaf 0x14224446889) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ee35c63897)) (.fork (leaf 0x1021c434851) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e2bc538a3) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d21a433865) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x10f1e3)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1ea3545a895)) (.fork (leaf 0x1622b454831) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(bitC h 48 1 1 (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1722d44c839)) (.fork (leaf 0xfe17c2b81f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239464869)) (.fork (leaf 0x19e27c4888f) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1de1bc3382f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x87)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ce1bc33847) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1762744d893) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfe1dc33857) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xbe16c2784b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xea1a432845) (leaf 0x121892))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x10e1ed)) (.fork (leaf 0x1aa2744a893) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f23646a859)) (.fork (leaf 0x1e61ec39833) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x420740c815)) (.fork (leaf 0x1722a453889) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1c2344678c9)) (.fork (leaf 0x1d61b435863) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1021fc3785f) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1de3ac678cb)) (leaf 0x17e2e45b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x85219bc6bb0ced0cb62cb858686470ffc5a6431787562ed41d643159eca137c7b3430d9f5616847d641bb9f7606ec7de4307923e0c1a185caf316bd0c260a9819c860f24740ce421984322d0a0abc15702ba0682182c3fd16990c0e24b8bb509310c066e782771ba10bfe5a4879910b10bf62678bb909a10bee2c38b5285f32d3c249849b00ee136c0cf42f783621cdc39842f5830e1322179cb5315aa2b02178c1b10e6e1e5439842e787a20f340cf421384262d0a170cad515b20e9a16ec9d113a6067216dc8e5152223ca16cc4530b190b5e2dc858285ab2d3420b83fe85a72d1c2dc80a104c90b460978131033d0afe5a385bb014a099215ec913122e067211ccb4d063608e215bcfdd1fd908de11b8e32856b08dc71842b3846e38ba158c2371c590abe11b8e2a839307246a342ab83923512154c1c91a850a9e0e48d40854b072469f418d831a34e2151c18d1a6d0a860c68d3485230634699428f831a34c20f4c1e91a350a360f48d18851707a468b428583d23452141c1e91a250a060058d0a84eb081c65a426f840e32ca130c2071961095e1038cae84ab079c64941ed83da320a129c1ed190107d60fa8c74841307d463941d198ca08240e88c56849f0824629424b967e1dc2123cb3b0e89091659f864a84872cec319423d88322d3211cc40f07fd08de71380011c51083e1078b42846b048401381268463020c03e422f93aa275c0ce421b868200b41a441fb991632340f5c68b168907a668781b11a2106366968d2f0317062c3b38b470319062e5a1818a83ab34745ce8d1e839334ec0da8d3c838f1b0c5a441c599f633e46678b968237040c672400b801633d467281c30016080c1038cf50236329465a8cc70016081c0f38cf5023633dc66e8cdf199e330c659821b1945070e65c8b951975046e6728c9b17123272005c22f0236081c65b8203195207ec64c81ed1912071c0e281c903aa07a40e1800b1fd63fa460c400b8016309a0e1c1c3186907a60f48c3e83ab075462641c9839231720e2c1c518d9071e0f58c7a8237081c10181e703da07d46658ccd197232ec65a8ca5194e326c64a8c8318ea08c40e881c718aa315c6288c450236310a118cc650222317a117c2070406079c6708ce3199e082c6638cb5194e086e6498c8b17063232105cccf19722e4465d4209841231040d18c428413071c6224207995606cc656420383ce07ec64b41e78406081c0f381d1038e319c6348c6118aa315c6288c450232310a103c1f518ed080e0f68c8483f707ec0fa81eb18f107ee0f68c8683eb31bc0018c7083db31f40d28c7e83d707140f38c6a838b07240e28c5a839307540e48c4a83ab07a40ea8c3c83d307a40f58fe91fce305a0f5c00b184907a60e18c3283cf07140e88c58838b07240e28c48839307540e48c3a83ab07540f38fe71fca30520f3c00b184507560e18c3083a307140e38c46838b07240e28c38839307240e88fe51fc6304a0e8c00b184107260e18c2e838f071461b81c703923f847ef8c0e8393002c60e41c7838630aa0e2c1c5038e3f8c7f08c10838f002c60f41c5985a070e59e8c2880172ce460d400980122f4c00541bd80122f4400541bb80122f3c00541b980122f3400541b780122f1c005400780122ebc0054005800a2dbc00341b5800a2db400341b3800a2dac0034003800a2da4003400180022d9c00141b180022d9400141a580022d8c00141a380022d8400141a1967e2cec5ad419f967a2ce45ac419d96762cfc5ab419b96722cf45aa4199965a002a0cbcb250015065658c800a83272c5c0054191935e002a0c7c8db000d0626468800682ef229c00141739146000a0b8c895001505be3c4800682bf1e14003415d8f06001a0adc77f000d0566395800282af1acc00341558d62001a0a9c675000505463368002829f198c003414d8cba001a0a5c659000d052632b8006826f189c001412d8c4a000a08ec6230005046e31080028233187c0014117800e1874002410f800e186c002410d800e1854002410b800e184c00241098006184400041078006183c00041058006183400040fd8006182c00040fb8006182400040f98006181c00040f78bf6002207ac5f7001103ce2fa800881e3176400440ef8baa0022076c5d3001103662e7800881ab157400440cd8ab2002205ec557001102ee2aa80088173113400440b78896002205ac449001102ce222800881630c3400240af86160012056c309000902ae183800481330c14002409786060012049c3010009024617f8004811f0bec002408d856e0002045c2b3000102261548008810b0a9400440818546002203fc1a5000901ee0d1800480f306840024077833e001203ac19d000901ce0cc800480df065c002406d82be0002035c157000101a60aa800080cf02f4002406581760012031c0b90009018605b800480bf02cc002405d8162001202dc0af00090166056800480af01ec000404f80ee0002022c073000100fe0378004807301b4002403180d60012016c069000900ae031800480530184002402780be0012012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xa1615a8285090a3852142c44f1c45095e1598257090a384a12bc44f1c41094e1588253090a3842129c44f1c3d093e12782a9018e3494150424f88863542104c209054e0a441428d228413110c6a741fb84ae10940fd82530412093c22c45718e862d122b7c9c70e720ab211ecf13047a3c422b2cb4d086a0ff22b1cb4d081e10020b0c1b108ae059c0b0407d834a0304050807c88cb2b4c23243df834a0f7a196c32d16a515860d280a500f90e365a784dd0719157e0d2808300f915765a6899b018a100a2adc1a5066d156612a888a8aaf0f0c5dc83c48aab0f1c5c383c08aa71b7c5ee86e48aa32d143fd8bdf0ff1069e0da84dd02fa08740b581a68a9f161c5a9435586aa04a2181c303169d06ce42d8b48817f06cc05f454d8b062d4a2a5c58b16a515264118b468a8f1fdc5a245458fea2d122a1c7fb168915064108b468a73000445541b983722ab229bca01169d06f60de85f8880b10145a6453588062d32296c401169914ae42b8b488a2f21545a4424b8316092a15cc0010571124e2498b4e8a2706c40b041a3834a01f2017c1a3005d085610a8b42861f0014187449b89362d3a248c491169d125e24b8b4e892b12545a7449989322d3a287c1b5034d142e0dc8560842308445a14071800601c2284c18b167e1db2156c1b10e6109a61348b4684d709ac5a3426784ce2d1a003c007055909b61368b468a0b2b1c5a9400980122cba281cabf16a5140642c8b4889f71fcc5a244f993fa2d3a27bcac916a513d65628b5289e72b045a944e18b0a2d4a260c1a50ced0a2e42d8b4884c3214c5a441f58012180a0e1c4e109ce2d72063c28b018e340c0e28cf919f634143898ce519d233540fa8cb9038e32ea063c4c104c233940e184c1018e07d466b8cbd04ae10940fd8253041211641278c4f16ea31420e1cccf19aa070c0fa40c79972031c65d436d9dd20db477544f1969221545fa885689d72d4c57b83d289cb034c067819a89bf2d0c0bd821d0431135614c804d024113166be87d71afd116622c8c6284c30984676430d861a3ec2261c30d1f5d13061308cee83f707ec6474425884a327a25dc03b007e0d0a255c31b063e2a6453144a3968e029c14c826489432d14343849f968a20ac3fb448f9b9e20bc6e8448b9dd225c477540978682025c1a144898fba08ec0d08487800a067a242ce0d04aa382a241cddd1bbe373c6e88dc3175a36ea240c81d168d11fe440885288fb061c268446f859a0e9a233c45708ce11bc5a7847b94ee0fba23cc2e708ef103c1d74475968a2d4c56288030fed085e10b8b4288e7095443d8b430a7a014c1074471830a060c5a3887b168511965a78ad9059a124a1fec401177a0ff222eca990732298a16bc2d716a5116e5a782c909b6125a1d1cb4f059a165c249429f8b860992140c7950f360672137cb1f0c6909565a4829f110a2d0a105c7ab0f5a0672103c53d0745080e0d1862a83d32d3c26c830283cf2d143fd8bed0fed07565a28ad303931ce43f9418d968e1d74414881e823704945c3812a81ff0f3c1e58b5c8017075422d81c9031a07b469581e904de095400581e70406081c6858cf91a1a32e410580ff197633ec64686ce81ff324c653811b197233e407f8c9a823732d46518cb31992337408d8cf084ab09546618281038a3362137c281038a09bc66e8cf30016343222dc4431aa907566b38d6508b607546ab445b83da349c15182ab051b110c6a941ed851a116c1308cf303da09bc66f445b9a1209846768ce51a0e33ec5cc8cf884c307b466d8cd9041607d60e88cbe83db074412a8cc483a3098422d845d03da07d422c81d088bb07ec648445b884a328222ccc5f00aa3182227ce19000e386a226ce55000a395a225ce631cca0c7c5a644499e3e110478e44479f0214a47c1430d861a3eb41cf8faa861b2d3c18644459f9a06f47e742759faa00247eb426f84aa332413a84250406329212ac26f088a07ec12a4445884a328a221cd4916921ebc6a5443b9c920bbc723426584ca2d1a21cc7410fe510ae0be821d042d109e5a18221008e084a212cc9b0152327220fccf919f61c8c38e81a0883b3a4c7538ea91d323a6c7468bc31d0910660d081b3033d10365a98ad3158d0b0e000831905850fe647e88f7031218fc0d043e191fe0f82161c2c305710fbe5358bff14c90fb63fc8b4487c324140d043df923619fc33b43dd873223ca1ecc8e506450f5e1c4837f033d0f4e5a98abf18062b1a1dfc58916a50ee65a98af513922afa1d2c3bd01220f0a1d1c2ed09910e864e089c303390e7e5708b44873b1c340d040af8692086c5a7849b092602bc03b819e87332384471819c80ab192402a8b42872f136c26e819e872311cc238819a871f3d945178f66871b05ac181438b969e13740b5849686fb2d3c26e816b0931034605180d1024d0de617284db06ef134c5d084cc86eb2d1c0bf827b04cd0dc66e7827f1ba10dbe435885486db25d44b981a086d70c1c55f4369939a272c0ce43679b06365a19dc45306750d963af881c86c710d45a6430b95d20c2a1b0cb4304322e84109435d9f2a06e47cb435b9dd20f4c7754357853204aa1aacb8502490d4e1fe8b4c86a33aec76841b79e5206dc795433d9f6e0cf21a7c3fd16990d364128b46837706ec7e0433d83763efa19dc5970b150ce65a184b9096a)) (q (ReplayFast.packedGroup 6 0x1a241d646b795f217141e346b583d61a2418b46238d622f6c311455b8d32156a359ca991685188e5a288290c451ac65a288290e7e0fb2357c8cb144914962928b4e8c8f191c5a1818711f623f402a853f041d0b1616282e88c8f2a6432388f282bb13ec0ae854685d30ba415c4641968e2bdc32046ad8b721632355cf6d06291aa645685388d4f0e2419f46a59eb23da2351c17d09ba0bf2104cec91dba3bca0e8cb450a8a2fa42a341c583a2071410446a1810e180a34fce791d191a5e7b28a411ecd1a5604383d1062d1a4e6be82251afd0f8e77483e31dd51a460cf8603006e18d22e3c5c70b7213d2347c4cd176e1342346cf471eb10aae0538120851b0a34155468b8b8a16dc27a46859b4a36b22a0c54102b6120233dc2eb099119e629f8b4289b316c426c84cc8cef0c94190819a8ceb23dc5fc88f88ce735f43ec8d7e8ce3011c108465d89b21972337cdcf10763742334c8270cd119065a388290c8119b6156819c8cd70bac1bb415f82be0fb2334c82d16bd199e77b8f0880a338d41678e368067014401940bd817a2d72332cf4b1eba3db2331c8cb152223f21f4c3e9033d19867c5853f1f19197e22c84490376161c146833d0555197626b8b5c8cb720ac0d046598d02130232bc4d70a5e134232ac82b0d2e1502329c67d098119465a385c3030e128a0aac4fb02aa0fb2327c90b120e2d7a325c0c90196066a324ca8b14e229b2322c0c901960772193c241047e0c9a320c75d0a9118f654b80088c771e3c42e463583be2e6c0f2463385960f341d746318f421e740ce462d915e22ec29c462b8f2e1e4c0ce462988ae11540cd446d93b22d4c23646278306144a312c7a31532298a311c73f0a89188617286028c3f218c30ec79910b90d361a68bf10a8108ae1cf859709e9089e113822b05cd185e5158a2d034115b62b686168c3709542954619969e0b34249849b00ee11e230bc39f09e50a6e149829b16b918563038603010e0c5a309c2c1057100ce01980cb035600ba308c2eb05710cee19d8b528c1f05ac0f1406b80d601a42a6460d96a616ec2a6860b848208fc0cd4609858a0ae2303c21d04420b9a302c1810a25077623584690335076e0ed8ba503b9180e10e8221033d16861668523068111be1cf8ad3169e103c237439f873e16845a74601807608840f0447b8f3211ea2ffc6c509810c9e1938329033517f64e285fb918a14e22fccef706b517de5a4878f10c614022facf451ead0ac679c8f15056117ce7778f008be33b1476f45ef9d8a3b622c2ce9f1d65094e1298e88889f39d4744444b889e112a2c1cdd51bd116066ea8dee8887110c6df45799b5236fa242cda91b890a961528d96889b356c6ba443b9ab635ba157c291090a3a82148c253089a3a2a129c43b04a60a441578e3c887710ec73b42538af2094c2c28e008af315dc2c18dea8aef15cc2c08dd68ae7110c2bc8dc08887110c2bb8daa88870a942b98d98854b0a0c2218d8485070a0c1528d70846306941184283851e0a0c6ae44198712240c486837f083112263ec8233091117b63ce89bd03621d8439c8730866f247c33e81a50d360cda2f5c893109117a655187788bcf2c443a5459996422c32223cb210c9d111658f874686bb2c7c4c641d183a21662104c1d119d208242238d00851f0744147844519d50c361ae830c8b130d742c4445988b216222f1cf631ee5177e7b08f728bb73d8c7b845d99ec23dc22ebcf3f1ea1175679f8f4e8ba73c3415a45d19dce3bf22e7cee51df917367738efa8b973b9477d45c99d763b4a2e0ce951d5516f674b8eaa8b673a5c75645af85523a0211bcdf5046d16ae6fb82368b5337346f045a79b9637822d2cdcd1bc5168e6cf8db48b3b36846db400b801636422cdc00b1b1d1666674828e83a316640e88cc08b3332f466b42759f8a09d2155cfc304e90a8e7e28fc8851b3f0c7e440c7818e35e2127c0c71aed002e063800b1af507b61278d5e818f166414682ab0546031c0f68d288b33093c6b1458b849e358213acfc704e906ee7dc81ba861b3ea418645899f4e0c32261cfa50985161e7d184c286bb3dfc1ae44599efa0d72224cf7908b110967bb8424856b3c6c15a42b39e320aca0dbcf17036e112479141b7836e3cba242ce87089b10ec73942a99c8a0aa2153ce43054d0a8671f82a0889738ec148443b855e112c2268e390876392a226c44d1cb1112e2258e66846f382411b42859c0e0a1212bce0304ad113e6ff8252855f1614157844f1bfa1214707444f889e38722c2cde70b07374c2c0cdbd0af3369c2bbcd950ae73604221cd6d054b0a0c6ac428f99fe0822141c44708860a941478d2119fa0a0a221c4431a99111e6738445997a334a0fdcc5103f50ade62781fa84eb0adc13a84451fa509d613a8fda856f0adc22384451fa1111e13a8fd886bb0d747c984471f110d761ae8f9c88b311647c884471f0d11661ae8f9a884b10947c784471f0910961ae8f98856b0ad42248f26856b06dc79942b38566112479242b3836e3cc2158c2b108923c82158c1b71e590aa615482b10876394a158c44d1cc10aa62258e6e854f0a9c154843b1ca10aa62268e5e854f112c73642a185420a9c21d8e4e854f113472e42a1889639aa148c291054210ec72642a1889a396a148c44b1cd108de11b8291090a385a148c44f1c49) (q (ReplayFast.packedGroup 6 0x13ea3d7cb4515aa1a240b6886509f51e9e3d187708f4326fc5a74091811e02441d646c7816202ac1d642df85be0ae2118c5b905e9030606082308d8b1b14363819c8cff088c10f8b5c899b19fc260400f8026003c0ee85b9030a13323ceca6d17e6298a3cdcb4515aa07423cbc4350469081e103853d05da2f24265421b881e0b3410d4737968a2b5443787368f2b2d34218822c8f27355c2268d871b121a4c3c8cd69087508b65a6831304591e360ae81a08c3b21f435e861c8e2f082c43e86bd10b916a620a8b5c845b103c2024229845208b417345a58b5216946e78dd11b8e36ec5d68db88bab2d145698154856b071c28b42a9856a0aa2150c2b50ba9095e12b82a0849f093c6c545d7818e3632154c7170bad0a9e38b8f4c836f06dc7778f0680a30a9c02882a91d051e2e1538e7e8e330a9c73e41b7836e1c62159cf0b056519e655086788f132d14439477b820e1dea317c1050c5d1bd608489d507320b3c29c446f8d7a1bd2190cad508dd0b1619082c485172d24440828a8f0f2d3421883130a69188e3118b448bfb24742fe45ff8d0217fa23ec5b908f90bc608482f0826b11a409a45d392060f5c48685d28f0b115417582c2889b162c22644f795ea13da3c1cad509e91cde39b84fa8ccf199c7a5451d9e120aca179cb5313ae0bca26bcb4f0a3a135c24d46bb96a6245456a86ba8eff24543bf47818e720ab23bfc22f15aa1d9a22fc45f08c2066a203c437080d0bc608280fb05e10e1e0938b79025108f611e85d4870739c473c42a587060e1c5ae428385060a941b386931ad104ae0938b7b02551df638c8f05036d1b6e67d813d19f11b565a78f411e8e3d7c2f1845903761b5419e85870db61122333c7171dc2199c15943879d320e1c74d477b874222c429c43839d360e0c74c45f39d322f0c74d42b18be60ac23bccb4910ea218429547778f56273453142db91960b6a3b9c1e516ee078a3b8cb4904c22f9428046658d3a194a317c2bd0cb111ce056819e88572d1c6dc848f06e3370c6ec43119e12161c15984490e2e1992180c42b16850ba61b8830116b9024e264809309a1070e2388472826b0b0418882e8826704cc09a81c305a1120e6ef84831b72370a101c62f04051bee6e786fb1ba10d161a28bb10685030e05181a281830304061819a8977025c25d819e8edf3db47848f5d05661db638b8f4a8ed72ec41d5476983d61cca2b8c121171a048a27ccb4f0ae213e23b3caf915951d96177855482d3059c0b485368ebb0ebc5c083a88c5703f407c862b16911d6e05383c2809301241aa475990ca2d123abc8650d121b72369c6d30006067a315c8630c56145a3aacad515951cee39d8b428ea72bdc565475195aa13ea3a7c8c90a711d365698aca8e972d1c1368b8504d11d1e5a1821516f2085a3a2c86516891d0e39781548e830b3c45883a68e7b095443d873d168d035605a80d516b917de2fb8b488e7b029c132473b808e1cd614c820e8e4f26e439345f790f617da399cb4502d2059c27d8ad3169d1cc60b681e08e5f218c43481de8e5b029c091472b82d6137424e47298582066a184c12500b204820b6c16d0ae22d3a0bbc23b046a0e940cf4137826e05dc184472795ea0c1c56547259d0a3a94738844e8e432bdc281423b825e027409342339afa35fc119823b033d1c7e21e870b814e0ef21cec70b07391c6e56982e1059a2d3a359c133026a2d72330c0b1033d157e052855e8cbf3d542ec845903763d747b684490b0e0cf436a45d3836a0682145c6bd051507b63308d6b1686355c34981ed1ae6361a15bc2b70cbd08f611e85d285631acc11e82b0884b0adc21241b7847a06da2c5c6610b15112e028844a8543014415042a780a20a9a2d7c0510b5d093e330824e852319840f640c78cc2031a0fdc66100a207ec148425383f619840288252888719840fd84428ae719840fd8572855f07ec3308051055e3aca2bbc1fb0cc215dc6f442a58cc207ec15242838cc207ec141428f8cc207ec14741c58cc207ec0e245a38016168a2cec00b0b39116615b8458861b0adc1864589856e1622224c2b70891175e35985d68bab1acc2ea42b3847a0aca15ac23d1e1e0ad238cc6b31e751c5e3598f3c8e2b1afc360819c8e231afc360822e8e1f0614289470d83360bac1de46f590ca1bd2384c2cd081e0e9a23fc47f16911c065a7819f072e0b2424a46ff8906368c6d646fd94e229d45af46fb907e20ec0d046f9968a1bde41581e68deb22043d1885c8de7246448d819c8de3031409346ef85ce0c5a376ce9908323a6a374ca5f0a2d1b9e18c831d03351b8e5a98af90a0510065a6841308010ff61fe8b4c8dc333ec3898cf884133b041ad82088dbf2d1c2e1818704cd1b6e7b68f6f071e3d547ac4403969a104c20146ab856e3d7c35585e30b12112436cc1bb0b0e0cf436a46d78416298a1ffcb4d0636105c1ff459b90c62d12005c6610b36002c3498d688017093c00546b39e6a11b479b46619a3a198468e816d1a3d19865a785711a3d0ade7c686610d6507ee15b804103f51b567e5827486772d4c2db833a8da7290451f81a08a7f14fc2998a668c1f087430746cf8d2a18cc0cf46cd95ee272456546cb8a7e14cc53646c985ca0f342aa46c385da10c41e342f1833a0da43b182f08cab19545a346bb96a62be427a46b983d6) (ReplayFast.packedGroup 6 0x10640ae86889253373c6e8888d84f6223231bc1a90c6d206e21a881a924f07bc1324925853204823e5c0a7053215c2337cdbb1aae37643e5866f083e0a0a0acc15909f51fee21a87fa91d329ac47488ee9157087c4554923854e3d72490c1c7086a0ff2122c055048924464728910913b26dc472889c92230e6447748e58d7e1334400852a90271e2427d4673999e355c3398367000a204a422ce991d361f3442247259aae2d0c6b5869311c917ce44185f30e49243e74688ea84c3071c130490d886a237a485c0ff0aad063e07f83c68313063c0c449099dee08f428e876d0cbd241e6f882848f9f3d943e78f669203219429548fb854e1b52451c03d114523e621a8534807f155402e803f08e523c66c3887291df299c6048a6291db1b9c3084673999e355c1b382830ce6107a473c31f11cd23ae751888291d30c7c29488e791462d32472c43b06cd0c7e18f8b4c91bf028c1de48dd8302128a46dc43509ca0ff246cc4e50185235e1b38dae91ab180c10c48d3827e2d7244ec7ab113a082a468c3670af1233e43d87a30ee113ae2758b52851b0a3421288cd89860cf241ac8350b09232675188831d91230e43284f091832d243d3c87b0f4d22de3b68fa1116d22e676a8ecf117122fe6f68256917b0d9c6d78dc291770f1c02e866091733b842e885f9047a14742ec876d116f3d747b688b5889216220a3c14716b90d2605384d4868f0d245bb8346916714a453648af819e028c09043ff969a03141ff48ad9d963b741ad8ef291570a1c0ef47818ec61e0241cc09d070d18de11f8838888f111c31b46cd95aa1b32454c0a70ae1229e4318b448d371a6c2ff475593922bd43aa48a5889e1612451c417068122865a98ad509e510e65a28adf0871227e6e7883d1ba122761cc888491372d243cc851691333a643278e9a8d5322f435442af8936125c1cf82ae840b08140904897968a1a240ea48958d12072656f81c88f3f1e7c3af87d28bf70e642fd48938d3a13322fdc8b1138217ea448c8b10bf5223641e819e910b22c4463853883130624442488b92321b32444c2530b09221647c8bd711f9211648181a0904b20ac4148669120206822c3c5870679163e2c7859316b9036606c8b4c9027364c41242839b26204c14146d5908a1b5232fc8450cbd1aae42286aa856f211415b45859d5e16122e4ceaf0b910d46757835084a7204c6c982528887204c6c984428ae7204c6c985728aef204c6c98576838b204c0e243679b260d9a2d1cd930b45002e6c9800b1b3e36da0ddc84503750cf6422833c91073abc75b48779b263672439cd931b3521c67578eb890db2d342d48b5d08521012434c09b04cd219e1cc877a8db3079c36c45ad96a6163c2d6854a89c32d4c2a58bab09c1216e1918b930809216613b82668cb720a432d48578136048a3e2c1c70a551b662a38551073e1f12017c035005d0d3e24982af82da13ea06cc435069d02f624b80bd0926036424b41fb9b263abc40981fb0b0a211c1574589908a162436c44f982da14dc60484f890ab29dc3cc8a6490a7160412b44eb939213aa426cb5315a613ca018cbbb067d009e013803106c1212e032803908e505e60bc81630a252126291833e908f17cc74248459f6617147da459d9b2636742ce48419b92120a1a9c2550a5508a65a989c90a09089e113822901fd05be5a681c7086e0d4a0afc16f02bd20f6417827d168d20ee5a6831f038e10d418247a98f5206bc5a1415789f6055c2a3483982ce181237fcb471b76371c37f43bf96a616ec5a983bf0a9920de3b68f5c906b113c2c1c583089520ce5a782cd0b2e126a1e2c3c517160f1a418c2cd0921209640982330db60a0a411cdcf04f63742410cb4d0a6a2f04296481f82d6078240ecb4d086e206e062853490330e6433a48158b76128a147c28f102732e40e38cba901f36bc6e187ca90131c6474843119dee0c42403cb4d08261fee062852c8dc3066c05283bc877f2f2c1df428f851e07143708ce48ff31eac15645a9881616a23fbcb4f033e0b2c17c470b8b861c2a3fac3d1013a155a3f9cb4910ca13c23f8ce9907ae3a6a3f7c0a707791076753841d1d323a6c3e68e7912061bec3f5c2571bb237b23f4ce990ba63a6a03cc079033d1f9e0b386e687472d3c22983a28fcb0b9c36483c3013a067a1afc05506be23ca3c6cb4f02d61374248449f893e1e322ebc167092501861d38061075d095e2eb82568897175c22542858bae0a122d5c5d70b5508de2eb823683f7175c0fd42538bae094a157c5d7055d1f8e21a80a70aae08d417347e1969e165c229849a8fbf067c17382c707590dfe1bf88f68fbb2d3c0cd81670fb72d3c314839706051f664e48a9114d91cde5a286890e6d00be069804d005d1a861d783ab058e1a8212fc5910b2a19fa12dc25f04b6083a02ec3c700ba0ef23ebc5b70b8a14123eac6bd10ca21723e9c9c30f011a166ee8483091e1a123e8c9c308f51f3e27684ef033d1f3674c890d1d351f2e6ed8da30af11b4e27786d28f9312a47aa47c582da124a3e1cb450d0213ea369c4ed0da501de03b849a8f831e2427d412b813604aa3dfc523169d1ef63b182ac89fb19e427e8a6a8f770e7c2cb85048f6f029c21a83bc8baf37ec3c48df8818f175c06387b31ae5031e0638d8a8f6735f46bf8d6b175235a23d8cb4515a6)))) (q (q (ReplayFast.packedGroup 6 0x2d245a2805d169e253403580f1169201745a7852300d600f45a6841711460cfc5a287a9007a2d3c291894d071616dc3448865055e129421a890d007e035437340f1968a03c45a3816883332194280419396a62d1445089bf08da2d3c291838b15aa13d44e489d50d160bcc34488650e221ebc36c84fb02ba116c12381930e921664134885d08ea066458442698f461ea41058b430c0219640cf80a9101620f430d86de84af095428040f1969e148c4518417007a0cfc1c585b7018a095c4258269168603c40ff81fd023509a6432887b0a01095e43e87d481e300f45a78523018a10d407881ef03c2059c373890d01460b9407740f1886a03145a7852302ee08ec05186e702ce18044a040ef85a20e1a06ac16703c101ae02e8b4f168a2d244a68b4d02d203547388d570522031c2ce88771b4636c42d28ccf051e1e4c4398dad108216ac2d78b4516922194344805d169e148c4a68b4d0f0a16dc5a38db90856123c6f982af0db20a143e484a5105620a438c80ef16861c9429e85791d0a16044228e9104ae17047538e7910e23a342e48ea3110603c403542618d7a11fa0b4cb4510ca1a245a785230b6e0abc25287b681e306ac0d4890d033503be43d877081ab2d2402e8b4f0a462d342db80d516921e8c5a1853d1d0a333c14787250f5239c46ab8291018e167443b8da31b6216943c988731b5a21042d585af168a2194344805d169e148c4a6838b169a16dc7ba8b471b7210ac24785791be60abc36c8581050a1f24252882b1052095c38c88451cf23a442e08ea71d1a21c475185c911063bfc49b8fa10f5e180421a88ba81ab2d144328689169e253415784a50f6d01ae5a78b430a460e2c2db8f7500d5032e3f3860080d73bfc49b8fa10f5e180421a88ba80bb2d342db8b450cf212f420b803d0616128413084a106162d145a48b4d097a00f4358841715be16dc33c87a30f521eb45a1852f174214ec45c88e5019609a418e805d088210a41fa806b06320c745d08b4515be16dc33c81a50dce077411f86050c1a05b44df88b30f8501ae10583a111621dec53682ef0a520cfc43280f10dce077411f860502f205a4035816d0832057c2ea83f880bb0c6418e87a316861eb43d4803d082e16dc1fe85dd050e27043bd888514da0bbc29483c700ba1b84007833f015a03bc30180b501aa077a143c7a3168622e43d585b704161b140d285ff0dce02a411f82650c362192134cb49169a12f418584a111ca032c20b84350a69098647788e9063e238c23683a10c22098421a853484c3071c130864b0cb209540c2876481e3029412083c1057e09a40f780f103be0a2414d40d5850e2d72065c7a316862e8445c853b0a5e1eb43d48b45007a2b7c2db86790c8a032c06480d506321b9c1fd823f0c0a1834356816d137e29b429487c304161dec17783f7078e0e6a06ac0c91172105c5a28adf11460d1c294852714da0e8434085ff015203523e1cb450bfe1f0c05489270e5d23965a6830b097a2d243d18b4309422d1401e8ba1117214ec29787ab0f52105c56f831f11ce0e641a38527034a1a042ff80a901aa10d429a42938c36079c133827f04ee2d7206ac5b70c8a032c308819b047e1814132826902da0a4c2a2827f01a91d96054823f04c912865a684bd082e19e44728b49169a12f418584170b6e1e8c3b28b430a5e2e8429d80a7018a10d43fd87b705320e1c1d2817709aa1774252823b0d66180c13c850f04e2058c120870c86172d3425e84170cf223947388da31b722d145a3867916922d3425e86b11d0a3bfc20b85b70f4607b44398dad08561d9467280c5086a071429a831f168a123c56f8da30d12219431184fb03ce128441388450615239647780c5063e10d429a46b1882e03143c344bd968a2b7c5a685b7169219e434488650d6212f45a28b4910ca1af428b8b49169a1ac42db87650f461ea45a18ba1014e10d440a823f04821c34373802e897b1edc17784bd10ce22e45a187a311de23843f984fb0e721c5245cc5b70f6e0bac21a80a7102a08fc12084e509aa1c32433cb4510ca1a2456f84fb03ce1ce448888e50f5a219c105489d93f2279c53640d596ba035421485568ecb254c5a246b19dfe368c667828f0f2621cc6d68b4510ca1a2456f85b71ce219e45a38db90856123c35886f909f6079c39c88270eca14f43d38b428ecb3a1442288e507322444185c8e51aae0a44063859d10ee36c42d2879310e636b442085ab0b5e17046f982850e323a4475388710b923dd43d187ad0e4a15e42c082571cf23a347518883113a082c1d08f5511621dec53686490eca29d44fc89ed1e823d9c45c8fa115960c2c4c189791285254e43e86bd1201254643d8770929f2d4c11788a09277197449d494d88da114c450494b8c060d822c7cb4f08a6163c17c490f9cf2243a495c92b1bb125265a18d6b0d2607ea4a3cb4d128b103c29a484b909624fc168494188b6067a49fc2e50aa924262e58ee1121124f605186e6851b06ec146493b8b1e21e249cccfb028633e2261c30d084a06ec26182a3067a09d249bcb4f1e860c5445c493588522d7243cc879169d204e0ef8731102521e624d8b9b0929106e43c852a837b14842c9841b051206f21a5c03d0a46105c373834a925b219438a8516828f04c41108070828b33e40a281469257123c6dd4419968a) (ReplayFast.packedGroup 6 0x1d9e4df876690d3218c43342879b4636b41438b4482ef031414c80a7086a05da433c51717ce14022fac5f516891f4e6ec82848f872b7c39c87c30fa5216e0d3819e90af15e4147872483c714a429181e314d9214e476819a90970714672805c8e7f1e8c2534447888e09122c7c10d0e7e163a0a1c143033d20f635e8636869b0d345a3482592362464105882483df07bc092482996a62bdc1144825957a298a40ac01b00320074348480f9d4e1722405c583091e2d123fdcb450886123c2c147c18c6a1cc43e047e791fe20923e6c41709f91f2638a86368f7f105c3c345698ad23bda3c0cdad08551d96457819a84eb10d40628820837706ec13a475b813a04a2253c4a71691196632c8b44828b051467d474b85de232c3db462f886a18ba336c78b1d2101f6120807c8cb31a24432815c8723030c1c8463d8c6219b2203c4e5080d18be2dd875a8bf72d1c2dd823f11b917d6344886509f50a1e24282868b3322c43a7458f8cb61ff22c2c73109f515a623f8ee08a9f10ac45f4507968a219444a44f5938218ba253c1c519ca0a2e432828a8907071421d447f9d4e1bd2212c40f09f9107605081a287e716dc2a643f191d601ac3e6844f0df6160a012c50700490e2e7a48f591ede112418681bb04ea23342128f691ed60c547a085f48703113c3be858511590c2e49d8b4e85a73b8c77b42c3808e0e5a15cc435014e0e1a13bc7110fe5074e5a3802f0336034e12082d2819b20f44348b4680d32bfc31e404391de23a447183a0804b2d2401f80f70086071c5a28b4d0bba0fec1f9834700d21e8c5a18ba101a62d1c2dc81d30af615a402b823f004a21943d18b43168e186c5d080cd0d12000416f82b90416129432c88790152079c13b826704f60e0413e4025833611fc01280b30585074e0218b49007e2d140348b4d0f462d0c5d080d3168e16e43d483fb07e60d1c06685dd01ee0a64132811101360d843018221043e0dec13b878103a6163a161c7bf068109f613e819e81a71ea43c9820b016600045a780cf01a6066c229852302c2059c2b4849280d321940e3851680872d2401f8b4d00d22d1c5a288650d12010c3d487a316862e8418584c305862d3c2ea82d30dcd0c2e5a684f48587130c18e8adf0166069437381dd0b3213ea13bc68910ca2d1c05986bf0cb202a414940b38f5617ec105404396922d340348b450d1221945a3867905862d3c1f8867916922d345a28069058621945a380430956130c1c58b4f08a62d1c2dc854f0b2d010e5a28b4d04c219e45a4806905862d3c291868910ca02cc1858b4f08a61a244328b470b72177407b88e10ee224b415786d904aa06c425284a70cba0ae413b874b04ce15a4120809b0336010c1cb430b8c4a0c2c1c58b4f08a601a45a385b90a9e165a1f8cb43174217541f884c305a61b9a1f8cb4f08a6148c20e80b307e2035418542d3968e0a64169441d8ad6102e3d7849287e32d3c229876487171c44278430b969e114c5a385b90bba03dc2b48241047e1dc415786d904aa1294253865d04ee0ae4133819b01360be4021c0af027e010c1f8835485871a2443288ef11c207260e4892c8167102c29a80b3068d01a65a68de51ce22d2401f848b0cf23dd46ab8291018e002c3c98b4510ca1a2402e848f19ca071422687a716861c9429e8693005e3a144788db31b5e3bfc2d28dc909060a8c48387191d2216cc6d18485083a37642e488bf1cf23a34034868910ca1e4c43381c9118a1f9a034cb4f1e86114c2918315055e1b641c584a50f9220a437682c311d61d242e6823d0bb20c2c3d6877f1f421d9422c85690376124c13a80690b0e066c22482411eda36e47ae85790eda160c28e844f1dee16143fd430b891e21946f2848b0ee2145c40286c11b721dfc2bc8fa10b06116422781bb0b0a0c2a3fdcecb1dc51f9e105892c8f871ffc3fe47938d7e224a3c0cb4f0a462124066858e8ecb2d3c3b2477b9eca1b4c7b347658b6e0cb2350c2a70daa3d7418a8f6d0bc622d230ec4210d4103060098015018116ae435861c80a316ac0284237846e01422d7c5ab0b5d0a8e11b85ae837706ec15145c990e217223a4c8711d9d1bd64388ecc849f093c43b40c7818e21da142cdf305091b866c488728d8b236c5a646b191722d1a356c8f9169909861308b488d4f1fec5a6464592022d2231bc901169118be48988908c2303f43bd460d81f218ba2ffc1070de915b6236856c80bb01745a445d588c218da0dec5dd037916764de87808ab719f42ad44fd90b62d3227cc4f9169d0d4e0e3835288ab14a427e42c588aa0b12123c16d048d16660b6870e8b031acc378457790f614aa024c1310091156605081eb034500be18e802e840b2d1c21a80a7040a135430544f5886a251a0e4c1c91689081621a8204898708fc12086e6897b1a7432c4205968e0a6405382051029128601d86a688ff0694017819a88eb223c2ac444b835610660d4819a87f315dc225402f835600ba1fbc13d10ad0e6e6f288be867b21ec42e426d84ca016c13643118ff62d32185c2751d960cf47718310857f3764429429b928a2d32143c92b101d09a61b3848483db1db47a38f5d1eb23db47b484490985078e4db8b4e8327078c5b881e082d307b443940f18f2621ca06ac50117ce145a035cea51105017635e887d120100fe5a48193169a)) (q (ReplayFast.packedGroup 6 0x19c1e144b1896212dc10744b98fd223aa0bac17504310e7625a84b88227044408983bc80830014011801d081e0b1c3ef8479168a07ac1cf886502ba13ec1ce816d0082076a4e3c16d03b523f61608852806300f4294803090ef00ec11081de84cb2d1c0c3887704ca1714281414d829a23f24e2c8650df126f65a180531686060c29e820e806300c44dd454d96a616e42a649bb8a5200f41a049b594c61a8433c820e8b3b1eac2ce43e387c62d4a41fc39913291bee0b584908c1f148c30746b39046121c37d43a985ce0ea2350c7a31526298a307c60f0c0e0b9c01d863485b3165c16c44e9873e165c279407b884200f42d0407380f601cc4ce404b9686088402544e38a3a1df415486a0826704cc27184e90d6512266bf8d7d1b9e374444f883f091126ce43e8b4886df2d243cc836e87a3021c1e845998b322d1a29bc2cf059a2d3c30b89b90a6d26c674683f191d60fc474d44859b462d146e184851b7626be4258724934f227c4d349ad9eba176c46e43c985ce0f2216cc5b705b126ae5a488650a2d0bd654c8b4305d60bd24d4c18305f9269e24786fb168e000c411819e933b2d0c10b8b7d0431229e5a488a710cd016602c806304cd1e065a28da30f01125e5a7816708ae125a1f1c9bf13390db61b6800307c526965a68435128d225644a8b4881eb2d1456a86890a8d03b604280ed01ea2d7203cc07902fa067a4d1cb4f0596136c15749a18b6e1b224cfc0a30f2d267656984f28fdb0e341f446b7808e046a115c22b05ca1ada3b1c1eb03cd1be65a286830df115265a387630f7a1fb42a4499b873e15ac282497796a6165c22982fa92a325dc37642b79d923b8c2e8823d0bb2254415b499593922a4453140f981fa03e436bc9c915221b5a25cc4b9041d0fc647583f112063a624c8c77d131f0d6c779440d96a626fc20644f591c213d24c6cb4f08a60fa65a7819f072e0fa2240c18b030e12024c5c8650c35262618d821a930f19f40ce4821838e10d4410404180821b924c0c43512b925fe0b5821d032525f65a986f3114125ee5a983070771245e27885170a562d0c12a8053035e083a149c293168d093e1278d7d018e0a446ab8ba71afd1c4e5a6840f1315090e02082428c7b03ec31e41438e26050a467c8cf169118c63188b48919b23345a448a391462d223e4c7c916911a3e3478b528b1f045c2c742dd820e0b7246dc8db1699207640e8b4c916b2bd445a475b8eb62d0a434c86916910a2e1458b4883c7146c0f144bd922e12f21f9c3f316a524d62128b4c84ef09dc5a447d590fa1f523d3c7a716911d5648a87548e0711ac11f870e89e72d4c2828c0509e502fe04380be864b09543814033864a00ca433c86716911e4e48b87928d37245c34d43e387c63ba20c7c935031d13de27b8b5292f32d342f2831b08490dae07e810916a62bd41b54233803a006411949778046007c1194975969221944334831873e11945e4883081630b9426580b107911326045808d09910bd633c8a910b860bd24b9c29912d925c62e1837892df0b9c1e2496d814e1e5a269c9bf109901e610b802900f1133e2698ba3099d25ae20884090cfd0fa6165887887c73bac1f183e892d32b4c282496785820e9a3ffcb4515a6188a2b7cb4515a615bc39c87ff07d925961cf83ec8097012c109483d8826020c1d347f78a0a10341cf87f6827320f45a44007852e04e40034963969221944334893969a10dc4494029842e00a41074211974a08424aec1c70a690f461e883aa903b104c40e4957810601f24aac42516990d365a386690699254e77185d1047a176422c81bb0b0e11244a8cf6d1eba1db428e894386b63bda292ca7b0a49250612a877092770a7407f49378c02067a1e0c2ef11960f02459c5e516990b7e459819e85770aec16f42c9969e067c16482f88b3707ac2cd84fa82570a6409547518ea22d12495cb43035a14cc3648427124f2d0c301819f02fa1d1a492c187053209c2488c603042d240602a88f28eb708740bd82168baf175c5a7412f825e1d6a037c06f04d5238e10e82210c060b9447148ff81460302057c061015d1dae5a3887d090118f63b0863c82ab05540af81a085f70bec5a9406580ca01641e143a98ed60ea2442c58b168635ac6b9888491f336b437f8dc90d0923b600f8019013a0b9c1e140bf87a2027409780be860b071c18248e9859a0ec245dc5c307911e8645d83970f421f5a472c09d0aae019409148e391760dda385c2eb0e1518c6318895091bb3db42c4c4490b112336105851691732d0c10b80930c0520e6097883887f336ec1fc41f1814224920f7c1f103dd1c0e05487030241128e5a3817b09451c863908b52916b2bdc2e28b47014e0e92191c3231699207e1e1844111e519761738607103d04fe465899911e504961cb865d008e0a5c09f81248d433d5435042fb8b720bea459c39705c6134a14fcb47030e0a7a03bc077092522c605182648b33029443b43238c960c8a21cc9bb0b310fde344843882870fdc0a148a390d6225638a85169127139429a47838f062d4a12bc25702411a967aa83150d492246039807b0e8d223e5a3829910ed221634988f0910721d42804877968e16e4439c18704c921c66d68371117d1a3e2dd82fa85bb0b743a7412b825e04aa2fcc17d09ba1a3a0f6ced5115a17e43be82b303d9) (q (ReplayFast.packedGroup 6 0x82c3b84159968a25d4344886502b10fe65a28b491232246c105896282c3060c0b04395968a1a243a842dd8ae60b721c9ce851d1a14221c8c8631135081621b820486af12b4304433591c21d3a194c87b0ee10a6e5a6831305350b7640583f8840b014c0f842018f7e2d320fac29d0b6a17840fa418b969a1774208852c82a72d3418989a482a3059c0c9410792fe0b42033c3291392071c1a487d90a522654427806706ae2d3421a83fd0afa05440e38b4d086a0ff42b585750afa15fc19483490fb214a44e48a9106ae0c6420789950f521a845a1884f00ce081408388c70d7a054c463840f086a0d244ca89c915221e743d486a116861f6429480f9059e0cd416385ff05ba209455a84cf0c06161439881e10a2a07ac29b80c300061b9c0b187de82a7054c01d818b0ad615f454888250815062e1d7806108f218641e68607074e07ac5a287b103ce05b44f6882f144a062c1c8892682a727243ce86a1168600bc2078435067e08040cd80a301860e1c5a281eb0072054c41286cc82a7103c1d786190c0e2b4c2c241518dae06940a881530dce1d4c5a2873308c90e46254850e8403175c5a2820115a60ebc1d3860703d616121c2c38504d50d5e0e389a486930c7c4d2432991660362193cb4d086a1002135c297053a1d7206cc9211699019e03388b3038e2d3418d80d880df011c1ab406780ce2d0c5488b47038e2d3421a86510afe20ec3bb86bd0e2a0d24000860a80cf2a444e48b47014e16ec10281c70f461a84535831f11c22d3406c84350e9615fc2be856b0d7a1afc5f287710e2a01bc12a873d0c7a1d84135879702da289426388bb00ce27b4380420595ee2d1c57a86bd169a18bc5f286bf181a17140e385b3064e2a440378a630dae1a840008b430c0e1ea40bd82050e8d0c9e5a681c71166208406c839507260ca419383910b1901be5a380a7107623842bf820b094614045a1825500de1cf22d9caf50d7a2bdc5a38b4d0c5e30340e3892111662d344d282e7063e25cc2d9440b8dae1f6430885ff0a52102a2d9c6a11685129e5a487ad12e908465a1853d030e129c14c80530421163e5a182990ce10b76084830705b915ee76085f1131d14565a287310e8505360a688f28a1317cc47544cf813a01941c344c5968a2d4c39b897c889f23ac0358847089d129e5a180530a7a0c8a244c3e707ca19fa243c31b0bca1452009c0150026236221dc1ad0046007c00d8533124d10ae67d8cf90db61c743f44127886a049a1e3c75f05ed0d9e173819f05ca0f1a174c6790a6623ba0adc15b0a1102be5a78523059a103c05742e396a624543c142d7805e066a107c211041d0b563b689ac85873d7446e428b8b8a2be44584287937e0fba12ccb431ad213144ef424991f2241a11dc299085508c626d84dd05a210d408d823b0585027e30582d680b72d1c04f805b04d50806568888a83e70b8c26d84ce81e316cc2de88471d2103562db87e48133368c47c400d968a035404c8b471bca22fc5a48b45001a1e9425380f1050e1e446e788230912227c124836703e62d1414541f3968a2d243d284a71aae10ec6b48b471b462d145a487a5094e03c46d68ce5040236ec6e1825903e6333c2bd857081ab05a41438725038a339406a41f39aae0a0c3378939090d047e147843a81332d1404c81c519ca26cc09c409981e20a1c3928099169103565a4800d0f52219406a400d968a08c4006828f03e62d1c5a48865038a339435e8ccf169a031420b82d50bba178429584f10a6a09545a18169085a047c3c8836104460ba216acb4d018a0b52118c1f3168e130c5a641f3801a071467281f316921af44e641f390ca2d22099c8650d122b7c2c7400d81e22d2414387251aae00346b4843b06ce2d1424480990f2103a61cf849e81cb03a408d409990ca21ec3d18500811717742f08b5c801b03c40068de50f0222fa006c0f1050e1c945a48d57168a1e8c432828b19ca19cc0788b49050e1c945a68de5117e368c6d6825905321a4c1b3800d018a15ec5a287a30516355c093809901d2182c072808b0a6903963d18b450516355c0908127013208340f980e701ca182c1188635000204cc5a74673999e0a0c67d8cf90db624e439186b30f2221ec280457b886a2d32099c5ed1259023602984370ae101b6168813305ca0dda006c06d0af602343398169050e1c94147800d199d0c8e5a181870e690036008800d064519ce5a4808d0af601b433980f1051e333c008800d064519ce1438b4d0f460234008800d0af601b41918ccf051e19cc5a247919b76368c6f288708e7f01841d3860301d6077a046c7cd0af61cfc04687908f9b03c41cd84688f230a3c66787cd16991cfe1cd8b45169203c439f816889ab1fcc5a2439b93c20e6a04ccce509aa07143c8408f811e02641e349e18c161e024efcd7311e119ce3928d57005e35a421d867305163392191cb4d0dce105c19143719bca241a12cc259049a36ec6e78370885710ac1cd4287850e379445f475d81fe1d7231dc87b0c75277643f866893b719dc40e40ab833e0b9c17283af01560dda4ecc731168a2b7c2fa49d38042008c00e8b4f0b2e26321acc35906852746099838683db3b547608ec91dc6250c150820905661db42ed81ec84eb09d45a649cf8b2e2d4c4e484e8939b2d2443e852a896f371c6ee405b80b6) (ReplayFast.packedGroup 6 0x90c31c85e7072a19640ac8246877f2d4c1df84530482130c2d684e10896164c1b0821f10d9208e1b28b4c90172d1c2e181870f0a10d401788af07b6066c314844b00b2009c0ba8971033d1fbe0e385648fcf01545a687d90f3225d23eccb47086a0aac0e383908e5f18d439740dd81ba0c420bac21d02e910962128b4c8f9b368c46842b79d820ada3e5c8651b461be46d688450a9e243a3e0c5b71255111e548877681cb052422340dd81ba0392230c4610bad1efe5a989b90b690c5e0758289062d1ece3988542851322ac14480fe885f027409d842f02451e961668597075d111e22382428f23137c173478f8296055a3c5c67d03cd1c761668597074d1c6e2a183ed03d61c6a263c4bf098e083a192c3250c6d0d8e0e3836304ad15464cb89930699151618f8a9114c51336266820a89ff2d14417855085a32d1456f81e703a21c742a2406f803a006c16880c500dd0a0e23684ff0a520fba0fdc2830b0639c4452895103f51e265a3829910e50f4e1e9805b15951e0e4d388348f03370c30442d59eaa094c770835b0b9a3bdc11e851d05a91d9621a88a88ec337945a1869302d2235c24286088ebf14644bf475d83360774289853183fe0bf2208c45306f11026486802f03b9084e204841112d62d7429882128c5711946d288f884c739e4315425d84ba098c0904759938a2d123a9c19d04161ef2004ca8f15f60022077c43501dd1d4608f88d10b063a14452842b03f5146e35c84fa890f146c2434749863601ea371cb53123a1b8a3a2c80f0e5a172220dc6bd10c2106a12cc28f04b2355a37fc6ff16991d0e17685c3087a1fba39bcec90e6b3d544a9472f88fe18f4396c8471d19012621b80488d6f19e454c8b430532061c023820e826304c435b46e187321e72147c28f11e21b843d9811e86fb0fec04f42c986fa0b22107c20f168518266d18b450fd618242478dbb11a1161639785848e4b148c3e047238912180a38ec789138d157e37384c30632192c2af4719859a165c41e44f7860e13da380c69311e11bfe2188313128d0f6e14c872c87ab180c49f860307aa0f6c33f46f5968e182c44742279686089c3a346ef9e823b0423f88a50b9a15ec11e8ee312861df428e88fa893314742bd84988d67047c46846858fce196a339c51d093119865a18217042605f402382e689331db43be86d4852b2d1c14a885880bf1bbc319805f033d125624c8bb3092901de41980770cc119c622982f88cdf2d0c5a3891b09a619bc11f86508cdf2d0c48d84d3034a1b9c35f83df0152223c2bf8934838b071447886e10f66120a332c5370b4733940fc42498b4609222c6c44d0af21694232858c80830084020415982b22d2231ecea90de918ee75487488b933aa42e442539d4e1d22035c25300d503c63c580f08c6b1e2c74946318e3203c2315c7191d250a166ed82848c13376c45f424f849e36ca005c24f0015031e0638db08af3031c6d9444d818e002a141c2830af10a3e147844c8b170a3c2c541c5838a1132205c40b168517fe00a88fc80f301e45a1409f813e2d4a2f9c9db169916f64188b4e887f042431e4237846e2d221fbc3f716890cd64e5833486531e8c19441f5887e07d22dac96916a5134e2698b5282c306a40b0439187222d2221dc43b168510e64898438896f21044834365882e1a9a0d9ce71036509863d18260846f1b04315417f9bca35ac1278b471b7205fc4258237110a0d9220cc6e7134910066b5824f02d210046f28237120e10644d784b68b6710d43e54599923e1992124c5a50491163648382368493092411b436586ca241a234c46d137e116a20ccdb30dfd06ce0d98d570522031c20c8de5054506ce23480c7049e162c6b581c519ca2d243c786bd110221ac0d94537838a162a25bcdb31b5e2102256c9bf08f50f1e431863b0f321c4435f83c708b911a66f284190545081e0c3820688cb2d1c6dc848f096d106600585a51b4636c2200c00b1b6616921fcc3070dc50d966d98dc70d090c165a481f990fa04e20bfcdb9168e002c2d385a5091e36946d8408f9e8227e47a1405b80b62d2448d891911662d3421a831b060a1d64466405b9692100448a8b4d07f210d455d8abd1806246c48c820b0fae016c48c891b1806245455e87d7041610045a68abb011e11740d8802f06ca0bac46d819b0afe1664318408f9232246c105808f00ce145c4328b44811f246448d820b122a2d341fc8435011e1194267408f9232246c10584190802128c047857d08d21b12047c91b08022464105841909460fe448a8b4d005e10d40bf808f03fe22bc429819b0581023e5a68435005e023c023840b115e23f2047cb4d005e10d4256817d03f2067c457808f10a512b65a6802f0cf61ac423288db033615fc06181eb0ee22d1449688650f8505fe48a8b4d086a238c200841918060d84023817f1232246c10582e90732141a0bfc301124e0b943d0837680b72d0c22e81b106ca0bac17288db09ca15fc3b886310e7a2d1c02d817f12da067a1b2c4350f6e0ef45a380a910f60d92251c1b1030606a4235839905d222e220ccabd1232246c10583ef0a52100448a8b4d07f210d45a78453005e1e1423283fd099e15ac471837d0592011c4cf841906c111960e385170e89102e21a8427008e06a40d5876480cb0274032812288032d2412a89191236))))) (q (q (q (ReplayFast.packedGroup 6 0x25240358ecb0bde15ec0db82b1071504b6299846307910476096811d10b90f260d6848682df0c4c0b743bf81b20014432852a875310d4155c299055501966dd80648013265c00443a19b4636b2091c123091e1f4a161c76d0bb23e84161412391ae048a1bac51714ca0d8e36086bf074101b6207806c86bb1eac4bd4347968e05c44468842802b005c00a86e712a90b7e0e38516857f01843f642b78396212214dc9890a8a086a14acb53077227241b5891f041613f4149c31b0a890a1611783f884ff17e416f426f82da25920e0c1cd03820d82127c4370535091618c8612848723bc470892c845305b41d14223895e1f820dcc5071259065e23d87d106de270438a4191881e0b3407487a502eb086c23983468297368c6d6414388860afa048c6ed0f05003e0f586c70122003a091cdbb1b861f3414240f9999e1fea074c2cd0b2e0182072c1d303d6259a071c42101061c7205bc7990a2e228c35f89cb016d02f673c872e816f2a44370409f87c2198a04ec913066901b616685970f4a0184391406591ae1e0202cc1af10cd0016382800480732b4c393400580aa02f400283e316a626fc56985050f8e2d3421a82550b8a019445788650d92180c1b081af03520ad420c400580b202dc5a687c7037206bc02a8255086a22bc017840f000a07ac33e820b0002066c0ba84c70b6e0d8411083c9013a1f7a002c05504aa1f1c5a681b90f3206bc05b806d007203940968851086a219437286dd0296048c0c882450c9a0d743898197000a180c1b04005800a127a036cb4d081e10d445780c50262100c08d83090dce038c0ba87de80732d3405b840f03721e640d78851086a1f1c12a886500aa2d1c07c83db09be000418c82c104160d1c33e803902860e7c23c4059816e06e43cc81af10a2027c5a685e10bba015412a87c710ca0d8410e82210b6e015412a8435115e1f1c072802f081e0774036805903d61f7c1d4842f04bd016602a860700b2087411086e50296048c30180ab000a03a2036c0c500da046a05bc0bd10ca2d3404f81b910a21a2402a82550f8e17742f0812d016d050e21a87c704aa01545a3876507b6137c07286e5028600143c740b7835e10d42db8361016e081c47283d4816f088c5a38059014e0f6c0c380b70525081e3d58793057a02ca0dcc09f169a179405e87c704aa219402a82b50a2e1b0435f83a103022d3421a8309115e16dc2518418830315144d241498b86081a05ec705017905061cb81410249046608c84ea817b2d3402a8255086a22bc5a787c70f0a0b34291802f089618a40cd836108e2059c2eb8497043e0884107859f072e14ec21780bc828b029c1b1851680b32d1c05383db030e170c45d80590c4103e621a8b470bf6139415540dd835e06b44ca409f8e0a03743ca8e85169a103c4908e7106b63b0477f87c71ad6002c12a805519ca10d435384250a6e22bc1fe8ccf063e0c6c18c831d1bca35cc3738f750e02093c2d282a3013e2a440a289b714da14a453b8d570d26112c0ba848311ae2104483863106a205244db81b1086a095456980f9030209540ba84350bf606e41124181845213dc41485c5116a2d1c032818111a905265a98fa10bf607a4247814904aa0e741be41499b72090a0a2c0dd0f2a01543e38b4d1dfe39c4742840f0d4e333c2128319063a095421a88af0dce0c6c7ba809f15220c7c4908865169e0b340a280e5089605d40f181670c020b9c23c87a50d6a0e7c5a982290dca22d40a442439e82120c7428ec11b4609a43048e790e5e173411e875111a226c47648ee312861262112c361044203520f4c1670f4a180417341498246067a0a2c92106dd027e12a8f5508e221944908435115e05246f28d6b0016339429b8d730e02093c2d282a3081e3b046d18dad11f2241c31883510722355c349844b041e05d4241826906c214ec2978609044239e43978e8d03d2181c11086931b46379467288650f4a17ec2db81dd01aa3d0424786f903723e842a5809f0b2a164412f8db9028a10bc035877b056d07a65a98ad3137e0f8c3eb87e48373219456985990ece24744664149969e0b34314889b0a2e06bc291820f02ce175c300836103d214ec2cf87db085e19fa06ec70501b904f612182470bce18e208cc05b0d9903763f78b4d00aa095421a88af0d121f1c432811915be03741fb80e50eae154c21181230f1e13f40028319029104663f78119169e0cec5a684350f8e0954432805515aa27243eb83d315ee2d1c3ec8765014e0f6c07a80e506ea154c45a81428247027409e81228293112c4a541198d122d343e3825510ca01540a48adf044a21f443a887f124210d445783fd018a0fdc0f3882d01ca154c3ab814b0f1e108c4c1898509fa277437e868506322a2c51e844b023206e2112c705168e170c0c381490d122d343e3825510ca015432887ef014e141c0f386df052a09fc107853b0a5e16a41128b47030e26fc28b812d0cde1bcc4be80b30d6108965a984c309f90466112836081cb046407241598a0e13ec1cc889c82932d343e3825510ca01545a787850a46056443e84350fde00bc45786290d8a112c0b3836108b6180c04e8571024604f42a9811902920914326826f06de090a0acc0550f8e2d3c5a6878504aa2d1c0c3820f0a7614bc4058be70dd618fc32187e7077e219456a88230aa6) (ReplayFast.packedGroup 6 0x180c39583cb079e11e40f4803b008e02e43928361009e2b4c14b82d909ae022a0a3c583023904be56a83d310ca2d1c0978ad507a621940a385230f5e2d3456a87d707a61a2443281650f561eb40d7897d030210d43fa41818c0210440cf81a7105e03d20b2c501050e200c4fc87fc828f03d440187710a461ebc3d587ad12fa0e8a097cb4f028e2d34017843515aa0f4c43287ab0f5a06bc4be86f3025e219440180f4825f1f143e483fd11c215f42bf812e828f140440180f48237031421a883915aa1a2c4a681f706f2011c08d4137969e0b343c284170d9e20f4314819b02ca125208ece7b1d1a142208dc1ff0d46067a086c85f110500b6016800510ca1af429540f3886a1f92065c5d50abd02ae7ba8f9f0b123bfc3b740818a4625fc166807b08261b3c41e80ca80a30b9426d84ca805b01444e4802d0f32001430f81c7030100b602889c9005a01540028865022e2d3421a87c507522d1c57b80ab105204340288055000a21945a687c507522d1c57b89c9015616d4414839f0232045c3d18b4f169a0b3423b85650c0e183c19c8361010203cc26b893a821b15244a0885d04ae04dc0548481136901460288799000a1dc2028c051000a1dc205cc78505ad014677f8ce50a6e11346ab81c50af216943498b4d086a3d5401680551eea3b543d581af0f461eb43798d6b1d82120c1ad87f511ae210400288650f8a0ea45a38db9091e370c3e9805101722d3c7a08ad3137e1f5c364860306c20a7414b823b01e20d442e5823d07ee3b8477b851d0eda3d742f1810d1dfe02e47a087ad005a1eac379835b1daa3b0467285371aae07142bc86930f4635ac24188d7108201545a68865000a1f141d48db91b862d1c24787d3089a169402881af086a1fd45a78ad3137e1f5c364860306c208ec07883510b9608f40a983f71dc23bdc28e876d1eaa3d742f18637026e035c6678de5003624e43fd8e7b06b63b047aa8f751daa3a141c982090efa0e2c15885ef1ce22292086c7cf0fca249c7b6852f0b123e7c2b289a5031615f42bf890b02f224f206bc60308061b4401e8147102502e65a68865000a1f1421a87f50f4606bc02a80d7017233946ab81c50d261e8c6b5848311ae08ec77f80d71e861eb401687ab0de60d6c76a8ec119ca14dc6ab81c50af21a4c3d18d6b0906235c4208055169a219400287c5075236e46e18b47091e1f4c22685a500a203c41a885cb047a0c547ba856503fa3e7c32f83f70ccd02e608d8361004e181c10e8603072e1f9417282cb061e16fc2d884b1017219fc2cf83e881af01540168b4d0f5606bc3d187ad0de6001443287c507522d1c21a87f515a626fc3eb86c90c0618dc09b810d0a4600ec3008813091a035a086c7e5124e069c33c882f113a0fb206bc1eb0e1100b60168b4d086a272402a800510ca1f141558b470e4202ae0338636805b00b43cc80050ee101ae18f8b4f0dce119c0b286a30606149429f402d800a1dc402a800510ca04345a687c5086a0aac5a38ce50a6e355c0e2857908ca36e408e8117089a16943498f750f4635ac24188d71b86048c02880d700aa04340028b4d10ca1e8c0558ccf1dfe339429b8d57038a15e43e284350556119422685a51ad6120c3498db911ae370c09180510f562d1c24781171eaa3b5456989bf109a1a2c2be857f0ad617842ee84cf11c637943e483610a9e238414b80f10c5a39c40178e790c6a1d140978ec106b6093c20780bd0b963a147708e8d1dee1474154806b0a461c7416687a503d61cac1e580ff0e4a0354092852f005a142a035cf410eda3d742f18da30ffe107c03540d781ae21943e28435032622844a78711064a0f7a06bc7f503fa3e7c7608b4f062a3d0c77f848f086a1a4c37f840f01ae180c6d1836111a208ec6f280f10b060d441fb8e7b07261cda0fec4350fea015400281170b6e15f42b585e10bba238c1b08297169e103c16687a509ae0f2c185419395aa1a2c5a787af129a21943e28435022e15ac2678b4f0a4612543008396825f0004569868b0d12184417788df045502ae77f8ce50a6e355c0e2857910ca1f1421a82ab08ca11342d287a31ad6120c3498db911ae370c09180510f562d1c08b8f751daa04bc05588650f8a10d408b8ad3137e2134345857d03fa238c31b87c90da2238420b803d0a6a051c2c240ab969e3d0c18a80ab022e1ebc56a894d0d160de43018523032502ae760835b0826035c30a8361047603c41a885cb047a09ac2ee80aa84d73e7c32f876d0a3a3bdc7708e710179051e294832f0d96051a115c19b0e66189a086c10d169907f6569868b086a007401182e50f4210241bb4117835e1dc2086c00510ca1f1421a83fc8043008c01087f08217042c0868844821f043c08b88448037006400d87f083ef031456a894d0d160de4115844b0cd608c40fe81f70cf508ae21a80c5014622bc07781fd0d45035e1e6822b0c6502ae5a784530b6e165c291837108420b344bf871d0156135c06b826b02610fde73880bc87d72d4c57b87be87a3122430e43ab911217ba043c67f04be180c04383eb07550dc6210803d0a461e9440a865c813315e404c837081570f4405542d195be188c376801f1d321fa4197868710560b421f0c5f71ad50f5639c87f887930b044dd435983c60d620a3c147124d01ae7ba8ec1137e12b43128d571ad6)) (q (ReplayFast.packedGroup 6 0x3fc0a2804701e60e5c0b582cd0a4603b429182cd02d621940ff85170d461c4408c40ed81da0834351846d0231052e5a789bf0e9a134c3588817101a045c3e287e306921894180840f0e361b2c4fa87390a721f22097c8050ec5046e1748113856a0d2207acb4d001610d43fa870b0b86219407f8145008e03cc1cb80810016170c5a6886501fe051402380f3034e09ec207871b01ea3b0467285371aae07142bc8da311f236b405384350aae1edc349829906b6061c76a8d6b01da120c0ff82691dfe100428b87610d46048c388845307de3e7c0894081841a1a8c040846d09ca0d2431241198ada114c426849081db148c16681a70c0e0f2c10b860f0a7614bc25980ed0e5503fe05384350aae181c2e187b70532061c3d181af06c2085c023853b0a5e12cc07981a704e603fc2cf8521059a1caa089c9f90181035601680d500b6246c06b879910c6145c36084c481ab1e6443180d513ae275444a40d5969a002c0c388a101aa1ac206bc7990e22035a083c8651232145c44b87148203029c2e186f505d61eda07cc0e101be076c0f282830a61022606282990462029c21a86f10b86061c4a6811b12e2195c17e810701de14ec29081a704f21602040c4571351012e029853d06020892005c86500162d1c5a68089137e1c445a78081058a219402e804a81132d345a3800b0a7a21943d38089168e1e9c02e800b169a2194162804b038e1bfa044cb4f15a61f5c3618089038e1bfa044c6070a56145c12a81af0cc1012e02984310a7a14ac48b851704aa05f40c181af115e012c33b83610fca224c10f85bf0b62084a040c7a30679002e5a3800b0102218c17880b68103355c1488693168e002c08c835b1d823a146dc8f751daa37943d3805d1ad605a42008ce5090615e446b84650a9e241c07883f706a23b842e58ef701022d1c00587a710ca019c31b851704aa06bc5a68435005e16dc4d087f50c060d84023819f124e12d425f890d048a044c0cd85650afe05e2040cf9f07d620a45a78f43073e2b3c56682a1169a3bfc28e876d0d563d1c3be82090112071c1a4899501ba21443208e711cf23a34475844f021e107c04080f8811337945a387a702d21a4c02e8ce51aae35ac24188d70a9e123c6dc86370ef221fc44c88eb1d1a39ec2c18da311a1002e04487990016275c4ea88a281af275c11783990405002e04484ad169e2d1c3cc83ef01aa0b341ad8ec1091e36e41e38d6b0016169c2d58ce50a6e35cc380857908ca39c42d785251daa37941c88907169a3bfc0e38921086a103c3fa814b0a9e03047cf818b0fc217843d283cb024903462078b4f0f0a10d429287b908161c6c3ee882f100603440d387bb00bd035606a86890f35035656a83d30f32200c3b8408990ca2d1c04489d7137e275406a887d08de1c5c33e855b0d322ac455b876b0a82092c3ba8445048e13ea060cb4f062a3d0c7ba80c081ab2d1c044835b1aae0a4467281c50af211944df8b4f062a3d0c38889d513ae1a4c4328f751daa37943d384010f9223344838d6b0906235c2a780f101aa19f44328abd1566194c400854681ab3e7c06a8ec107ee0d4477085cb1dee0a8432f876d1dfe147206ac8650f9223341ef880101e902265a3808910fa04e2060c0f107ee0d4448440899aae0a4467281c50af21194097835b1d821a4c4328f551d0a2d1c2478db91eea3b546f287a70b1a241c6b5848311ae153c078835107ee172c7708ef7169a103c21a87f502ca2d3c7a08ad305421f5c77f851d0eda3d742f18089022e06bc0d482550a2e071c49089811ce21b9c051899f06ce1f3c0da8f6d0b123e7c2bf80c11b461f2c667875103d90226097835b1daa3b046ab829119ca07142bc84651bca241c2c68693168e1e9c6b5848311ae153c07883510b960fdc7708ef702ca3d041508b4f1dfe14743b68f551eba178c5a684350fea2b4c3eb86c90c0621947ba8181025e0d6c76a8ec11aae0a4467281c50af211946f289070b1a1a4c5a387a71ad6120c46b854f01e20d442e583f71dc23bdc0b28f4105422d3c77f851d0eda3d547ae85e3169a2b4c3eb86c910ca044404484350fea1b24301835b1daa3b046ab829119ca07142bc8465120e16343498d6b0906235c2a780f106a2172c74283f710ca3d545a3848f1b723dd40628353199e0d8402381010f9e035467c81b51ce21f2c6d181fb03d9022656984350fea2d1c3d3818b134a0ff42be857f0bc2035c06a892702f214bc37380a3070e022448541819f3e16247b687cf008e0d841a980d786923bfc3018de51aae33940e28693168e1e9c6b5848311ae153c1ad8ec11d0a123c6dc8f751daa006c023893906c2095431b80d7199e1fec73d839304121df41c582b10bde368c4444111886a1fd43648603005e1dcc0c084350fea1b2430180cf06a60d84023811101aa058c38641818ee605b421a818b134a0ff42b5857f0bc2060443b80470a3e0ccc1b08477052e03fa0c0c0d502c61ec437381eb018505965a3812f06b63b547608d57052233940e2857908ca3794483858d0d261e9c6b5848311ae153c07883510b960fdc7708ef7169a123c6dc85230f0a0b346d188d10b0639ec1c982090302114c2cb81650e56045c0d4844b08f20954272899e83033dd47cf8eff09c505961668523086a1fd4207871d1342114c2cb87a503d6) (q (ReplayFast.packedGroup 6 0x5a42bc8465120e06cc349805d19ca35ac24188d70a9e03c42478db91d0a3e847ba8ed5006a21945a38b4d018a000c5a9805d086a20e44d08603007e37946ab8291118205a42bc8465120e06cc3498ce51ad6120c46b854f01e23a14336803d0d122b7c77f89a500d600f439284fb035e27e41ba406b9e821a4c5a3848f1b723a140018fa11eea3b546d1875905a223443bd880f028e0b5201acec107ee0d4477085cb1dee3bfc2718209023a160c6d188d080172d3c2298523059a165c1c685d70032028c05c40038006002c3a1402d8b860bb438f400380062724548802d0f3a2d3418f840f13020e42016c00310ca00b40d780dd0a2e071c1a4402d80d600d40058003169e020435e802d08de170c4c58b4d014e10d41a483c3022a1e42016c06b006a000c5a7800b010200b443285c3044200ec5a68a91008e1d2c1a481030f8a01c4383838911e902065a688e1063e2b4c2e188650532029c21a840f069210941de88ed07860e944c082b507960f3c30384f1041619f404082990076011c213858507b602ec07b852711a502060cf84bf0eb500d600189c90d422a4400585c3005a0a6405380350c0e02044e486a1008e0d82040c2e70eb62d343db84be80d7002c0358b4d10ca0d2415a80fe80d7002c0018995169a03fa011c02302f6099c44685468083206c5a6403f969a03141a440358782207a014cb4d018a1ab200fc31f00f5006606280ee800701ac001879910d1000e0358975169a002c2e18003044208740794003800601ac35e88650c361e8c0d7811506c1000e0058b4d0b86000c00c801f01e500765298a5b11e5000e3d1806b0d7a002c432861b035e2d3400185230a52147c2938b4f005226fc1a486ca8007007403586bd035e1eb43d187ab169a002c0428003006a180c0e782c7007e010201ac081169e000c01d87cf006a1e8c005806b169a06bc0428f41030e029473889bf169a10d401d82e7079e0f2c3d1806b0d7a002c432861b1aae0a4422681690af216943498d6b003a333c08f88d7108216bc29787ad0f562d34207835b1eaa3a1476a8eff0ac614d41988e990b82030c25984a51b4609a40918809101e172c11e85d90156022c13980bc815725f406080aa8187170c3db40a5886a029201fc6f3007d02961e2855705d60b9425984a5014a067c0cd816302f2093428740c19d8215a2001c02d001601ac5a687a3035e021433c840f0006088410e860309760b94163831f12de0cfc22083d711ed000e0608d57052211343d181690af216943498d6b003a333c08f88d7108202045a7802d001601ac5a687ab035e2b4c4df80851ce216bc33c8f410d7a219430d840f06b63d547428ed50c0e14540f087310b0a1dec3f48da3072a1c6c0f5867d0b8209a4760820b07320d4409185cb101211fc7708ef705421764055800308820ecc47988f702e6174c3a68345101a130c14f4003969a103c06183cd0cf22d3c569806b0d7a002c432861b059e13e40af86d303120684001888d017a15f42b140c3874e15ac2b140c19aae0a4422687a302d215e42d286931ad60074667811f11ae21040408b4f00162d340d78ad31ce216bc7a0886506b63d547428ed50a2a1cc43bd87e91b460e542e082691d820d4409185cb101211fc7708ef70542176431780aa817b170c1bb805d076e1b7a042c6bd10ca186c2e181870179020600580ff169900760058b4d0b86007400c801f01e5007603586bd0016219430d87a3035e2d3400e85230a52147c2938b4f137e00a41a486ca80a30ec41d6825f12f900a62e18187042e00a4180821f0c060b94265808112dd007601e806b0d7a002c432861b035e1e8c3d58b4d081e170c0c3802d003a01ac5a6840f035e00f400581870b861e8c35e88650c36014429d852f010a0b941e68554803b02f433c853b0a5e030400e802305ca0b1c4b788e7067e11041bf40c1969e26fc569803d0d7a219430181e103be1cc428a858500ba14ac144871b0cfa1ae41cc82cf0c9213e40af86d3031205540ca8003148a0d1c2f58a4a817b00a418080f2810b25fc301869103c21ebc18b405180a22442040c4e70866063a035c08500d6071c1c8406b805a002c04284ad169e2d3421a870b0f32218c0a285c3008e03cc3fa839701023bfc6728537053201346d180c71ad635cc38088f91b5a11342d286c91252035476082cd081e0d6c76a83490a6a01ac0d280d70a460fbc3ce8e710fc219e42d78f9f1bca0e4417f890701821fac6e180d11b75021607a8b4f137e219404287a302261892042cb4d005e03d47a08b4f01da002c05384350aae181c3fa870b10ca339429b844d1aae07142bc85a50d260a641ad81871eaa3dd476a8d6b0906235c42080c30d26235c00580a7086a155c30383cf07961c2c2e187b710ca0a641ad81871eaa3b543d587ad035e1bcc10b83611dfe3b0429784b3094a011c7b28e7101e616bc05e802f014e170c3058111124a05e4042808b0d8902f66d18269024618c41a885cb047a17640558ef71dc21d8405e40c3828a041c0238e711d821f3c2d78da304d2048c31883510b96046c10b81170352112c3b08eff09ca0fdc11e8ee10bb23bdc28e876d1eba3db42c48f9f0d62182c09780c281db2d3400585c30f6e0bbc4328299030e052c5a6800b014e10d42ab87f50b861edc4328299030e) (ReplayFast.packedGroup 6 0x1a8c03a81c7134901d65a68003035a14cc4328075168e061c2e184f10e7603ca03acb4d0652000c28c81ad08a210d429988650a561ba412a842700ea000c4bc407581e61fd42e287f680e301c45a689c9000614640d684510a662194278852b087609542138979086a1f943fa85c50fed01c65a68003025a2d4a025c88d0dbd00b63fa87c080172d3420a85dd0809000e001800b0059006e129872d0c75000e5a68b471182000c5a98865001610f4189840f130218dc28b8255035e012a005c00b00062d4c00d879910c6145c0e38b4d134a130c4bb8197169d01464db847a8037006c0018b53169a002c040401b80e20d6c760801b169e39c4432800316a62d347a08d5705221a4c6f2800b0b763a147d08f751daa07e44608ce51ad605a42008435090615e447688d700a2210473c89071d1a18c440483f70b923b842e68ef705423bfc28e876d0daa1df410488eb0df21fa2038c075169a000c5a9800b010a09840fc807080d717ec2af806a810b006c5a7868910ca000c5a98b4d0016021203ac00316a601d40fc800b01022d3203ac08f06b63b0400581871eaa000c5a98b4d00363d046ab82910d2637942dd8fa11eea3b5467280750d6210d43db862f038a333c46087f50c0e01442bc8d6b0802047c46b8841120e03c41fb83511dc2172c77b82a11dfe14743b68f5d0bc616247b68f650f9e12942c7408f80362d3c344800b10ca2d340018b53010a07e40404085830e16ec35880a7086a00bc385860b124a20bc0f34081805e040203fc46b02f101f60d781ab0896299c0ee82f480eb061c2dd85b302ee0a640538435009a087438586f10c16249403f80750eba01f406f80e101f206bc0f240718b760a643db8071020101466ab8d6b09061d8201fc03d08421cfa00dc00316a6114c00581870baa16ec14c80a7169a1e1405c81d309ca09042b0868f04e207ac1cf882f0a8e2192005cb470016006c43182f1016d006e6f2835b1aae0a44349800300162a445a38db91f423b540fc8ce5038a15e42c68465120e00fc760801b169e3d042ce8e71011e18c46b583510906172c46b854f07ee39e47708ef7054239c47a08e851eea3b546d188d113620824159876d0daa3bfc3be401b807e3b046f28d5705222d1c0fc8ce5038a15e423289070b1a2d34207835b0d26000c5a9848f1b723a147d08f751daa148c2cb82cd01d2006c01f8ec11bca355c1488b4703f233940e2857908ca241c2c6835b00162a4476a859d1ce2023c3188d6b06a2120c1d085cb0a9e39e41fb8ee11dee002c738838f00062d4c5a6840f01d23b041ad8693168e123c6dc8e851f423dd476a8da30eb223443f485831362229410485ef056606dc15482a70bb616247b68f5f1e923bfc158401b9e86021466788c11ad60e842a780f107ee0d4477085cb1dee0a846d184831e863b0476a88d10b06047410482b30eda1aac3388f47003624e41d581b6807f0d6c76a8d57052237945a381f919ca07142c6857908ca241c0058081169e39c43188e8510121a4c0018b5315222d342ce808f1ad6120c46b854f1cf21d142e581331e82123c6dc8fa11eea368c3ac87cb01322b7c2fa816d0d1221940f3882f0b3a26dc0fc8435081e2a4401e80c5007e02fc0f188ef03b61eb40d780e701d627640f786070c0607d4163833f06f6014204cc84504a6333c77f8ee10ea208f477b88ad0ce5023e3d1824281030d6c76a8de51aae0a445a381f919ca07142bc8465120e16346d18dad0a9e03c4742866d1ce239e43a285cb1d1a000c5a9800b169a00bc29182cd011e3d0c349848f1b723e847ba88c11ad6120c46889b10c763b8477b82a101320d6c76a8de51aae0a445a381f919ca07142bc8465120e16346d18dad0a9e03c4742866d1ce239e43a285cb00062d4c0058b4d005e148c166808f1e863a346dc8693118235ac24188d1136218ec7708ef70542123c2c184351f423dd40628839010102666678751115a0acc3b686ab1e8e3bfc3be408f8b2e1a2421a886515222b7c0ac85f5034a05b444e845f093a0c7c10d87f5072d021607181bd010a00bc22f4085818a148c30c85d702620e141a540819e86165c76a8e711dfe14743b686ab0ce23d1c00d838080e30134263406b882e010201ac42b0ff5002e5a3866500161e64431800316a616dc7428fa11eea00d45a78453169a1e1420782cd0b2e0cb428b85f71ad605fc21a8d7311da1c0404c89811dfe0c741cd80f10cda01ac74c801b065e0be2035cb4f062a3d0c76a880f05aa23ac7468e711cf100d60cb800b80062d4c5a685b7168e01ac1ad8de51aae0a440058ccf051e15e423289070b1a1a4c5a3848f1b723a140018fa11eea3b54460805d1ad6339424188d70a9e03c401a8ec107ee0d4477085cb1dee3bfc2718209023a160c6d188d080d72d3c229833b0a461e1416685970bc217741c688330bae017421a88ed01e602e427280470146050409440359bca355c148800b199e0a3c2bc8465120e16343498b4700ba33944608d6b0906235c2a780f11d0a19b43448adf1dfe2d3421a800316a616dc47688650d262d1c2478db91d0a3e847ba8ed51b461d640f384fb11a21fa43bd882f02da160c407811d05aa3d04047852313ce069c1f780f3035e1802005cb4d168e000c5a9805d1342002c1ad8de51aae0a445a380031182)))) (q (q (ReplayFast.packedGroup 6 0xfe5a98391046e1c441fc403d968e07e45a3803d169a03140a98ce50a6e000c0058b470d7600245a78da3018e11945a6841304ea3dd435386951d0a0b340d98e71062a3d547608b5315f23e7c77f8f431bca241c31883510d26148c0108dad0a9e0fdc73c89531d1a3b2447587f1071a1e34236899a807b002c0018b4d0d76104c0048b5313920dac1dc891f04162d3c4e78b4d052a0b34291806105360e5c24d84910a1a05b43de883e804323c407583e11ae5002e5a68021001600fc02e841700122d3c0658523007a0d0416780030d360274105896280bb2d340358009169e00fc02e85d5030e114c2dc86570016000c20b8785007a148c2af864b0a6a0eec21484d9011622ac43286bd0f52145a035c365169901760058799114d00fe0058b4700b900660538971003100c67b6803080172d34004800b169a105c18840398f5a2252005c5e1169e114c291803d037a105c0628597059a16840058833067e0fd404189d111d2025405a8124806311247a3830d0d4a0a32014c2770c49008e29e827e80432d340048b4f0e32002e5a782cd0b2e01ec29180ab0dcd002600183e3169a0024005807100d500265a680d50046002c0628201168e000c3c9859d07320022005c00b00420c7c40e400b800603540118b4d005200844db885508260f8c064803101b60c4c01e8413152201bc0f1840500160d0c0ef85e106e60242014c021169a104c3c34021969a03141a4802300062a4443280210d7a04fc002852a804303540118a9111de06bc4db86a103c600f400188cb169a0f8c20980290bba17840108299007e008406a802300060f8c5a68447152223bc3d6803900d6000c017807510ca2d4c0c382990632130c03681af08960b7c3b880a1025e068a036cb53063201b406781dd06f901b65a9840f010100fe2ae8535012e0d0c1af842d010e0d82010cec101aa008c0d98e7100060f8c6f289b708f6355c14886a102d215e43498d6b19ca120c46b8841120e18c41a88b4d005217842ee806d088e2a4447787ad00723e840d781e31dfe00f44658e85082621947ba8b471b72153c24783f71cf23a34010855d0a6a025c1a1866311e6053421680871206001432d87b30da218da010cf41007a22ac760869301c63b2477189430ba20a8428e876d0daa368c3be88d10af6160c4528e9900420a941958591007d01f6431879910cd00c63d4844b14ca0b04018406f95220d62004c9b7152229b453a804d08722d1c58088ef041612f434e8851031a002432a834d0aa2027a026c9b714e22a2453640298006008c4658a91077e035c47940238046000c04c80288047000c1f18029169a013403880c309ea0a640c385b90d12219456f802f03ba01f410580a501521e2403782670dea130c011407d8052000c27a81b88047008c0f382bb04f90136014800300e22d1a016c3510b9900a65a680c5169a093c5a68029168e000c1f18413009900a600180d507c600b401489bf12ae30241a4807d010900b602e8db9036639c406a8029138627044df869300060f8c5a68ce50a6e379419380930f4e1c540cb8d5702d203b40168579096d024e2f085dd0826279c4f2871d0b3601b2048c08704be0f42014c029169a0314127404389da28fc2778090805300a45a6800301aa0f8c209802f00861e8c54c84ab07de26ec05f81b10485010e5a6800307c6104c01480c50086013632884c30d59010e5a6802f007a000c06a83e301c217742f08029009a19e4049808515a61d9c48f891d04160ba40218399036202fa042c00307c62d3401780c50b72104c05386ad0986249441788650109024e01e87a903520ba422a80bf11cd01365a6802f030e000c06a83e30b7201343d481a9017a0fba026c18700060f8c2dc8b4d0826031414c895706461d1c02681dd08fa024c45c8087085a026c0fc89d0805303540018b4701de2b4c3b3891f123a082c014879f08b900a65a6800307c603842ee85e1168e03bc5698767123e2474105857f0ad6104c014831f06320ba447f86e70896060c06f82270c3903be5a6800301aa0f8c07085dd0bc211ec0368e711bca355c1488b4701d615e423289070b1a36e43d380ed9f423b0431883511d0a202406a848f1aae379400186931eea35ac073876107ee39e474680e31e823bfc76086931d921cd47b28f670d2e13bc1b686ed0dde160c6d188d081c70fc46d188d080db01ec29180e300da0c64373844b02a103865a6841301c210d429640eb9aae05a40e2887b02723392073c4830b4503860628b4c81bf06a40c1874681af110440340d5969a0ffc00185e507c5034e443852a81a317a423a40c3968e061c06940c18e8e086433c8900817f255c39440bd8842255c0cd84c9079102ee39d8891033d02e60238218816f0c4c4a240ab88c22d3a052c6bf0c19026634d84f50416258a047c39d04be0bea042cb530986079c0f5841d03ba1b9c17d826f0e05020626185b9014e1e5c093827100c620bc0f381eb0ac21f7c0ee81790dcd01d6432868909ea141c0f388050f9101c643286890f2613d410585170ee21f0c38a404b968e04c4053804a805b071446b84830fe635aa001cb4d005a000c2078820805b2d3421a87f5000601c45a7886509e214ac12a802d125617142064071800611445a68533063601d45a68003063601c40e389a480eb) (ReplayFast.packedGroup 6 0x148c07b805908da1c4407c80bb122a1a2456a80950f52145a05dcb53168600cc02c8b490e2203dc0258b4710ca0a6401e8517013311b407c89d713aa2d0c5a38b4d005e103c5a782cd030e148c43287ad035e082c18381a50cfa268c1578095073e175c0cd8061048a129405d4095968e061c2e384fb0a8e05b406680fe80b300cc5a78b5301ee2d3420782cd0a4613cc2748ad50f1a01840ba83ae809703dc5a48b5310ca012c38889d50b322332025c0f716922d4c57c88650dc6031410582b5134900f60198b4f1692148c5a980f7059a2d34207803d0e220dba01ecb5309e6007c0ec834080670f8c07b40199692219400c87a305be008e04c8b4c80332d3407b8b4907c62d3c166852300322d0c5a98865081e00cc14c81870046071c35f86c10e2213a4279803d15aa007c48e830702da0e9c11c83d904160ab40f5877114c620442a18a9702e203440ad4023830e0a64017801501ee2d241f18b4f0a462d4c4328391017e145c3d681af060e008c01e846d045e0e340d2867d0336059c00f80ff0b8e03342a3403381ee2d241f18eff1686333c2c58d6b00fa15e46d18de5049223e4483840f1b5a2d3c18a8f4316a63d545a38db90a9e123c35d80f11d8213f41a8831306363a141fb8f7500963b2408e858301d6355c1b781c70e2200ca01ec52316a613cc281801f02ce255419086e7009e0a2a011cb530b3208bc04a401981ee2d240738b47042226645a98b4d10ca2d0c02c83e3169e148c0c38299066e1af420782cd12ea129c01180bf0032082c11783070732231428184f3007a191c5738acf003e193c15b40c98db60322019cec1199e162c5a18d6b00fa15e431589070b1a368c6d6854f01e20d447ba8b47091e2d4c07b8af91b720b3418a840f1eaa140c27984e91dfe247448f82e100c207ac0198e8507ee012c764811d0b06215c437828107de14a400f8e7102da39e42a18e8d105612e207fc469126d010e7b28f670d2e010a07bcb4501ee2d4c5a488c3038e2d344d2831f063600a207ccb4f0a460e3207bcb491686000c5a240939d0a024a07acb471b72123c4444069932e01a2018cecb1eaa3b0406580d301aa08f428e803081e71a0c37b40eb968635ac07540ef90ca20142ce898703cd03b656980bf0e4d022e49185df011601b6024844900d9022e7b68f6f062a022a075c6930d65039e5a987d5066e1eac3d6828481c72d0c14c825b0241038605385c31249026e67282330135037e00186bf123e166432980a9111d03765a1829913a6263430186b7008e0d840d78a630e22145a06dc59d0e29035e0ee854c81ab17c44c840d386b60b4a065c35b0b99032649c8082818f06741cc86a8818b247c28140c1881e14d203dcf431d820d6c764807a817f1eac28b40b9844202e205ec7ad06b902de43587990a2d00ce21b8032816b233c5a1403180e220dc01840a5823a3b2204fce85023a23ac21582dc813724e416e4099886a158a04bc58b04b102565a98af9060e140a049c66d010d01ae5a783151e863d540358ed5091601ee2e682d300f502467ba8448811b088410a408b9e821a32044c3830035021e1c18744810b0f941f38b5c80d321fc034407b847a14747a18b4f1eaa0c5403d4083969e148c164408184aa1402025c35b0b9a0b4c150804a80fb1a4c4ef406d807e06ea035c06b1dba08f403685d90a3a22da03dc071116d01d6038831480df3d1c03740539ce218c2025c5d90a3a014c41b81bb1eda112402540718eda176a037c76d1ebd01b67718ef880d73b842e7405d889a1692029cf9f08b1012e7cf858680933e8422c403f9f42161a01ec99d018100de1b48752802f005c2ff4033816e2d32015c0e71691008e0698b48802b00545a64021849e2d3200fcad30b790076082843e8033106c5a4400b86522d22004cb4d00122d3c001800b16a600744e483b906d6247c10580191392148c14d40198006002c5a9801d0772247c4e4836b0eaa00245a784e90032007c36b80dd0ebe008a00cc07d0031007601e8009169e05240058b530042000c171891505e6228400e4021804200dc1108009169e2d34209803d030e00641668865053211bc02c821900562122011cb4d08261b3c5a7402180122d3c1668523169a00f40018413004211b41c689710d2a067a010cb4d08262d3c274878d0d9d0066005800316a600644e4836b0772247c5a6841300122d3c00f82750dad006601e8299169a03140048b4f030e00640248205025614f40468033072e18a426881f304a2216a00cc02100310076388886513aa000c48a88950a561334002895912be0072010c02100162d4c001891500122d3c4a682f305c600f45a68023011100660018009169a2d3c166802f007e002401e8b4f0a462d341c68018807f11b431484e91079008e56a818705322d340628b4f0b6608c44b8896112b6012c02a82fd03a219e434083dc804300f40048b4f00422d340628049040a04ac21b805304ba008c22b85f2804337945a6800300161aec2098ec1091e00245a783151eaa339429b803d053203145a98f9f1dfe3d0c7428e7103661a4c3a4801f005e00847ba85791b4636b447c89070c620d44432802900ba21945a9879905fe0e4401f88110e220bda02ec4850fd60fdc73c89531d1a3b2434a8231026223ac09b810b021e1fa41cf8683093d)) (q (ReplayFast.packedGroup 6 0x3a43d282cd060a17842ee857f0afa15ac017816110f210d400b83cb09ca049200dcb450032001c00a8b43168e2d24432857f01be2be44df874d123a082c496856f0ee100565a18b4500062d22006cb4d0dce24d2003c007001a0cec5a7400d969a00345a3800700320092006c00d168a001c022400d969a00645a18b49168a2194003840f002a003409a816f0a7a0c4c48b8183080d00366f28ccf0b162d0c6b5807d0af21a4c00c812d0096355c08f88d71082241c5a2840100a6011c00680931d0a123c003802f0086103c6d184fd098636e40758583023a19b473d801b01962d243ac8eff004607747ba830519ca21942db80d90a96145c1cf804f0c46211402f401596862d1c00c80c3000e00bc06b80150c15008e023800700ae008a023c019168600bc0038047000e033c011404783ba0fca021cb45000e006401e8b47169a00962128023063a130c06780d68027333c147811f11ae370c23f83f70856050a003cb4d0032001c3d38b47081e004c00c85e5081e001c54c8b4516921e8c477831f13021fca009cb4f12ee13542618980800f2d340128013168a0c145a480190f322d344328081056a17742f089790096001a012cb4700322d240098799168a21942078025169e25dc26189810a2d00962f28b490f321f4423d89c11259001e00c8b4f08a60b342cb840f16862194017852309ae0e8c055816d0382075c0e6804701060afc27f8007061604ec42980a3024d004e5a28b491686219400c8013168e16e414c818700c22d3402c8de5199e162c5a18d6b00fa15e43498d57023e235c42089070026019400c8b45080203c45a3821101263a140618dbb16923d542f2802f1eea07746d180eb1dfe010c00c8b43018600bc0ee87ad0f561ea45a38187053216e4001886509ea1a2415e820b0e2a079c26080cd015222e437a82c10049010e76083f70196010a030cb4f0b2e0b34229852312ee17543f0878d169a103c26181d30c2612941078047131a0afc06686890db101665a68de5199e162c5a18d6b00fa15e43498d57023e235c42089070026019400c8b45080203c45a3821101263a140618dbb16923d542f2802f1eea07746d180eb00b200cc00140599d820fdc0658eff00873b046f28e711cf226c476480d30a3a0aa404580d5008617640368f6d106e3d042cb82cd0a4625dc39584c30321004e00c8b4d00262d3c2cb82cd0a4602ac02c8135086e0c4c27280c080b335ac6ab8b430d262d2400c8b45000601a45a685e51eea333c08f876100262d3c291859708a603246f2858b00fa15e446b8841120e368c1828ce505ba39ec31a840101e2021c02c802f072602240308de5199e162c5a18d6b00fa15e43498d57023e235c42089070ec2368c1828ce505ba39ec31a839301123a1420080f1010e00645a7859708a6148c166849302da02ac5a4800300d221943c986890db217d477f820b105a209c56e806b00022264765819b01ea09044bb40619dfe01ea02ccda3168a0c146728de5199e0b7473d8019169e165c22982cd092605b45a48865021a140415a8eff00423a141c9808900f61a2436c85f500d620b44028add1d96226407a401380322d145a48b4d081e004c3d48059026a10dc189895d0c8a070c4494059999e2d0c6b58d57023e00645a28b4900062d342f287610026013c2478da30f5221940798f75060a339477f8e711d0a3794667858b168635ac03e85790d26355c08f88d71082241c20080f11d820d441fb80cb081e00647aa8e791d1a027c76480d30a3a0aa404580d50ea236e414c8187003e016436d80e90ae63d0402182c280b3103c6f280191eaa333c3f4877b114a176416e806d00b233e202fce851bca333c2c58b431ad601f42bc86931aae047c46b8841120e3b041fb840f00323d546dc80eb0b0639ec1c98ec901a61474154808b01aa03d467c86db12721dec2ec806d00b33db441b8f410b2e0b3422985230e56017a009cde5199e162c5a18d6b00fa15e43498d57023e235c420890700322d142008b4900062d342f2876101e2368c7ba840f060a339424788651eaa00cc28b8501056a020477f8ec100420d441fb8e85019639c473c8e8d013e3b2406985b7086a26041a4851d06320ba4154808b081603543a88db90986061c40280a7057203840f380b100c601e40f580130895013e3d6820680972d2405b836308f501165a4887b01b218da01ccb490f2621943bf80fb01fa00e201ecb4910ca000c06c8577168500ce344886509ea072200cc0191689007e05c8b4280332d345a9801f04ee007c00c8b4910ca1e8c15a83490c49006607b83e300322d4c00f85110a1a09dc2798ad5169e13a4057401f968600cc5a98b4910ca03dc00f8711007a007c5a989d516921c4443280f70b32233201ecb470532145c23680f913ae27545a78523168621943cc87ad035e082c04c83070cfa2b5404a401f803200f42888b4300662d3c166831f0a462d4c5a480f709e613a456a801f0f1a059c0258033169e148c5a98b49003203dc279801f02ce2b5416684e90f1a00f443280e715f21b8c0628b4d04160fec1fa86e706420204022823508f1012e5a3818705322d3420786e7064201841d781a5009e0284132891d0416298c33c86b7033e02b442481bf03961d1a01ecb4316a62d24432804b168e0a6401e8033169e) (q (ReplayFast.packedGroup 6 0x165a4800516a600245a187a3169a002c255827680172d3420b8040800b00145a68417008100165a6855f030a130c5a48009168616e43d1873d0331000e5a2800500062d22002cb4500022d0c5a48b4d10ca0c6c21a84f112ba103a000cb45169200045a98007006602f44e48af5169a1d5420783e3169e1eec16683af10ca0b7c14983b50a690006003803300162d240028a910d821afc1b48b4d081e21943d380b500020b34291800d001e238453187a90026015411187e1002212a404640138016001c5a48005038e008435f86c100662a440008523169a103c166800d001e04244328819094200462918597059a001c22983a3057e05b4018809c801f001c1148036801b001c5488b490d821afc1b4803310ca167406d839909ea29b444e871d13e607ac27d4001969a002c1828007169200140e38021016a1e9c54886c10d7e0da4033840f006621945a78f410b3a01441cc8e711aae23bc0268a6d0f52000400685e10bba005c1fa8db909860a64007805506120d5407181f109be0d841ce80270a5e1b9c0cf821f05f61c3c1638085073e05b428d400f898629d4003859d073200bc03488cb1522219447989930cd2003c261839f0ace0fb42a3816d03d6181420e86e6801f0bec0f3855903b9003606c800480032d3c003800b169200140e3802115221afc2ce839911de1ea40288d571ce2036c0008f41169a02d401787a70066232c033840f126a25742f08017088210b46dc88f30c160a6402a808f06c10016738800b169218dc43d8b43169a00bc12a840f0066219428b87a900320b342cb8523000a0c4c01080cf08be00940c88793009e082c05580011125001673880190a46165c1668ccf0b16002c5a4863710f635ac00d857900ba37941518b430d26003c6ab802b002a241c31888650a2e00141828ce5091e2d342078eff00663a144048011006639c400c85231692002c43285170c6e21ec5a18b4d005e00142ea800d008600b400e40119b72004400380331522148c5a4887b1686001443289b7009e1c740f5801302d6137424e84528027064418f82db113a0134536899314ea27cc4ee87fc80233d0c055800d005a004c0038a9116921eb43d58b43005e00cc4328689007a0af43c98011041620641b483990e9e053c53689330069004e76080130052007c6d180d3047a1d4428e80d5004500960b58073093900360038935001a0b6c22080388033002c5a4863710f6003c6ab88650a2e1ea412a8b4f1e8200645a48b4f001621ec0218210803336e400b8b4d0626103c09a89bd1125005e6f28b430d26333c6b5801b0b1615e4005802b002a241c24788bd0fd6098c0038b4910ca00cc01d838f00ba0a8c318830519ca3bfc742804f0d3e3b0431e801f004a08f4069851d00e2005c0dd803f003201bc06a8da30ea1010e4028811000e26dc5a487ad0f5621ec5a1800510fe21d40198b0110ca2a443578a2901de1d643c588e10c2e206453689050df900f63d687ab0a46165c1668865000e1a2415e8757125e24c419a820b034a117c1a7402d800e2a442918597059a103c0198b4910ca1d542be80e90f4a14ac0168077000a128433a401d859a001c4bb84530fc2130c1ab860a80172d3400e802f168e029c06181dd00161bd201dc06701da1eb428b401d96922d0c3d1800700761b0435f836907de117429485ed003a05b41d1403b96861fca01ccb4d019e0ff201ac15702ba13ec37287b5027900ce5a48003168600cc0038a930d421ddc4e587150fe500ce18f8b4d1692000c5a187a3081e26044d540318d1224cc27d402d863e086c0ba83970df500a6667811f1d0a006c45e87eb0d3e00966678025006a2322011c06f00ea005c01181ba804b3a140524023807e006418a401f86b600b200dc58b00fa025a00ccf6d0121005e7ba8048802b235c420401186d2031a007c0b71691002e0088016800f00644bc800b002a001c4df800f126a0c7c3128b4880172d3c0058b47002a006416c823f04820032007c00b168e2d0c0c382990032030c0038b4d081e16e400a8b49005e07745a28865126a003426181a900fe144c136801f02da1ccc0cf8395001d002e00a800b169a10dc116400b968a005400580d90721002e667858b000e002c5a18d6b00fa15e45a2801b00723b041828ce5169221946f28019002a24d418f89791eea2d342078eff1d0a355c2008693023e235c420890700a60d4401180071692219400d8af9137e1d3448f891d041622542b7877080472d3c7a18597059a0c5422980e90a46368c3b0872b057e03241fb87f101ba026c07a8e7b072600c200dc015007a2d1200ac019000e2d1400d8019000e00542bf857516860a640c38033168600945a78b450032001c0118b4d081e00e40748028806709b4014cb43004a2d3c5a28019000e22cc5a68b4910ca103c00a857d0ad603e404180dd00760c7c2d0402580322d14003857f00462d345a480df002a061c432840f0afa15ac0128ad3137e2d243b3891d04161dc4496881107a900960618025169200cc02d80b2804b00942b581b101ca0752012c399004a00042fe81d308961d043b48604804b2d24105889480472d14003801900362d145a180031691006e4598b4d081e10d45a487f300520c7c4ae4015968e1e9c5a18019000e00545a68b47168a00e400d840f169e) (ReplayFast.packedGroup 1 0xb45000a000c0008b4d0636071c4d24003969221940048007000602f428b400992f20002002cb4900122d0c0028b470f4d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008000400900000040000200000000000008000a420000410200080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008000400900000040000200000000000008000a420000410200080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008000400900000040000200000000000008000a420000410200080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 45, 52, 58, 77, 82, 85, 87, 103, 157, 178, 204, 207, 218, 235, 250] 0x40008000400900000040000200000000000008000a420000410200080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j4.mp hpred)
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 41 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j12.mp hpred)
