import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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

def mult (z : Nat) := (adjacent 6 z).toNat + (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 40 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [6,40,48] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [6,40,48], 2 ≤ w.countP (adjacent x) := by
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
  have bound (x : Nat) (hx : x ∈ [6,40,48]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 6 (by decide)
  have h1 := bound 40 (by decide)
  have h2 := bound 48 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 6) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 40) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 48) (by decide)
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
def ports : List Nat := [6,40,48]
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


namespace TripleALeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x63e)) (leaf 0x1ea2d459835)) (.fork (leaf 0xee17c2b853) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x18e23c43883) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x19a32c4584b)) (.fork (leaf 0xea1942a835) (leaf 0xdadae24a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x17e2ec5b83f)) (.fork (leaf 0xea19431845) (leaf 0xc3d8023c))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x400788ee1d834058070)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1f23644c859)) (.fork (leaf 0x1fa1f43a86d) (leaf 0xf15db256))) (.fork (.fork (leaf 0xa212423809) (leaf 0x10a20c02803)) (.fork (leaf 0x1762b4558a3) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x17e2ec598ab)) (.fork (leaf 0x1be1842f85b) (leaf 0xb8569236))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x13a2344280d) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1b635469853)) (.fork (leaf 0x1f21e434859) (leaf 0x128820))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x16a2a452825) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ae33c648c7)) (.fork (leaf 0xf61ac3182b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1141f7)) (.fork (leaf 0x13a26c4988b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x1ca38c51863)) (.fork (leaf 0x1021fc3e841) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x15a2ac1682b)) (.fork (leaf 0x1822c4578a9) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(finish h)⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨(up h 43 [41, 47, 59] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 5 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 108 [124, 76, 44] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 47 [48, 45, 111] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x16e2cc53897)) (.fork (leaf 0xf21642a819) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3102a04c09011221842008) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x108177) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1c629451883) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xd219c24829) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x115197) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfe1ec2f83f) (leaf 0xf5de43c6))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1622b45582d) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x380400610bc17028020) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1660ec19823) (leaf 0x1e23bc6786f)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1b235c69897)) (.fork (leaf 0x102a03) (leaf 0x12a824))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x43)) (.fork (leaf 0x16e29c51827) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x1b234464849)) (.fork (leaf 0x1de1fc3782f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x13a26c4a88d) (leaf 0x12d6534a4)))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x1de39c718c7)) (.fork (leaf 0x114a27) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1762d459893) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 22 [30, 54, 86] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 68 [67, 66, 72, 76, 84, 4] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [51, 36, 20] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(prev h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 89] (by decide)),(up h 119 [120, 103, 55] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(up h 100 [104, 108, 36] (by decide))⟩,⟨(up h 55 [63, 23, 119] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(conC h 9 (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a11406805) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0xc21642b819) (leaf 0x1fa3b46e8cd))) (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1da3ac718cb)) (.fork (leaf 0x19224444885) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x1da374668c5)) (.fork (leaf 0xf21dc33837) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x1822844e899) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0x1822fc58841)) (.fork (leaf 0xde19c31847) (leaf 0xc758730c))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fa3e47a875)) (.fork (leaf 0x16e2644b817) (leaf 0x11f63746c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be36c698cb)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0xf3de03be))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x11e21c07807)) (.fork (leaf 0x1762ac5182b) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x1f62ec598ab)) (.fork (leaf 0x1be1fc3085f) (leaf 0xbad6e238))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1e23bc758af)) (.fork (leaf 0x1a625449883) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b235469895)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x129822))) (.fork (.fork (leaf 0xca15424845) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1111a5) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x19231c43847)) (.fork (leaf 0xda1942682d) (leaf 0xd3da0246))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f23dc6c879)) (.fork (leaf 0x17626c4981b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x1da394718a5)) (.fork (leaf 0x12621c42883) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x820fc1e83b)) (.fork (leaf 0x1e230458831) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 34, 66] (by decide)),(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩⟩,⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 68 [66, 72, 100] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(up h 96 [95, 88, 32] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(prev h 19 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 47 [48, 63, 111] (by decide)),(inc h 3 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 124 [123, 108, 60] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩,⟨(up h 88 [96, 120, 24] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x16e29c4b837)) (.fork (leaf 0xbe16c2984b) (leaf 0xb55632c4))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1962ac4788b) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1e2344678c9)) (.fork (leaf 0x1f21e43b859) (leaf 0x12781e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1ca32462845)) (.fork (leaf 0x105169) (leaf 0xce595242))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1f23dc5b877)) (.fork (leaf 0x1422644a819) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x13225c0c817)) (.fork (leaf 0x1da2b45282d) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1822fc5d83f)) (.fork (leaf 0x1c619c31823) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1e23bc768b1)) (.fork (leaf 0x16a2744c895) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b235c64899)) (.fork (leaf 0x1fa1f43d875) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x7f07e)) (.fork (leaf 0x1622a4538a5) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x1b633c668cb)) (.fork (leaf 0xf21d432855) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xfa1041e82d) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1ba2744a88d) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3105209411821441004) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1d638c35863)) (.fork (leaf 0x1762cc51893) (leaf 0x18ff182b0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(prev h 1 4 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 98 [100, 114, 34] (by decide))⟩,⟨(bitC h 51 0 2 (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 95 [96, 93, 31] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 120 [119, 118, 88] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 84 [83, 82, 88] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 62] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 89 [93, 81, 73] (by decide)),(inc h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1ea2d44a835)) (.fork (leaf 0xee15c29817) (leaf 0x1a2334648c5))) (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e23a4648a9)) (.fork (leaf 0x15222443885) (leaf 0x108609264)))) (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x1131cb)) (.fork (leaf 0x10c175) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1121fb)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x1101bf)) (.fork (leaf 0xee1a433863) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x16e27c4c897) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be3746d8d3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf25dd3b8))) (.fork (.fork (leaf 0xd214424809) (leaf 0x11221404805)) (.fork (leaf 0x1d62b45588b) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0x1be1842f857) (leaf 0xb9d6c2d6))) (.fork (.fork (leaf 0x820c414811) (leaf 0x1121ed)) (.fork (leaf 0x11518d) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b634c49853)) (.fork (leaf 0xfe1f43d83b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ca2b452885) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x1ae32463887)) (.fork (leaf 0xfa1b43582d) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x13a26c4581b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1021f43c861) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x16a2cc1a833)) (.fork (leaf 0x1e22c456831) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(inc h 25 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(bitC h 36 1 3 (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(bitC h 60 1 2 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(bitC h 30 1 1 (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 47 [48, 43, 111] (by decide)),(prev h 2 6 (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 8] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(up h 99 [100, 107, 67] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 77 [78, 69, 13] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 64 [62, 60, 48] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [25, 26, 89, 90] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xf21842c819) (leaf 0xb3d60234))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x13623c45883) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1be3446788f)) (.fork (leaf 0x1021e43b869) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x10613f) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x1c62cc558a3) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x19a32462885)) (.fork (leaf 0xf21a424829) (leaf 0x121892))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1fe3e47b877)) (.fork (leaf 0x13225c44819) (leaf 0x124641274)))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x1fa3746a89d)) (.fork (leaf 0xfe1bc2f83f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x10714b) (leaf 0x3a06c0a813)) (.fork (leaf 0x1622b45282d) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1c619c32863) (leaf 0xbed7623a))) (.fork (.fork (leaf 0x105133) (leaf 0x1131ef)) (.fork (leaf 0x13a25449885) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1021f43d86d) (leaf 0xecdd23a2))) (.fork (.fork (leaf 0x103145) (leaf 0x78070)) (.fork (leaf 0x16e29c43827) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0xfa1e43a865) (leaf 0xd75a7248))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x1422744a81d) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ce38c638a7)) (.fork (leaf 0x14a23444885) (leaf 0x1015fb260))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x1f23643c859)) (.fork (leaf 0x1762dc59893) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 44 [48, 60, 12] (by decide)),(inc h 1 1 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 76 [75, 68, 12] (by decide)),(inc h 33 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(inc h 4 2 (by decide))⟩⟩,⟨⟨(bitC h 24 0 2 (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 17 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(filled h 55 (by decide))⟩,⟨(up h 83 [91, 67, 19] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 66 [68, 70, 82] (by decide)),(inc h 23 2 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(cycle h [44, 60, 108, 124] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x17e2dc598a7)) (.fork (leaf 0xf21842c855) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1922a444885) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1da3344684d)) (.fork (leaf 0x1ee1fc3b837) (leaf 0x12689c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fa3d47687d)) (.fork (leaf 0x1141a1) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x400608be1702c050040)) (.fork (leaf 0xce18c23827) (leaf 0x120890))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16e27c4b817) (leaf 0x120e3a272)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1b634c6589b)) (.fork (leaf 0xfe1ec3b85f) (leaf 0xf4de23c2))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x11e22c0780b)) (.fork (leaf 0x3542e8570ac1562884502a) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1f62ec5983b)) (.fork (leaf 0x1021842f859) (leaf 0xbc571238))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e23bc7386f)) (.fork (leaf 0x1a62cc4b893) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x4e01c)) (.fork (leaf 0x15229c51827) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x1b2344648c7)) (.fork (leaf 0x1da1b42682d) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f23a46c879)) (.fork (leaf 0x1422744d895) (leaf 0x12c6514a0)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1de3a4738e3)) (.fork (leaf 0x11621441803) (leaf 0xfddf425e))) (.fork (.fork (leaf 0x102151) (leaf 0xa213424845)) (.fork (leaf 0x16e2d4598a3) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 91 [89, 95, 83] (by decide))⟩,⟨(up h 44 [42, 48, 60] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(prev h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 69, 21] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 3 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(up h 100 [99, 104, 108] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 124 [116, 108, 60] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(inc h 22 2 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x11b806))) (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1fa3c47686d)) (.fork (leaf 0x19a2744688b) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1e234464851)) (.fork (leaf 0x1f21e43a869) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x18220420831) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x16a29451885) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x19a31442845)) (.fork (leaf 0xf61bc35863) (leaf 0x122894))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x1b226444819) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fe37c4f85f)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x620b414825)) (.fork (leaf 0x17e2c45788f) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1822fc5b83f)) (.fork (leaf 0xd219431845) (leaf 0xc1d7c23c))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1e23b4688b1)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b235464899)) (.fork (leaf 0x1021f43a83d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xce12423807) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1d22a452829) (leaf 0x157ea854e))))) (.fork (.fork (.fork (.fork (leaf 0x1320640b815) (leaf 0x1b63346588b)) (.fork (leaf 0xfa1d432855) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1f23c4748e5)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x104e02262))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x19231444885)) (.fork (leaf 0x16a2cc52895) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 104 [100, 120, 40] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 64, 96] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 76 [68, 108, 12] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 111 [127, 79, 47] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [18, 20, 22, 24] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(up h 95 [96, 91, 31] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 5 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 120 [118, 104, 88] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 84 [82, 116, 20] (by decide)),(prev h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 76] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 24 2 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x16a2944a835)) (.fork (leaf 0xee15c29847) (leaf 0x1e23b4588ad))) (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1f23c4748a9)) (.fork (leaf 0x3185309611021c41006) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0x1b632c4584b)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x10f1fb)) (.fork (leaf 0x17e2844f88f) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc458123c))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x400788ee1d83a058070)) (.fork (leaf 0x16e2644b893) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x1111d9)) (.fork (leaf 0x1fa1f43683d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xa212422809) (leaf 0x5209404805)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xfe1842f857) (leaf 0xb8d6a2d2))) (.fork (.fork (leaf 0x620b414811) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x19a2b44e88d) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1b635c69853)) (.fork (leaf 0xfe1f43d86b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fe3bc6f8bf)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x19e32463847)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xd259d244))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1181f7)) (.fork (leaf 0x13a26c4981b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x1521a414809) (leaf 0x1ce38c51863)) (.fork (leaf 0x1021fc3c841) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x820f41882d)) (.fork (leaf 0x1e22c4568a9) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩⟩,⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(low h 67 [68, 65, 75, 83, 99, 3] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(up h 101 [109, 69, 37] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(up h 95 [91, 127, 31] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(bitC h 43 1 2 (by decide))⟩,⟨(up h 62 [54, 30, 126] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 47 [48, 43, 63] (by decide)),(prev h 2 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 8] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 99 [100, 103, 35] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [4, 52, 84] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [22, 24, 30, 32] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x1ee2dc59897)) (.fork (leaf 0xc216424819) (leaf 0x11a804))) (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e23b4758cd)) (.fork (leaf 0x11e23445883) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf21dc3a869) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x1c62cc538a3) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1aa334648c5)) (.fork (leaf 0xf21a432829) (leaf 0xcbd90240))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1b22844c897) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfe1dc2f83f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x19e23c2780f)) (.fork (leaf 0x1da2b4558a5) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x13225449885) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x104a07) (leaf 0xec5d1254))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x64048)) (.fork (leaf 0x16e2bc53827) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0x10116f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x1422744a88d) (leaf 0x12de544a6)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ee39c718c7)) (.fork (leaf 0x14a23442883) (leaf 0x130830))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1b634c2d853)) (.fork (leaf 0x16a2cc51893) (leaf 0x188f0a612)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(up h 91 [89, 75, 123] (by decide))⟩,⟨(up h 44 [48, 36, 12] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 17 2 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 66 [65, 70, 82] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 89 [90, 81, 73] (by decide)),(prev h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xf21642b819) (leaf 0x119882))) (.fork (.fork (leaf 0xda0f416825) (leaf 0x1f63bc758e3)) (.fork (leaf 0x19226444885) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x1da3346288d)) (.fork (leaf 0xfe1dc33837) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x1822844c891) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x1822c450841)) (.fork (leaf 0xee19c31847) (leaf 0xc8589310))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x16e25c49887) (leaf 0x11fe3846e)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x1be36c6989b)) (.fork (leaf 0x1021fc3b86f) (leaf 0xf45e13c0))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x1322240c809)) (.fork (leaf 0x1762ac4582b) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x1f62ec5989b)) (.fork (leaf 0x10aa13) (leaf 0xbbd70238))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x1a626c4b893) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea3746a8d3)) (.fork (leaf 0xfe1ec3585b) (leaf 0xe8dca252))) (.fork (.fork (leaf 0xca12422805) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1ae31c43847)) (.fork (leaf 0x1da1f43684d) (leaf 0xd45a1340))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1f23d474879)) (.fork (leaf 0x17626c4581b) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ca38c628a5)) (.fork (leaf 0x12622c42883) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1a218428849) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x1131b1) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 0 1 (by decide))⟩⟩,⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 80 [76, 72, 96] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(up h 96 [88, 80, 32] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 75 [73, 67, 91] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 19 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [93, 69, 21] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(up h 93 [89, 77, 125] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 3 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 99 [107, 67, 35] (by decide))⟩,⟨(up h 54 [62, 38, 118] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 65 [66, 69, 73] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 104] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(bitC h 23 1 3 (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xbe16c2981b) (leaf 0xb65652c8))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x13a23445885) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1e234466891)) (.fork (leaf 0x1f22043c875) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0x1822042083f) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1aa33462885)) (.fork (leaf 0xf61b435863) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x14226444819) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1520a413809) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x1822fc5b89f)) (.fork (leaf 0xda1a432863) (leaf 0x11e80c))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1e23bc688b1)) (.fork (leaf 0x16a2644a885) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1f23646b859)) (.fork (leaf 0x1fa1f43d83d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xae12423807) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1622a453829) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x19e3346584b)) (.fork (leaf 0xf21d42a835) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x1ba2744a81d) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3105208c11021441004) (leaf 0x131832))) (.fork (.fork (leaf 0xea15429815) (leaf 0x1021fc3e87b)) (.fork (leaf 0x10f1b3) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(prev h 1 6 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 60 [58, 64, 124] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 98 [102, 106, 66] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 84] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 120 [119, 104, 88] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 62 [61, 30, 126] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 84 [83, 88, 20] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0xc21642b849) (leaf 0x1f23a46c8c9))) (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1de3b4758e3)) (.fork (leaf 0x19226444887) (leaf 0x108e0a412)))) (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1ba344668cb)) (.fork (leaf 0xfe1e43b857) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x1161fb)) (.fork (leaf 0x1822844f89d) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x11e0bc0780b) (leaf 0x118a2f)) (.fork (leaf 0xd219c31827) (leaf 0xc6585308))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x1ae2644b887) (leaf 0x11ee3646a)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1f63746d8d3)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0xf35df258))) (.fork (.fork (leaf 0x19214424809) (leaf 0x5a09406805)) (.fork (leaf 0x1762bc5582b) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1f62fc5d89b)) (.fork (leaf 0x1be1842f84f) (leaf 0x11c808))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x1a625c4a893) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b2354698c5)) (.fork (leaf 0xfa1ec3585b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1ca2d452825) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ce32463887)) (.fork (leaf 0xfa1b43284d) (leaf 0x123816))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f23dc748d9)) (.fork (leaf 0x1762744d81b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1021f430841) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0xc214426849) (leaf 0xfa1d41e835)) (.fork (leaf 0x1822c454831) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩⟩,⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(prev h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 23, 71] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(inc h 19 2 (by decide))⟩⟩,⟨⟨(up h 36 [40, 4, 100] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 47 [48, 39, 111] (by decide)),(pinD h 3 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 99 [100, 115, 67] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 124 [123, 116, 108] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 64 [62, 48, 32] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [26, 30, 58, 62] (by decide))⟩,⟨(up h 88 [84, 96, 24] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xf216424819) (leaf 0xb45612c0))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19623c45883) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x7606c0980b) (leaf 0x1de33c6388f)) (.fork (leaf 0xf21dc34859) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x1c62cc51883) (leaf 0x13e6754e8))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1aa32462885)) (.fork (leaf 0x1d21a424829) (leaf 0xcd593242))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1422644a889) (leaf 0x124e42482)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3b83f0700dd1b43506605c)) (.fork (leaf 0x1fe1fc2f83f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x1322540c815)) (.fork (leaf 0x1da2b45288d) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1c619431823) (leaf 0xbfd7823a))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1e23bc768e9)) (.fork (leaf 0x16a25449885) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x1ee35c69897)) (.fork (leaf 0xfa1ec3a86d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x107145) (leaf 0xf3)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x360680c918c31044048)) (.fork (leaf 0xfa1e43a835) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xfa1041e835) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x1422744681d) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1f23c4748e7)) (.fork (leaf 0x18a2944a885) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1ca38c32863)) (.fork (leaf 0x16e2cc51893) (leaf 0x18c711620)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 44 [36, 60, 12] (by decide)),(prev h 1 2 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 5, 29] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 98 [100, 106, 66] (by decide))⟩,⟨(up h 52 [36, 20, 116] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 110 [109, 112, 106, 102, 126, 46] (by decide))⟩,⟨(up h 63 [47, 31, 127] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(inc h 4 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 120 [119, 118, 116] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(forced h 56 1 (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 62] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 66 [74, 82, 98] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 89 [91, 81, 73] (by decide)),(prev h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x1ee2fc5b8b3)) (.fork (leaf 0xf21642a849) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1922a44c889) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1fa3b46e87d)) (.fork (leaf 0x1c62ac528a3) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x400608be1782e050040)) (.fork (leaf 0xf21a433849) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1fe1fc3d877) (leaf 0xf55e33c4))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0xda1341680d)) (.fork (leaf 0x1622b4558a5) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x380400610b816028020) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fe3c4778af)) (.fork (leaf 0x1a62cc4d893) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1b235c698c7)) (.fork (leaf 0xf61ac2d83b) (leaf 0xeadce252))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x5d03a)) (.fork (leaf 0x16e2a453827) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1b2344648c5)) (.fork (leaf 0x1de1fc37867) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x1ba2844e89b) (leaf 0x12ce524a2)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1d239c718a7)) (.fork (leaf 0x12621441803) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x106151) (leaf 0xc216428849)) (.fork (leaf 0x16e2d459833) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(up h 91 [89, 95, 123] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 126 [118, 110, 62] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(prev h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(up h 100 [98, 104, 108] (by decide))⟩,⟨(up h 55 [51, 63, 119] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 2 (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xfe1842f85b) (leaf 0xb7567236))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e23b45686d)) (.fork (leaf 0x15a27446885) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1121d1)) (.fork (leaf 0x1f22043c869) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x16a2a452885) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3883906a0cc18a30842044)) (.fork (leaf 0xde1ac3182b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1111f7)) (.fork (leaf 0x13e2744d893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0x1ce39471863)) (.fork (leaf 0x1021fc3e879) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x15229c14827)) (.fork (leaf 0x1de2fc5788f) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fe3045f89f)) (.fork (leaf 0xda19431845) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x400788ec1d034058070)) (.fork (leaf 0x1aa2744a885) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1f236464899)) (.fork (leaf 0x1fa2043e86d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1d22a444829) (leaf 0x15b6af55c))))) (.fork (.fork (.fork (.fork (leaf 0x1320640b809) (leaf 0x1d63346588b)) (.fork (leaf 0xfa1d42a835) (leaf 0x12581a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1e23a4728a9)) (.fork (leaf 0x18e23c44887) (leaf 0x105603404))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x19a31446885)) (.fork (leaf 0x16a2cc52835) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 47 [48, 45, 63] (by decide)),(inc h 2 1 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 118 [120, 86, 54] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 12 0 4 (by decide)),(bitC h 39 1 2 (by decide))⟩,⟨(up h 60 [64, 52, 124] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 95 [96, 79, 127] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 62 [64, 54, 126] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 84 [68, 116, 20] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 76] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(prev h 24 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1ea2d452895)) (.fork (leaf 0xbe15c29817) (leaf 0x1e23a4588a9))) (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1f23c4748c9)) (.fork (leaf 0x14e25c47887) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0x1d636c6584b)) (.fork (leaf 0x2e83d03e0780ea1c832034) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x10ea1b)) (.fork (leaf 0x14227c4d88f) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0xea19431825) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1aa2d44a885) (leaf 0x11d633270)))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x3b03806c8d61a83204c058)) (.fork (leaf 0x1fa1f43a83d) (leaf 0xf15db3b4))) (.fork (.fork (leaf 0xd214424845) (leaf 0x3205404805)) (.fork (leaf 0x15a2ac5188b) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x17e2ec5989b)) (.fork (leaf 0xc217c2b84f) (leaf 0xb85692d0))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1da394668ad)) (.fork (leaf 0x19a2b446885) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1aa34c49853)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0xe55c3250))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x16a2b452885) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ce33c648c7)) (.fork (leaf 0xd618c2582b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1161f7)) (.fork (leaf 0x1762744d893) (leaf 0x128e4a492)))) (.fork (.fork (.fork (leaf 0x1521a418829) (leaf 0x1d639c71863)) (.fork (leaf 0x1021fc3c861) (leaf 0xfadee3da))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1762ac1d82b)) (.fork (leaf 0x1e2304588af) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩⟩,⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 26, 122] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(low h 108 [107, 106, 112, 100, 76, 44] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(prev h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 52] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 2 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 52, 84] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 64 [63, 60, 48] (by decide)),(prev h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(cycle h [21, 29, 85, 93] (by decide))⟩,⟨(up h 88 [87, 96, 120] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x1ee2dc598a7)) (.fork (leaf 0xf21842c849) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x115189) (leaf 0x10be10266)))) (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1021e43b875) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x1c62ac538a3) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0xf21a432849) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1422644b889) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1fe1fc3d85f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x15e23c1780f)) (.fork (leaf 0x15a2ac5288d) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x380400610bc1702c020) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x13a2644a893) (leaf 0x11662526c)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1be35c698c7)) (.fork (leaf 0x10317b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x18a13422805) (leaf 0xc3)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x1d236464889)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xd65a5246))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x13a26c4a81d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1de39c718a7)) (.fork (leaf 0x14a22442883) (leaf 0x1005f925e))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1762d459833) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(up h 91 [89, 83, 123] (by decide))⟩,⟨(up h 44 [48, 36, 60] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(bitC h 3 1 4 (by decide)),(inc h 26 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 63 [61, 47, 127] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 29 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 66 [65, 68, 82] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a1140a805) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xb215c24819) (leaf 0x119802))) (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1da3ac718ab)) (.fork (leaf 0x15226444885) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x1ba3346288d)) (.fork (leaf 0xf21dc2b837) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x1fa3ec768dd)) (.fork (leaf 0x1822844e891) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x1822fc50841)) (.fork (leaf 0xde19c31827) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ae2644b817) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x14e0bc14827) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0xb21240c809)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1762cc5583b)) (.fork (leaf 0x1be1842f81f) (leaf 0xbb56f238))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1e23bc7586f)) (.fork (leaf 0x1a62cc4a893) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ba354698c5)) (.fork (leaf 0x1f61f43d83b) (leaf 0x1298a2))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1161a5) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ce35c63847)) (.fork (leaf 0xfa1b42682d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f23d4748d9)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x1ea394718a5)) (.fork (leaf 0x14621c42883) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xc214424811) (leaf 0xfa1ec1e83b)) (.fork (leaf 0x360300588ae1582a048030) (leaf 0x181efc5f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 34, 66] (by decide)),(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 44 [43, 36, 12] (by decide)),(pinD h 0 0 (by decide))⟩⟩,⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(up h 126 [125, 118, 110] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(up h 96 [95, 80, 32] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 83] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 47 [48, 15, 111] (by decide)),(inc h 3 2 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(cycle h [29, 30, 61, 62] (by decide))⟩,⟨(low h 88 [87, 86, 84, 96, 72, 24] (by decide)),(prev h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xf617c2d853) (leaf 0xb5d642c6))) (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0x1e2344668c9)) (.fork (leaf 0x1021e43a869) (leaf 0x12789e))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x1fe3ec7b87f)) (.fork (leaf 0x15229451885) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x19231442845)) (.fork (leaf 0xde1b435863) (leaf 0xced96242))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1b22844c889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xf85e93d0))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1da2b44682d) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1c61ac31823) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1e23bc748b1)) (.fork (leaf 0x1aa2744c895) (leaf 0x119e2c26e)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1f23646b899)) (.fork (leaf 0x1fa1f43d86d) (leaf 0x12b826))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x2702e03c04005006)) (.fork (leaf 0x15229c52829) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1d633c668cb)) (.fork (leaf 0xf21d432835) (leaf 0xd8daa352))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x13a2544681d) (leaf 0x1306594b0)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3105209411021441004) (leaf 0x103e00260))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1021f43c875)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(prev h 1 5 (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(up h 127 [125, 123, 63] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(prev h 20 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 30 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 84 [83, 82, 20] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1e23a4688c9))) (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1f23a4648a9)) (.fork (leaf 0x19222443885) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x1a2334658c5)) (.fork (leaf 0xfe1e43b867) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x1141fb)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1171bf)) (.fork (leaf 0xd219c31847) (leaf 0xc5d84306))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x16e2644b887) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1ba36c698cb)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1921a428849) (leaf 0x3a05406805)) (.fork (leaf 0x1d62ec578ab) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a408809) (leaf 0x17e2ec5583b)) (.fork (leaf 0xfe1842f84f) (leaf 0xba56d2d8))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1161ed)) (.fork (leaf 0x1622844888f) (leaf 0x112e1e26a)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xca13424845) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1ca2d452885) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x1ae32463847)) (.fork (leaf 0xda1ac2682d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f23dc7a879)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x129e4c496)))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x1d2394718a5)) (.fork (leaf 0x1021f43c841) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xc214427849) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1e2304588a9) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩⟩,⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(bitC h 30 1 5 (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 100] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 20, 36] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 47 [48, 39, 63] (by decide)),(prev h 2 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(inc h 28 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x1ee2fc5b897)) (.fork (leaf 0x1b21842c819) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x15623c45883) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1de33c6588f)) (.fork (leaf 0x1f22043c877) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x10ca17) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x1c62ac51883) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x19a32462845)) (.fork (leaf 0x1d21e434829) (leaf 0xccd92242))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1b22644b819) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0x1fa3746689d)) (.fork (leaf 0x1fe1fc3785f) (leaf 0xf75e73cc))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1a624c29813)) (.fork (leaf 0x1da2c45688d) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1c61ac32863) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x10a133) (leaf 0x114a27)) (.fork (leaf 0x16a2744a893) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ae34c63897)) (.fork (leaf 0x1fa2043e87b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x105145) (leaf 0x73)) (.fork (leaf 0x1ce2dc53827) (leaf 0x153ea053e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0xfa1e43a855) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x1ba2844e88d) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x18a29446885) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1021fc3085f)) (.fork (leaf 0x1762dc59833) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 44 [48, 12, 108] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 60 [59, 64, 124] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 52 [60, 20, 116] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 76 [75, 108, 12] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(prev h 20 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(bitC h 24 0 4 (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 66 [70, 82, 98] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [47, 48, 63, 64] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x17e2dc59897)) (.fork (leaf 0xc21642a819) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1f63ac718cb)) (.fork (leaf 0x15222442809) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xee19c2b837) (leaf 0xde5b524c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x1c629c528a3) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0x400608be1782c050040)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc958b240))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16e25c43817) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1f636c6989b)) (.fork (leaf 0xfe1ec3b83f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1131ab) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1f62ec5589b)) (.fork (leaf 0x1021842f851) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x1a626c49883) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xca15426845) (leaf 0x5b036)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b232463889)) (.fork (leaf 0x1de1fc3786b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x1422744d88d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x14624c42883) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x104151) (leaf 0x19231c24847)) (.fork (leaf 0x16e2d459893) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(up h 91 [89, 95, 75] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [53, 63, 119] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 62] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xc217c2d84f) (leaf 0x11b886))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x19a2b44688b) (leaf 0x10f617268)))) (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x3a0380688ce19832048050)) (.fork (leaf 0x1f21e43a859) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x1fe3dc778df)) (.fork (leaf 0x16a2b4548a5) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1ca35462885)) (.fork (leaf 0xde1ac3184b) (leaf 0xd0599244))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x10d1f7)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x1520a412809) (leaf 0x116a2b)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x7a0d416825)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x1fe3045f8af)) (.fork (leaf 0xea1b432863) (leaf 0xc257d23c))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1e23a4688b1)) (.fork (leaf 0x16a2744a885) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x1f23646a899)) (.fork (leaf 0x1fa2043e875) (leaf 0xf05d93b0))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1622a444829) (leaf 0x15aeae55a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b63346584b)) (.fork (leaf 0xfa1d432835) (leaf 0xd9dac356))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13165b4b4)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x12e23c44887) (leaf 0x105603262))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x13a25446885)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 2 1 (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 27 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 12 0 3 (by decide)),(low h 104 [103, 102, 100, 112, 72, 40] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(up h 127 [123, 119, 111] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 98 [106, 114, 66] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 84] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(up h 95 [96, 87, 127] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 5 2 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 62 [64, 58, 126] (by decide)),(prev h 18 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 84 [88, 68, 20] (by decide)),(prev h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1ea2d452835)) (.fork (leaf 0xae14c23817) (leaf 0x1fe3dc5f8b7))) (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1f23c474869)) (.fork (leaf 0x13222443885) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x1321640c809) (leaf 0x3943a86d0ce19832c6104a)) (.fork (leaf 0x108175) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x110a1f)) (.fork (leaf 0x17e27c4d88f) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0xde1a433863) (leaf 0xc4581300))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x400788ee1d83a068070)) (.fork (leaf 0x13225c49817) (leaf 0x11de34466)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1151d9)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0xd212422809) (leaf 0x9211404805)) (.fork (leaf 0x1762b45582b) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x17e2ec5983b)) (.fork (leaf 0xc217c2b81f) (leaf 0xb956b2d4))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x3d83f0768ea1c83305606c)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ae34c49853)) (.fork (leaf 0xfe1f43d85b) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x1fe3bc5f87f)) (.fork (leaf 0x16a2b452825) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x1ce35c648c7)) (.fork (leaf 0xfa1b43584d) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x1762744d88b) (leaf 0x12964b494)))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x1d638c51863)) (.fork (leaf 0x1021fc30841) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xfa1b41e82d)) (.fork (leaf 0x1e2304588ad) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩⟩,⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 116 [120, 124, 52] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [4, 44, 76] (by decide)),(low h 101 [102, 103, 97, 109, 117, 37] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(bitC h 43 1 4 (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 2 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 118 [117, 114, 126, 102, 86, 54] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(up h 127 [119, 95, 63] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 64 [63, 48, 32] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [22, 30, 54, 62] (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x1ee2dc59837)) (.fork (leaf 0x1b21842c849) (leaf 0x11a884))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e23b4758ad)) (.fork (leaf 0x15623c4688b) (leaf 0x10c611420)))) (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1f21e43b875) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x1c629c51883) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ca334648c5)) (.fork (leaf 0xd219424829) (leaf 0x121812))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x1422644b819) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ba3546689d)) (.fork (leaf 0x1fe1fc3b85f) (leaf 0xf6de625a))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0x3205c0a813)) (.fork (leaf 0x15a2ac5282d) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x380400610bc1702c050) (leaf 0xbe57523a))) (.fork (.fork (leaf 0x101133) (leaf 0x3dc3f8778ea1cc3385706e)) (.fork (leaf 0x16a2644a893) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1be35c69897)) (.fork (leaf 0x1021f43d875) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x6604c)) (.fork (leaf 0x1ce2dc53887) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0x108a0f) (leaf 0x124898))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x1ba2844e895) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ee39c718a7)) (.fork (leaf 0x18a29442883) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x1021e430859)) (.fork (leaf 0x1762dc598a3) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 44 [48, 36, 108] (by decide)),(pinD h 1 1 (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(prev h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 76 [75, 80, 12] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 63 [59, 47, 127] (by decide)),(inc h 20 2 (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 4 1 (by decide))⟩⟩,⟨⟨(bitC h 24 0 0 (by decide)),(low h 119 [117, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 83 [91, 67, 115] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 66 [65, 82, 98] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(cycle h [44, 48, 60, 64] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xc21642a849) (leaf 0xb0559232))) (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1de3ac718cb)) (.fork (leaf 0x13222442809) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1da3746684d)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12681c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x340380600a113c27048020) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x400608bc1702c050040)) (.fork (leaf 0xee19c31827) (leaf 0x120810))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f23d45a875)) (.fork (leaf 0x16e25c49817) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f636c698cb)) (.fork (leaf 0x1021fc3783f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1a02c05009211822008) (leaf 0xd212414809)) (.fork (leaf 0x1d62ec5582b) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1762cc4d83b)) (.fork (leaf 0xc217c2c851) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1a625c49883) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1ba35469895)) (.fork (leaf 0xfe1ec3583b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x18a19424845) (leaf 0x42004)) (.fork (leaf 0x15229c51887) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b2324638c5)) (.fork (leaf 0x1da1f43682d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1f23d46c879)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x14622c42883) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x2a03403805109c13024010) (leaf 0x1021fc2083f)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 0 1 (by decide))⟩⟩,⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(low h 80 [79, 78, 72, 96, 112, 16] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 4] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 48 [47, 44, 40] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 98] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 83 [84, 81, 67] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 100 [99, 98, 108] (by decide))⟩,⟨(up h 54 [62, 22, 118] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 56, 8, 104] (by decide)),(cycle h [31, 32, 63, 64] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xf616c2981b) (leaf 0xb6d662ca))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x19a23445885) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x1e234466851)) (.fork (leaf 0xf21d434859) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1822042083d) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x15a29451885) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x1ca33462885)) (.fork (leaf 0xda1ac3182b) (leaf 0x122814))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1b22844c819) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x1521a414827) (leaf 0x1fe37c6785f)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xf8dea3d2))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1c628c31823)) (.fork (leaf 0x1622bc5588f) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1fe3045f8b7)) (.fork (leaf 0xea1a432863) (leaf 0x11e88c))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1e23b4748b1)) (.fork (leaf 0x1aa2644a885) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1021f43a86d) (leaf 0xefdd8256))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1622a452829) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0x1d636c668cb)) (.fork (leaf 0x1ea1e43a835) (leaf 0xd95ab354))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1ba2744681d) (leaf 0x130e5a4b2)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1f23a473869)) (.fork (leaf 0x3104a08c11021441004) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1fa3ec3e87b)) (.fork (leaf 0x1141b3) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(prev h 1 7 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 64, 96] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 52, 84] (by decide)),(up h 111 [103, 127, 47] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 20 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 18 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 84 [82, 88, 20] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 58 [60, 26, 122] (by decide)),(prev h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [61, 62, 125, 126] (by decide))⟩,⟨(bitC h 24 1 3 (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xf21842c857) (leaf 0x1e23b4688cd))) (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1f63b4758e3)) (.fork (leaf 0x15224444885) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba334658c5)) (.fork (leaf 0xfe1e43b837) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x1822844f899) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1822fc588a1)) (.fork (leaf 0xee1bc33863) (leaf 0xc6d8630a))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba36c6989b)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x9a11406805)) (.fork (leaf 0x1762ac5188b) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xfe1842f81f) (leaf 0x11c888))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1a626c4a893) (leaf 0x11361f43c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xfa1ec3583b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1ce32463847)) (.fork (leaf 0xfa1b43282d) (leaf 0x123896))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f23dc74879)) (.fork (leaf 0x1b62744d81b) (leaf 0x12a64d498)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1da394718c5)) (.fork (leaf 0x1021e430841) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc214426811) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1e230458891) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 44 [43, 48, 60] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩⟩,⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 68 [66, 72, 84] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 96 [95, 88, 80] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 85 [81, 93, 69] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 47 [48, 63, 15] (by decide)),(pinD h 3 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(prev h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 99 [100, 115, 35] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 64 [60, 48, 32] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 88 [96, 72, 120] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x1ee2dc53897)) (.fork (leaf 0x1b216424819) (leaf 0xb4d622c2))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x15626c4788b) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1e2344678cd)) (.fork (leaf 0x1f21e43b869) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1821041f83d) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x13ee764ea))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ca32462885)) (.fork (leaf 0x2d03a03c0700d219832048) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1b22844c895) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0x1151dd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0xda14426845) (leaf 0x13a2540e815)) (.fork (leaf 0x15a2944682d) (leaf 0x1706d95b0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0x1fe3045f8bb)) (.fork (leaf 0x1c61ac33863) (leaf 0xc057923a))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1e23bc768d1)) (.fork (leaf 0x13a2644a885) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfa1ec3a83d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x7e07c)) (.fork (leaf 0x1131a7) (leaf 0x1546a1540))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ea1f43c875) (leaf 0xd85a9350))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1ba2844e81d) (leaf 0x12fe584ae)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3105209411822042804) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1ce38c33863)) (.fork (leaf 0x16e2cc49833) (leaf 0x158900)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 44 [36, 12, 108] (by decide)),(prev h 1 3 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 60 [59, 52, 124] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 96] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 98 [100, 114, 66] (by decide))⟩,⟨(low h 52 [51, 50, 56, 60, 36, 116] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(up h 95 [96, 93, 127] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 4 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 120 [119, 118, 104] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 62 [61, 58, 30] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(filled h 61 (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(prev h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(prev h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 89 [91, 73, 25] (by decide)),(pinD h 63 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x17e2dc59837)) (.fork (leaf 0xb215424819) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1d638c658ab)) (.fork (leaf 0x19226444809) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x106a0b) (leaf 0xdedb636a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x1c62cc528a3) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xa20c40880f) (leaf 0x400608be1782e058040)) (.fork (leaf 0xf21a433829) (leaf 0xca58d240))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3d45a875)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfe1ec3785f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x12223c0880f)) (.fork (leaf 0x1da2c4568ab) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x380400610bc16028020) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x1fe3c47786f)) (.fork (leaf 0x1a62cc49883) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xca13422805) (leaf 0x60040)) (.fork (leaf 0x1ce2a453827) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d2364648c5)) (.fork (leaf 0x1de1fc3784f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1422744d81d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x14621441803) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x19a32c2684b)) (.fork (leaf 0x1762d4598a3) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 44 [42, 36, 12] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 24, 40] (by decide)),(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 9] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 100 [98, 108, 116] (by decide))⟩,⟨(up h 55 [63, 39, 119] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xc217c2d81f) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19a27446885) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x1ae35469853)) (.fork (leaf 0x1f22043c859) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x1fe3dc7787f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x10e1c5)) (.fork (leaf 0xf61ac3184b) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x112a23)) (.fork (leaf 0x17627c4e89b) (leaf 0x128649490)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d639471863)) (.fork (leaf 0x1021fc3e861) (leaf 0xfa5ed25c))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xda19431825) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x400788ee1d034058070)) (.fork (leaf 0x13a25442815) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1f236464859)) (.fork (leaf 0x1fa2043e83d) (leaf 0xf0dda3b2))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1201c02803)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x1321640c817) (leaf 0x1d63346584b)) (.fork (leaf 0x1ea1f43a835) (leaf 0x12589a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1f23a4728c9)) (.fork (leaf 0x14e23c43883) (leaf 0x105e04262))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x16a2944a885)) (.fork (leaf 0x1ea2d459895) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 12 0 5 (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 60 [64, 44, 124] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(up h 127 [123, 119, 63] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 64 [63, 62, 48] (by decide)),(inc h 21 2 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 62 [64, 30, 126] (by decide)),(prev h 18 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 44, 76] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe5c1cfc39f19050e5e1cb83a9874e31b21cbc391072f0e5c62d4391870e0e461c88c40870f30e41c3c35b187506760ce8ce6801f003c1c3c399070f0e541c3c02b070f0e7c1c3c3a7070f0e5c1c3ccf9070f33ec1c3cce7070f00841c3ccdf070f03d41c3ccc5070f32cc1c3cca3070f324c1c3cc83070f31b41c3cc59033b31340cecb95189d03d667380f5996e03d65d68cb88043339c010cccd00432ec4667400f801e00861cf8021805600861cc8021872a00861d3802187220086671802199ca00866668021999e00860ce802198da00866418021992600866518021996600866628021998e008665b80219962008665080219922008663f802198d6008601080f5988203d662a80f581ea3132010cc390043008461d419d872e06761c8819d98b2067662d819d989e0676620819d833a30ea007c387001f0e64007c395001f00ac007c39f001f0e9c007c397001f0e44007c385001f3324007cccb001f32dc007ccb3001f328c007cc93001f3204007cc83001f31d4007cc6d001f3164007cc5b001f3134007cc43001f003c1d4cc2518550e7e1d3839f873e31ba1d3cc63074f0d74632438787320e1e1c38cb48733329c1ccc00319510e1e1ca8387870e32921cacc97072b0d7c64c438780560e1e1c38c9480570ea4015c39f00573214015cc87005731d4015cc6f0057318c015c02b18c90e1e1c38395875232221c3c395070f0e1c639439587320e561ca8c6087330e9c1ccc39918950e9e1d583a7874e30da1d5cfff07573ff461143a9870e0ea61cf8c70870f0e541c3c38718bd0e561cc8395872a31221ccc3a707330e6461a43a79ffa0e9e7fd8c20873f0e1c1cfc39718b90e1e1ca8387870e311a1cac399072b0e5461943999ff60e667fc8c1e872f0e1c1cbc39118890e1e1ca8387870e30c21cacff9072b3fdc60e4391870e0e461c28c2e870f3fdc1c3cff518350e167fa83859fe630621c0c3811f750e0e7dc838196d63eda005c00b1d450df60058ea086eb002c74f437380163a721b8c00b1d350dbe74c800b96c23a5a004c00900172fc4005436d80120db65f7800a800f0024003cbed00150016002800797ca001a1b5c00506d72f8c0034369800a0da65f0800686cf00241b3cbb70015000e00280039756001a000c00100072e94001436580020d965d1800286c300041b0cba100050d7e000835f973e000a1aec00106bb2e64001435b80020d6e5c8800286af2db41abcb6316f90d565b5835596c22dea1a2cb63068b2db45bc433d96c20cf65b58b768673287c0054337943a002a19aca1b00150cc650c800a865f285c005432d942a002a195ca1300150ca6507800a864f2834005432393c6002a188c9e100150c3e4ef800a8613276c005430793b2002a169c9d500150b1e4e9800a857f274400542bb939a002a15bc9cb00150ac600582b1938e0022154c00b0553271400442a580160a964e18008852b002c14ac9c100110a4e0058293937e0022146c00b051b26f400442899336001a142c999000d0a064ca800684ef264c00342759322001a137c98f000d09b64c5800684d32624003426792da001a131c969000d097e4b3800684a3258c003424f92c2001a126c95f000d09264ae80068483256c003423b92a6001a11cc94f000d08de4a68006846b252c0034233800e08ce4a480048437001c10dc9470009085e0038217928a001210ac007042b2504002420f925a000a105c92b000508264948002840f1ef400142058f72000a0fdc7b7000507e6396800a83ef1cac00541f18e52002a0f7c727001507b6392800a83d71c8400541df8e3e002a0edc71b00150766383800283ab197c00341b38cba001a0d4c65b000d069e32b8006834b195400341a38ca6001a0d0c651000d06762fd80028327130c0044183898200220bfc4bf001105f625e800882d712e40044169896e00220b3c4b50011059624c800882c7125c0044161892a00220afc49300110576247800882b712340044159891200220abc48700110556241800882a31204004414788fe00220a1c47b001104fe23b8008827711d40044137801204de238800a825b0024096c46f001504ae004812b88da002a094c009025311ac00541278012049e234800a823f10dc002411b886a001208cc4330009045e2188004821b102400240ff880a001207dc403000903e6200800481cb0ff400240d787f6001206ac3f9000902ce1fa800481630fcc00240af87e20012056c3ef000902ae00280ab87d2001a054c00501530f9c00340a7800a029e1f28006814b0014052c3e3000d028e00280a387c2001a04fc005013f0f7c003409d878e000204dc3c3000102661e08000812f0efc000409584760002049c2390001024611b8000811f08d4000408d84660002045c16b001102260b38008810f0594004408582c60022041c161001102060ae800080c7056c000406182b2000202fc15700010176058800480b702b400240598156001202bc0a900090156053800480a70294002405181460012025c09d0001012604d800080870004021c099000500f6000803d812e000a01dc001007702340014033800200ce0438002805f017c000402d80b20002015c057000100a602a8000804f014c000402580a20002011c02f000100860168000803b00a40004017804a0002006c0210001) (ReplayFast.packedGroup 6 0x13bc405429b85362d6a2bbca630aef29941ab457596de15d6176857589da16322b9c7c7112d15c63e28b688ad72d5c2b5c63f0ad722a42f7456994b215a652983568acf2dbc2b3c5470acf14742b2cbc70b19158e5028563940e07222afc1750abf05dc2afc17b0abf2d5c2aec67b1015156e13d855b952e202a290c52116dd156633d85598e7a2052217c97f085f10bc5b245578fc6155e3eb82a085330a645ad45558b222dba00cc01916ad14f629e8f408a6f14dc7c5454d8a7a3d0a2a5c53d1e8914fe29b8f8c8a7b3cf429ec36b1e7d14de7c3853786da3e2229acb6f0a6b154429ac2db0b1914ce5b785338b1a14ce08c84628a5f10f423144bd897a3d52296c4bd1ead14ae25e8f588a533d8c294c4511ec9148e12385238f960742279cadd09e72a9c279cb7109e72dbc279c54709e514862a3858a8a3b2dbc28ec5470b21146e12181d08a13001c24244ad8a1212b65b284ad895a0e4a28cc86f113d13ce5b784f395b613ce279858c8a271f2c53e450b8cd6142e34083448a13280c5b442a185422d6a1fbc36907ef13ac1fb450796be141e38888968a0b2a5c281c58716dd14062a4858a883f0e4c5b24413883e104e209833c89ff21a444f44f7884a2d9227aca0509eb281c0e544f389fe2dba278cadf09e32b6c278c30909e327e41ab44e78836139e208833c89b32d7c266c877113d03565b880d581aa133606b85b4898716345b744c1952e12fe2c48b6e897b3d4425ec0051ea512ee185834689730cec5af44b782ce12de0c1822c896b29fc25aca7d096b0c3c25ac32706ad12ce0bd84b384f6202a255c9a10957269c1a2417382e612ae0c481d089472d3c5b8449d8fae204a24cc0c5093319d424cc67100db0524032c07516ad004e036801380ca2dca008cb5900230044009c0130291125e2758586891f001c247ca31091d09de5b88277969609de13b8b50892b057c1aa44938c7e246a248c977092325bc1a2448f916e275a246c4a9091701340e3448994fe2da2243cb5b090f1f64243c7611075120e062848382f6120e13c880a89032d6c240c97b090325cc240c34509031f6c240c685107111fe17e847f86360f1a23ec5f716ad11ee558847b955211ee5ad847b8a322dc223cc5490b1911de3a284778e6a0d5a23ac03f08eb031c0844185830a0892239c22d08e30774238c1e506a911be0268b6488db0314236c0c1101d11ae03e8b6688d316dc5b8441986da0d52207c419081f103c19e446796d2119e52a846793da2a1222dc5b516e111665ad84598eaa11663ec883a888719d44054439912e2d7a21bcff1200100060008f1a886b000478c443380023c5a218c0011e2903d607a8de2884303d46f0441581ea377a205c0f51bb9102607a8dda880f03d46ec400f801e35c21d4c3a91ab910161d48d5a88070ea46ac44018752355a1ffc3a91aa90d861b08d3c87fb0d8469d43fb86c234e21fcc3611a6d0fd61b08d34805700ac69543f3805634a21cfc39f1a190fc61cf8d0a872f0e5c66c43ef872e335a065c0cb19790fb60658cba87330e6465643eb873232aa1cac39519390fa61ca8c9a87230e44646407f80fe31ea1f3c07f18f10e9e1d38c6887cb0e9c6334387870e30fa1f1c38718790e161c28c2c87c30e1461543df9fe6305a1edcb6d157109965b58264878f227c5af401f803e2d5a130c54904c30774130c261059d0f163eb83c58fc60f0e14f8b5a87831cec40543bf94022b821decaa715b90ece22e83b381aa11821d8ca3b14f90ebe121822480033c44000c0011e2503d66ea80f586ca375a015c39f00573444015c02b01e90eb607483ad81d60eb65ad83ad867a0eb634e83ad86d20d121cfc397073f0e7c1d6402b873e00ae0158ce0872f032c1cbc397197d0e7e1cb839f873e330a065ccb7019732e4062c0c501972d64065c67f0197032c5ab43ad99ba0eb667883ad99e60eb60108cd6872f0e5c1d6c399195d0e5e1cb83ad872a327a1cbc391072f0e5c647439180fe0e461c88c7c80ff31d403fcc7700f701fc03dcb5900f7190403dc07b16ad003e1d4800f801e357a1d4cd5107530d9c6a9400f801e0ea66a08d4e801f0d84007c00f1a7d0d86698836186c234ca007c00f07530e7c1d4c02b075334b41d4cd2f0753345c1d4cd1907530ea41d6ccc1075b33841d6c0f5075b343c1d5ccfd07572ed467f40f581ea33d21d4cd190753345c1d4ccb707532ebc65c402b873e00ae0158cc6873f0e7c1d4c39919610e7e1cf83a9872a32821cfc397073f0e7c648400f8722003a1cbc391072f0e5c63f439187220ea61d38c6a87230e441d4c38707530e141d4cc550753315c1d4cc4d0753313c1d4cc3f075330ac1d4cc2507532e24613400f801e0ea61cb83a9873e0ea601583a987320ea61ca83a99a2a0ea607a83a999ea0ea668983a999fe0ea667e83a998fe0ea664883a999420ea665883a9998e0ea667083a999820ea666183a9996e0ea665c83a9995e0ea664f83a9991e0ea663e83a998ea0ea663b83a982820ea63708b5881eb00ac07ac39101eb0e9c07ac39701eb0e7c07ac39501eb0e6407ac02101eb03d41d4c19d075333141d4cc550753337c1d4cc6b075333dc1d4cc7f0753336c1d4cc91075333041d4cca1196100ae01583a9873232ca015c02b07530e54651402b873e00ae0158c92873f)) (q (ReplayFast.packedGroup 6 0x1ec28ac6450a2b2d5c28ac1770a2b079c28ac247045d126e3eb8606866f030434042a583160a960c38b7284ab08bc12ac59104ab05d412ac17b04ab031440a41fb89a608a2011c33100470cac011cb6900470f44011c62f00470cdc011c1fb00472a1c011cc0300471e84011c247004716c4011cb5f0047223c011c1e70047281c011c3390047280c011cb6500472f74011c3cd00470f2c011c3d300471abc011c5ed00470954011c22f00471644011c48300472b1c011c2a50047008c33242a589060a9656382a586620a962df82a58a5e0a9623182a5888a162212ac00904ab0cdc12ac33104ab079c12ac33904ab0cac12ac6af04ab17b412ac255054b2d9c152c07b054b1904152c2a5124109565b7825582ea095612a849b845a126e3eb849b899e1ab2152cb65054b079c152cb6f054b0cc4152c337054b0024152c2a509371ac424dc52f0937008c24dc46309371f5c24dc4450937113c24dcb5b09371acc24dc16f093705e424dc3550937181424dc5150937162424dc591093701a424dc2190937162c24dc59f0937168424dc49b0d6b08f435ac37916e51ace5ad86b396de1ace00486b3845a1ace26786b38c0a073a358c23b0d632dbc358c0090d632dc4358c62b0d631694358c6650d632a94358c2690d632d6c358cac70d630d14358c1a30d63202c358c17b0d6308b4358c4cf0d6318140e7402396ca008e5b780238a92008e23180238b16008e2c68023888a008e22780238d62008e5ad80238fba008e16780238592008e18e80238242008e306802396e6008e0598023815e008e01c80238b22008e1c980238432008e01181cc8d630c64358c25d059d1abe37786af8dda18b22f6c1e70bdb2dbc2f6c3310bdb0cdc2f6c0090bdb17b4357c2550d5f1aac357ca970d5f2b1c357c66508f109565b7825582ea09561168255899e095612a86af8b4a1ab63268b5a84ab2dbc12ac54904ab118c12ac2550b1917b60f385ed96de17b619585ed866217b619c85ed866e17b600485ed8bda1ab62df86ad8b4a1ab656386ad96b61ab635586ad82ea1ab611686ad839e1ab626786048c9b18140e745ed96de17b623185ed96ce17b629785ed888a17b635685ed952e17b632685ed8b2217b603d85ed80ea17b649085ed96ae17b62f686af89fa194a2f6c8110bdb17b4409464d818a193632688108d5b2dbc356c58d0a911aae40886ab90261aae06286ab97fe01b22d8c8950675067e0c6819f833e0d521e8c3d10b611a862678354884f198c213c42715b51a7e5ad869f95921a7e35288388cf319e45b8469592662a1a349c22f0d272e7411646919ae61a463ae8d748c4b1894116465980fa1962346cb690d1b281c333468797160532342c4250d03013408445ef8bde2d5a33fc3030cff0bf433fc3050cff2dc433fcb5b0cf32a9c3324677958e1992339c3a700fd199e5428b688c772d6431dc0750c7519965a88b708cc7108c22e465f96e6197601c81cc8cb73a9432dc8b91d4d19665b3865980f6196603a86599242195e4548b568b97172c5b4465396b2194e30686528cab2d6432ac4170cab18e4329c33d0ca702f40a7465196b2194620b86518c7219460a786518596194616886518aa2194602b833c8c97192c31746338c6618b2327c63908b9095627e8255888a095631082558c1a095612a82c88c9b02f4326c0d30c41192e1ea864b96d2192e2e58b648c931a14324c68f0689191e5538b548c8301ec320c07d0c5918ee06785908c73103431cc4170c1918d65a98b708c672d9c319cbfd124918c644f863190822052317ca8116d118b648f8b668c572d345b845fb863617ea314c58716dd189e5b386278772189e5c783ba8c4b2e34114462390ee188e1258b5a8c4310f4310c4450679187641d8b5a8abb1cf42ae461b868e227a2fbc5f70c37139c309c5c30c27039c085460d823a1836091833c8c0f2d6c303c869107518160cb860583120d52301ca3d0c03162c5b745c38b5e170e08485c3974e170a2ffc24b0bff097440a427596ce09d6134827584ea24922fecb5f0bfb1c4444e43258e221642189c313064b0c942fecb5f0bf721e45ad45f781b617de05b81128bd704bc2f5c13506790ed65b383b5876a17ae01483ba8bd3063c2f4c19516e5179e437889c853f2d6c14fc29d053f0a7c2f3c0e10bcf063c5b945e5829a2d62242cb57090b17e4242cbf90be106de54381b7980a29fa0d5c1ab036f06dc24245e396b6178e12e829e8bc32da42f0c5790bc329fc2f0ca810bc327b42e7ca2706ad17361da8b668b972a142e5cc0b150117263808b588b8f1c442e3cb590b8f01d40a445c5816e170e064833c8aa72dbc2a945c1940a170623d8ae0876f0edc5b345bf96e216fe43785bf95f22d422decb5b0b7b0a7412e45bb92fe16522dbc5790b6f15a423445b1926e2d9a2d7c10b0b5f2e0c087429d853a2d6a2d6cb5b0b5b015c2d6c0510539125e24b8b6e8b571f1c2d5c7d10b5705dc11245a78f8e228a2d2cb710b4b2a9c2d2c87716a1168e17985868b370d341da4597844a165e11785978106165e0b483548b2b280c56d459182922d622c4c0c30b1302d419e45858e7216163ef8816871f0e3c5b2458396b2160e37f858398021c022c0c2f1067515fe16b857d86060d1a2bdc4d30b1515e652a8579949a0d5a277c4ed09df) (ReplayFast.packedGroup 6 0x1dba1ffc7750da90fd63b683f59c961dc21f6ce230eed03d607a872c87d710843b243e9882a1d9a1f3c40b0f010f96204878287c71b5c1f1cdbf080d0e666a183fe8723346c1fa40cb8722032a1cac39507d90e461c88398872b0f8c1f5439187220e521f1c3e907c7322c1f1c3e707c731441f243df87c60f7e1ef8c288f77031408447499fda1d267f784368c37186c1a14651881a194232ac40d0ca918c63188b5e8e471d24391414f829e2d6225ac4b516d11c263388708860b0c0c18245138a262da22d1c5a316dd06ae00381aa8f73280c5b445e78bce2d7a2c0c58116bd1ede27f8b5e895f1bfc257459d8aa616720dbc1b716d11ece44f8b5e898b0024262416d86ce05b214bc29716b51eb644e8b5e86cb0d943df47ab950e2da23d3cb4b16e1006e00d8b568f4b20d45ad47a3907a2d6a3d0c83b16b51e7e41b8b5a8df71bec5ac479d80122882330c0030cc10eb606e83ac8b6716cc5b845b98b722dc23cdc92116cd1e664778b648be3001c4eb43db8be22d5a1afc47b07b502861af80a086870d0c5af433b86762d7a1a0c34116bd163e2c78b6e8dfb1bf45ac46f98df22d622fcc5f916ad17d62fa8b56829b05345ac4797829e2d621dcc3b916cd0eee1dd8b668297052c5ac4015802a2d5a3cac8ed16c91e4e4738b648f2323ac5b2478f91ca2d923c6ca930f1b27e4570478b92362d9a073c0db01cf039c19e462786d2256208bc1170c4d1e2652d878994ba2dd2371c6f90dc71724371c2350dc709bc371423d86ca08f23c2c7d70b790d861b08c528daf1b5c6f447838dae37aa3c0c6d71bd91df671c8e3c8ef738e471f47779c7238ea3bace611cc91dce7308e668ee3398473146d58daa39d23b7c6d51ced1db636a8e728da71b4c79b47699eb63d72368c6d11f051b263648f928d8f1b1c7cd45bf8b7e3f0235cc6b91f911afe35f8fd88ecf1b5c6f747658dae37c23b1ce391c811d7e71c8e428ebb38e4722475b9cc239a23acce611cd51d5e7308e6c8eab1b5473c47538daa39ea3a8c6d31e711d3e3698f3a8e9b3d6c7af47419eb63d8239bc6d11f091cce3648f948e5f1b1c7ce472d8dae37ca395c6d51cf91ca635f8fda805700ac6b747278b7e3f0a392c6b91f95003e0078d8888a31994228c45116a9137624f84dd832e073a26dc4db09bb13741aa4723915e1c8e51989d68e43175c390c5d316e91c7e026871f809e239238ec07d0e3b134c112471b952e1c6e2768ada8e332d6438cc123029d1c5e5b4871792721172385c7c714f91c2606287098cf61c260848707807e2d5a382c73d0e0b1cec382cb570e0b01d40c247038e7a2d5a380c74b0e031ce41ab46ff940e2da237bc0bf02111bd60e786f5972e146a289ca050a251bce5538ae08de329f45b441a39026068e0d1880a8ddf0c8c377c1ef06ad1bae066833c8dc706cc1a246e1821e1b860308346860b0bf4182c3050dc32dc4370cb5b0dc32a9c5a746df8e7a1b7e39d86df8e821b7e5ab86df80ea089a2f9cb710a91167623d859d8b3a2d4a2dac0c102110fce3eb881487c31b0c1f0c6cb06890ea639f83a98e6215e21d3c5f316ad0c3618683a7910a2d6a1c3c5470b690e1640a838590160e163ec8385952615e20ceca05033b281c0cec243038d01fe3108b7080430084676400f801e00ae1d4802b805601fe6a08d4c804301fc010c021033b0fbc677407f833a01fe1b0807f98a601fe1d3807f80fe0e161c88385872a0e161cc838581960e160108cd286c30e1c1b0c38506c30f7c1b0cc1506c3304c1b0c3e106c330941b0cb81184d00ae1b0802b80560fce1f883f399fe0fce67e83f387e61b7e68b86df976a346236bcde50daf091c6f346d58daa1b5e5af86d79ce21b5e1828e6e8dab39c436ac5fb1cdd1b4e79986d386d23cd2368cf7f0da3001c7c046c99f221b265b486c9940e3e3a363cf970d8f00247cc46bf9fae1afe2a98fd48d733f1435cc47b1f8d07ee03e81fa8b0f2a5c2c3414996b205260a6814982921ae65d486b88d7b2da435eca03150d1ae622e86b988c21ae61d986b9815a066e08d833c8323066c0c8c19116e51ad675286b591563a9a359ceb90d673aec359c8d10d6723145ba46b181be1ac60708b728d5f2a9c56f46ad96b21ab605586ad81521ab605286ad85be194a340c03f0c25190630281c88c0f1b94303c6e70c5917b65ad85ed81f617b607c82968b6320e45ad45158c322d5a19fc33f16bd0e4e5b38393924a0e4e3758920867300fc19cc5af067303ec2e1433196ce0cc631f833191522482195c7dd065709745ad41659fd23faa011c02302cb2dbc17240238662008e195802396d2008e1e880238c5e008e54380238672008e011816596b20596501816596ca05965ee8165879a05965b381658a2a0596375816592420596198816586560596317816596d20596543816596de05965018165980605965038165801205962d881658b0e05962678165848e05965b28165809a05960e38165839205960bb816582de05965ab816586aa059645c816582ca0e4a2d8c3310b630cac2d8c62f0b632da42d8ca870b63091c2d8ca030b632d942d8cc030b63281c2d8ca970b63157c2d845bf9f7a16fe54b8fbe8b6301340e3458b96e2162e2d2858b8cf2162e5af858b910a0cfa28acb670a2b0cac28ac3390a2b18b428ac6330a2b))) (q (q (ReplayFast.packedGroup 6 0x1f3608181ca8f9308340a441f383e61f26160814c8f8b13642f947af8f5e08923e0c22d0f8308c43e0c74300c91efe30281ce8f371e2c3cdc79b0f7f08d43dfc26d06891a962a486a596e21a962bc8664871301145ab427596d209d6388827596b209d60bd82758f5209d612382758e3a09d644782758aa609d61c482758d4a09d63df8275885609d6568827588ba09d6240827587a209d613a87c18a92128a3dfc17b0f7f1ea43dfc2470f7f12dc3dfc61d0f7f067c3dfc10303a11a9e499878e8c3b223c30ec6a70c3b1fec30ecacb0c391a9e44786a78e561a9e5ad86a78e221a9e5ac86a78aa61a9e35387bf904a1efe3df8ae48d4f2d6c353c0c50d4f1874353c8110d4f2a9c353c0bd0d4f034c353cb710d4f151c20746a587121a965b486a582f61a963d486a5848e1a9625b86a5911e1a9635386a58d4a1f064be87c196ca1f0639587c1833e1ef23dfc5490f7f29cc2d247bd848e1ef629187bd972e073a395cb5b0e571e94395caa70be51c962a48b708d4f0e24353cb690d4f05ec353c7a90d4f091c353c4b70d4d0ef65b883bd8b4a0ef653983bc8d4f091c353c88f0d4f05ec353c1030d4f1a9c392c5230e4b071c392c6ff0e4b056c392cadb0e4b0d54392c7fb0e4b06343d1438982f60e263d48389848e0e2625b83898c0a0e260828389871211721c6cbdd071b109c1c6c505071b07fc1c6c16d071b0d541c6c4a1039d0e2e05d838b81a20cf21c4cb6907131f441c4c17b071307441c4c1cf07131bfc1c4c38907172d941c5c7d107170f441c5c17b071725f41c5c72507170e2c1c6c38d03991c960bd87258f1e1c9630f8522881f1884207c40f08c51c8e76a8eee8daf3b5477546d59d563af21b7c36f1d850ffe7558ec287230ffc1c843f587ea0e4235cce0b0e550fb670583ec87cb0f946fd43e387c637ea355cd8f1b5119ce6c78dae8b7f359c6bc43999ace35fa1b0c36107310e561ca839886e31c941b7c36f06e30dc41ffc3ff0ac31b5c2b0c6d50ac31ae41f2c3e50ac319cc2b0c4010b7d15363558b5888031584200c54d08030d8420043f993f61c8a0a7c711029d0d861cb83f881970d8406543ef86c20fba010c36100411d761b087bc8e4b0d843ae436f86c20dba1b8c36106e10ffe1b083fe8daf0d8439246d586c21b5a35cc3610da90f961b083e48ce70d8435c45bf86c219ca2b0c3610b7d15361b0854c88030d8420043f986c20fe21cbc361072d147e4468ac489cb29ac5344455957e261209ec455027903ce22a80f28963147c258439f8ac21392010c021073d1ef60108d0687df0fbc3de40cb8196340a3dec0cb1a110e5e06583968e531ca47f247738e523f8a1c0cfad070114de29b8fa48edb1db47d2452b8a561dca3b4c7690ee51e0e2958f6c8f031da47b640019df600023b3cefb0ecd1df677c87668ef73b3c77147779d9e3b92005c00b1d6d1d6e0058eb48e9b1d6c75a44158e9a10523aac74d0ea91d063a087548eeb381470d46d39c0a387207acdbb01e9152e6dd86d2801f003c6d043fd801e367a1f8c3f107f90e7e1cf854a8197032c675476f9fce3faa1efcc2507bd14f6612853c8a5b14b47d144bd897a1dba3b9c4bd1edd1dc625e8f68884310847b3476f88423daa065c0cb19a5008606580208e533f4439446bf9f9e1afa1c0cfb507010e0e7d983828a6f3de429b476d9eee14da295cf2b0a551da6794852a80033c3c00047679e1a000221acf0b08691d96784843488673c1c21947639e0a10ca218cf0308611d7e78084308ebb1d7475f436f86de3ab23aec36f1d51002e74a800a8eb73a4c005437d9d220df23acce8f06f90dd674683748eaf3a2c1ba43739d120dca1b8c75706e10e46742837086df0e441b7475787223a1a20ace5f08291d5672e84148817396c20547539cb2102a204ce5708111d4672a8408880f394c203474f9ca2101a1ffc74f07fd0fd672683fe87230e441fa474f8722393a3a6ce370eb91d0671a875c8e6f38cc3af47339c621d7a397ce2f0ec51cb671687628e5738ac3bd47279c521dea392c7250ef90fb6712877c87230e441f647259c4e0e461c88e088daf38341c8c3911bf11b561c88dfc81eb374407a46d39ba603d21f5cdcf07d51b466e683ea87d3372c1f446c99b920fa21f3cdc707cd1b1e6e283e687cb1b1c1f243e39b820f921c8c39107c51b1e6e183918722369a35ccdab07230e446c646739b220e461c88d768b7f35ec1c8c3911ac915361c88d68880b352c20244039a92100a200c54d08010e666a2840087230e441cc454d8722351a1fecd2707f9152e69283fc87f7348c1fd453f9a420fea1fcc53f07f10e5668e83f887230e541c8453f9a3e0e561ca8d00872f0e546824021872e00821f7c3ef00410e566748395872a33421b0c3610ce510de7f7843687bf304c1ef453d982a0f7a1c0c3810e490e0e1c186b887030e043934383870616fa29bc5370e5d14b629686c68a6f14dc399452d8a5a1b2229bc53d0a7d14b629685368a7b3df439b452d9ef61b42295c52b0e8112f625e874c884310843b4452b8a9614aa25ec53d0a59108621084bc8a97152c7a7453d8a7a3d32210c4211e95152e36a854a8a7b1b4c2a64421884214f236acf310e9d1b4e797875088433cb4369436f9d060dba20ac7570e55102e3ac875288131d6c3aa44078ee6) (ReplayFast.packedGroup 6 0x1bd608c833c8c9b05ec326c3670c9b1ce4326c3550c9b2d5c326c4a10c9b01140e6438996e20e260bd83898aa60e261c4864d878e1936121864d8c9a1bd63fd86f58a0a1bd60b386f58fc61bd65ad86f58c0a1bd23f1cb710fc705ec3f1c5a50fc72a9c3f1c5790fc70d9c3f1c1db0fc71ce43f1c3550fc71e843f1cb570fc7065c3f1c0450a3519360bd864d95be193656d864d88461936553864d8dfe19363f3864c871305ec1c4c54f071309d41c4c86f07132d6c1c4c605071315441c4c47f07131f8c1c4c50507131fac1c4c7ed07130f441c4c64b07131bc41c4c57907131bfc1c4c73907130e240e647ed88ba1fb60a487ed83fe19423f5c5510fd72d643f5c1f50fd708343f5c6510fd705343f5c1490fd7118c3f5c2bd0fd7192c3f5c5ed0fd715e43f5c38b0fd71ce45ab47e395be1f8e21187e38f8a1f8e23d87e38c961f8e3f187eb88ba1fae1d980ad815a0cf23f4c44d0fd3114c5b941058e2204165ac81048fab3ba43eac8fb1dcd1e0e76587839d8e1e0e3be8782820b04143eac0c30fab02d4235c62108c5103e47b8344858f0b4c163c711058f135c163c549058f2dc4163cb69058f1414163c2c7081f10ac207c97d081f1174207cb65081f0f34207cb67081f2894207c503081f09f4207c54d081f077c207c357075f27b41d7caa315c10b1e26b82c78f620b1e0bd82c796b20b1e56d82c788460b1e53b82c788320b1e1d782c68283135c0a0c7b1028305ec0a0cb590283153c0a0c275028321bc0a0cb5b028311fc0a0c7d302832d9c0a0ca2502830504207c1f306131374239410396d2040e18481038206103e26b840f857e103e062840f8aa6103e282840f881e11ae215846b95a211ae56c846b88ba11ae1e8846b8a0611ae13e846b902211ae0ef846b8a9211ae5b8846b8af211ae332846b911e1222207cb69081f1c44207cb59081f040c207c4d7081f0c24207c505081f1ec4207c17b081f103c235cb7108d7108c235c41908d70894235c24308d7091c163442393da108e5518ae4881f1c44207cb59081f151c207c545081f108c207cb65081f280c207c46b081f1e3c207c615081f2d5c207c0bb081f0344207442396b2108e26b84238a0a108e15f842382f6108e21187d58cc61f563ea87e988c61fa61e587e987a21fa61e987e980d21fa620c87e9889e1fa615487e986da1fa64f687e986aa1fa657287e9896a1fa615287bc8613040c184c4d706131ec4184c2bf06130314184c17b06130c243f4c42b0fd325f43f4cb650fd32da43f4c5050fd3118c3f4c45d0fd30f443f4c3cd0fd32d9c3f4ca250fd3140c3f4c27d0fd302cc3f4c8110fd3077c3f4c3570fd327b43f4cae10fd312d43f4c47b0fd32ab43f4caa30fd3091c3f4cb5b0fd32dc43f4c4b70fd318143f4c5a10fd318843f1c0570fc7014414b430982060c2626b83098f620c260bd83098e220c265ac830996d20c2628283098b2a0c2656f830995b60c265b2830986121f8e53b87e388321f8e11287e38faa1f8e12187e3858e2dc220cc075083301f420c47d5829a1f560a487d580a61f565ee87d588c61f5631087d58166140a20ccb6708332d5c20cca250e010b1e26b82c78f620b1e5ac82c789b20b1e1e382c796b60b1e2a782c790de0b1e23f82c78fa60b1e5b382c7944a0b1e0a082c783e60b1e11282c788e60b1e03a82c786da0b1a0a0c227028301d40a0c14108332d5c20cc2d108331c0420cc25908311f4e5ac87d380fa1f4e38e87d383e6089a1eac97d07ab2b641eacb6507ab0f5437841038d6e040a3e2cb590f8b29343e2c5790f8b1c043e2c1df0f8b2d5c3e2c0cf0a991e0e76f87839db61e0e77a87839de21e0e3b2861b8ec6186e792861b9e46186e3c1861b8ee2186e7ba876c88d711ac5ac42c78e022d5a13ac8770be5040e13a810382f6040e388810396d2040e08182c7858e186e3e6861b96ca186e211861b8cc6186e254861b88c6186e1e8861b8c96186e378861b860e186e15b861b959e186e3f3861b8f7e186e5ad861b8f8a186e30d87d3839e1f4e2d087d3890e1f223e2c8930f890b1e08182c796d20b1e13a82c782f60b1e38882c796b20b1e3e682c796ca0b1e3e982c78fce0b1e3ea82c78dfe0b1e34682c789420b1e37882c795b60b1e1aa82c787a20b1e16387e38a0a1f8e1b387e382921f8e22e87e388c21f8e1d987e38af21f8e03887e380d21f8e0ff87e3815a1f8e08c87e396e21f8e19e87e3889e1f8e22587e380ae1f8e02a87e3854a05b23eac17b0fab040c3eac2750fab1f4c3eac7e70fab1f54326c64d16b51f5613a87d58faa1f8e0bd87e382061f8e3e987e38fce1f8e3f181ce8fcf00243f3c477096d1f8e30287e3833e1f8e39587e38fc61f9e3d087e7954e1f9e5b885488fc71fec3f1c82515bd1f5613a87d582061f560bd87d591261f563e287d58a9e1f565ad87d58c0a073a3e9cb690fa727b43e9c6670fa70c3c56e47c98af22dc2081c275020705ec081c7110207090c081c7c502072d6c081c54f02071814081c7c902071f34081cb65020712a4081c10303951f365b487cd96b21f3650187cd8de211ae1e8846b926611ae23581488f932da43e4c2750f931c443e4c7cd0f931bfc3e4c6f10f932b6c3e4c3d10f931f2428247cd84ea1f3612187cd8f8a1f362a787cd96b61f3630287cd82f6)) (q (ReplayFast.packedGroup 6 0x13a4162c4cf0a0503961ea80e580ea0396160822680ef040c03bc00700ef1c4403bcb5900ef2da403bc07701cb1d0c072c73501cb2d5c072c07501c904162a4810596e204162bc81058712041631c840c81cb1f1c08240778e2201de5ac807796d201de0bd807780ee039638e80e596ce039608180e5899e039611280e580ea03965ab80e5854a039614b80e58232039625380e58e72039603880e58f82039601380e58a0a039600380e58aa603962a480e58582039615780e583ae03965b880e5829e03962bc80e58b4a03965ad80e581ca0b1644782c58c560b1622682c588a60b163f482c58bd2197214bc463052f2f7423040e596b2039603a80e596ae039639c80e58af2039607282978c960a5e22e829787660a5e2158297882e0a5e56f8297867a0a5e23d85ac820b0f54082c11f020b1c44082cb59020b0c94082c149020b014c082c0d1020b0e2c082c3d1020b041414bcb65052f280c14bc97d052f12d456e407796d201de3e88077820601de00380778e2201de5ac80778a9201de5b88077852e01de3a180778e6a01de2f0807796ae01de1e8807787aa01de22e8077829201de1628077858201de15980778ca201de03b842396ca10664998b66852f152414bcb71052f2da414bc7d1052f040c14bc007052f05ec14bc711052f2d6414bc4cf052f090c14bc1f3052f1f4c14bc2970833136420cc22708332d9c20ccb5b083301d420cc47f08332d5c20cc73908330a9420cc5790833194420cc0e5081b192c22e43d58e220f565ac83d58d0e053a14bc86f078d040e0818297852e0f563a183d58b8e2d5a1dec5790c5d0a5e5b48297852e0ef638883bd82060ef63cb83bd8b220ef60bd83bd8b8e0ef65ab83bd8e720ef63a583bd877a0f561e883d587aa10362a9840d8a921036160840d96e21036116840d8af2103626b840d8c5e10363d5840d911e1036567866487ab1c441eacb5907ab090c1eac24707ab08341eac11f07ab04741eac3c707ab035c1eac49706790ef6214845c852f040c14bc297077b1d0c1dec5c716ad0e265b2838994060e264998a88852f2da414bc103052f1c4414bcb59052f1e5c14bc591052f009414bc17b052f171c14bc07d052f01c414bcb57052f2d9c14bc297071312dc1c4c389077b0ef41eac2a507ab0f2c1eacbdd07ab118c1eac05f07ab06443de42a596ca0a964be82a4877b1c441dec103077b2da41dec5c7077b2d5c1decb59077b1e5c1dec591077b01f41decb67077b11741dec42b077b18e4152cb65054b22a4152ca03054b18543534191854a06460c8835487131d2c1c4c739071316441c4c17b071312dc1c4cb59071301f41c4cb670713154c1c4c54907132dc41c4c5790713162c1c4c0e507131a341c4cb5b071318140e742978b8e0a5e5ab82978e960a5e39c82978e220a5e5ac82978b220a5e1238297841a0a5e2828297852e0e26215838988ba0e261e8838987120ef64f683bd88320ef632583bd8af20ef65b88548871312d4570429796b20a5e2c8829780fa0a5e5b382978f2e0a5e2ca829789e20a5e5b28297944a0a5e2a4829796e20a5e2bc82978c96193a02ec05d052f016414b414193660d12072cb6901cb303c072c41901cb27b424440d78a9e035e13a80d796b6035e30280d788fe035e15e80d78bda035e23180d781ae03960728296820b1034082cb69020b11ac082cb71020b1784082c3d108b9040e0bd81038e22040e5ac81038aa6040e081810585a60416082814196d205062a4814182820e263d48389848e0e2638e8389896e0e265b38389877a0e265b2838989520e261c483d58f7e0f565ad83d596e20f5656b83d588ce162a1decb59077b22a41decb57077b2e2c1dec14d077b08bc160438982f60e260a083898f520e261238389896e0e260818389820a0e265b483898a920e26169838989520e263df838996b60e265b883898aa60e2630e83898b160e260ed8578828304140a0c71102830e240a0c42b028311740a0c5490283040c0a0cb6902830b4c0a0c3d502832dc40a0c5530283135c0a0c141077b14141decad1077b119c33243898e220e260818389820a0e265b483898a920e265b8838985a60e261c483bd96ca0ef63e683bd82f60ef65ac83bd8f620ef626b83bd82820ef61e383bd84860ef638e83bd844a0ef65b383bd80ea195a1c4cb710713198c1c4c3d107130e241dec64b077b1bc41decad508cd0e265b8838982f60e265ac83898f620e2626b838982820e261e383898a0a0e26211838984860e2620c8224858f090c1a3410582060416169810582f6041638881058aa60416163810596d20416082838996e20e261c483bd88560ef64be83bd96ca0ef61de864d8f521936447864d848e193625b864d88ba19361e8864d8f8a19362bc864d88ce19361b3864d83be1936326869f8d3e1f8e0cb83548f8b19943e2cacd0f55119e52a87c4877b10ac1decb71077b0b4c1dec467077b11741dec3d1077b192c1dec6f1077b2b4c3e2438982060e26163838982f60e26388838996b20e261c483bd96ca0ef63e683bd8f520ef612383bd8e3a0ef65b383bd91520ef65ab83bd97160ef60a683bd845e0b021c4c10507132da41c4c10307130b1c1c4c2d3071305ec1c4c7110713154c1c4c389077b1ea41dec247077b0ef43f1c4b70fc72d6c3f1c6050f79) (q (ReplayFast.packedGroup 6 0x15e43d5405396e2014e0a6805380be014e02980578232015e5b4805783ee015e3e180578f8e015e123805796b2015e16080578242015e15e80578566015e117805784aa015e0c8805782ee015e0b780578906015e2268057881a015e1aa80578bda015e19e80578162015e02a80578f56015e52f805794b6015e11e805796e6015e1ad80578072015e1bc80578f12015e20f80578c6e015e24280578e4215e202aca730ced008e5ac8023852e008e08c802396d2008e3e58023899e008e123802382ce008e22e80238766008e0a48023882e008e10c802383fe008e19e8023804601563cb811c80470ecc011c29700470464011c45d0047105c011c33d004701d4011c07b0047154c011c0550047015c011c0bd0047202c011c81500471524011cb7100471134011cb5b00471814011c16d00470d94011c04f004717e4011c1f9004715e4011c67707190046067801180ee0046388801196b200462a9801189ae0046267801196d200463e6801196ca004614b801182320046008802396ae008e1ea802380ea008e24780238b8e008e06880238176008e0a480238716008e310802387a2008e22480238de2008e06b8023958e128a008c7110023033c008c4d700232da4008c01100471bfc011c6f100470f44011c1490209004603b8011819e0046269801196ce00465b4801183ee0046388801196b2004626b80118f9a00465b28011852e00462678011893200460b380118022008e11180238422008e1018023843a008e3218023829a008e0a480238f6a008e1e8802387a6008e3258023804607be37881ef860e07be1ab81ef83e207be40a81ef824207be31d81ee8023004408241ef96d207be1e881ef879607be0f784578a26115e5b88457889e115e2d084578b3e115e0c88457847a197a082c0cf020b2da4082c711020b2d64082c077020b01d4082c20d020b0864082c07b020b134c082cb67020b07dc082c4d7020b1f34082cb65020b0a5c082c119020b133c082c499020b059c082c553020b1524082cb71020b07bc082c45d020b041422bc6390f2d07be5b481ef8e2a07be38781ef87a207be32581ef83de115e2898457877a115e52e845794b6115e13a845786ce115e390845796b60f6e2fc83db809e0d92082c4d7020b1f34082cb65020b2da4082c4cf020b1174082c3b3020b1954082c417020b2054082c33d020b1134082c051020b2d6c082c47f020b1814082c5570fd9004603b8011819e0046388801196b2004624c80118e2a00463878011864a004626b801196b200465b48011829200461e880118de200463e6801196ca0046325801187a600461e58011852e004622b8011829a004602f801189a600465b3801183ee0046267801182ce00462a980118a9200461608011857a0046090801185660046082801196e200460c8801186ce004652e801194be004652d801186aa0046390801180220f6e12a83db847a0f6e22683db96e60f6e2f683db80720f6e1bc83db8c1a0f6e058841e83df2da40f7c71503df1c3c0f7c3d103df192c0f7c6f103df0ef40f7c51303df296c0f7c6ff03df0d9c0f7c1ef07b717e41edc6a307b7013c1edc36507b707341edc19f0e55004611f801187b600465b980118022119e022846786f212b21edc23f07b72dcc1edc35b07b700e41edc37907b72dd41edc4ad07b718dc1edc8b907b5033e067846780ee119e388846796b2119e24c846789de140a229ca2506ad0b167b182c582823d920a7c07b029f01f40a7c075029f17bc0a7c8a916cd03961ab80e58af2114a067c0cf01cb03940a7c7c716d1039606780e58e2203965ac80e58a0a03962a880e58a92039603b80e58aa6039624c80e5891e039612380e59016039640b80e596ae039612b80e596d203962c580e596ca039616280e582ea039614b80e58caa039603880e580d2039603e80e5845a039622e80e596ce039616080e5855e03961e580e583ee03960a780e5889a039606980e588ce194a067c711019f2d64067c505019f1524067cb71019f1544067c077019f0394067cb69019f162c067cb65019f12d4067cb57019f01d406744b58cea12d640584b5896a205a2c5c97d0b2912d65b484b58caa12d622e84b587a212d61e684b596ce12d651d84b583ee12d632184b58f6a12d60f883bc819f0c94067c0c5019f033c405448f96b2123e24c848f8c76202a072c48f01cb2d5c072c17701c9123e5b4848f8e22123e5ac848f8932123e282848f8aa2123e2a4848f80ee123e2a9848f858a123e038848f80d2123e03e848f96ce123e152848f83ee123e14b848f9016123e40b848f82ea123e32a848f84ae123e226848f88ba123e5ad848f8796123e23f848f88ce123e329848f89fa123e069827e88cf2d6c233c44708cf17a42f6445395461992226cb71089b1694226c7d90af105064da8140884705d413f440d894e1036250835487133ea41c4ca5f1f4d0d961aa83658c0a0d9625081cc83ef2a4c0fbc9f9091d07be0f781f78bae07de0fb83658ba60d9639083658f120d92162c14d058b0b04162c227058b2ee411441f3981e1222081c66316c9039638880e581ca2d6203bc71100ef01dc081cb5902071cf4081cb57020701d4081c1490207040c0f9c4d703e7144c0f9c3d116d1040e5ac81038e0a040e36f81f280ef040c03bc077058b) (ReplayFast.packedGroup 6 0xd1c072c30d01cb0204072c5a101cb03940e9c36703a705d40e9c22503a708b40e9c4b703a701a40e9c40d03a702440e9c19103a72dcc0e9c03903a505261e6845c81cb03945b8405385d6014e5b7805389ae014e029814989da140a029c6e100a70bac029c34700a72dbc029cb6900a728ec029cb6700a70524029c60300a72a5c029c4fd00a7014c19bc595066f17b45b240538182014e2178053821e014e19b805388c6014e5b280538b42014e08c80539406014e5b8805381ce014e0298ae08dc32dbc370c4d70dc32da4370c2eb0dc30d1c370c1750dc308b4370c0910dc30894370c0690dc301c4370c0c10dc31f34370c42f0dc31b843e8c1090fa300d43e8cb730fa3118c3e8c09708b91f3623787cd8e36168a3e2c5f30f411f0657087c1981a2b7a186c31306191ebe37f87af94061ebe5b287af8aae1ebe02687af850e0722288c51107851ea63f088108d3f129434f41a9835211f23c4c4a50f13127c23944db89b611a20eec25903b91dae1e58b728ec3079416747219d761c865ed8eb88e2b3a9438ac3631d4d1c3e1f683f486830c2c1a046a78eba1a9e67f86a799fa1a9e36786a68d9b33fc366c6cd19f91c166ff8e0e8e073334381c0e9199d1a9e67386a787de1a9e3538ccc8dbf3ba436fcbdf1dcd1a9e67386a787de1a9e3ae86a7999e1a9e67e86a7826a0eb2114c1e3045301ac11445dd8a7a17762ee83de8d473a94351c8b31d4d0e965b483a586ae0e962bc83a593de1eaa132c32b04c90e76774839d9dce0e761d2839d873a2dca34fc49f06a910b6026842c8bab22ec2f843779d760dde1bb8eb88ba317542e8c5d116e91a363a7868d9e461a361b9868d8ec61a36757868d9de61a1e7608ed6875b1a5c1d645df8a7a177e2ef83de885b10b4084467d8e7e19f6398835687473ba41d1c3a31dcd19de073810e8a2f2d6c28bc0e70a2f0a7428bc517067919a636786688c370ffc30dcedd0c373bdc30dc7650c371b5430dced90c373bcc30d466f8e862d5a334c5eb0cd31b14334c36b0689182e3058b7487f3001c1fc465f93da197e5568ae08c4f22b4313465d809a197620981088cab01ac32ac07316e5194e075833c8c9f10bc327c4250c9f193c56e46518bd60b32327ca0b16c90c361868b708be71dac2f9464d806a1936085864d803a0742321cb730c871fa4321c3c908c911be0ba846f940611be237819c83d72d5c0f5c8a903d707ac2b546418dfe073a1d0cee907430e84773451f9116147e28f835e8c6f01ec31bc07d0df518be334862f8cfa0d122edc5db0909187607c829c8c2b35d430ac19f1ae5183e7b1860f9eca183e220860f88920cf2304c04d0c1310340e345f38ec20d5a2f6c425066d175e30785d78c121e222e9cfa90ba7136c7d345c78abe16422cfc10f0b3f155c2cdc5bb16c915de05f85778e06202a2abc10f0aaf2e4c08945098d9e1426362834480db19b403641dd83ba0b3a270c3cd08c9137e1c08772869f3a941a7c34f1d4d13566d284d583ce368a1a6c34d09ab01e400a44b5940a2da2256c7d9095b1cc440944998636178a247cb59091f18343cb44678932119e3388b5888af188c22bc31b078511360bc844d82de1136302844d881a07221a5c34b0a11007e062801e86b719bc37c415d82ba0d6e2ce835b86b60d520c0cb850303060432044478f8e2da220bcb59082f0f842e443db96b20f6e1f0858287ab3ea41eacfa707ab13841eac4df16e5019633880658cea01960328b58876731341d9c04f189d0e366fa838d865637da183cee9060f3b9c183c307071b23d45ba438b9f520e2e2b48fa686f721f42f941999aea06660cc8d7286f305d41bcc17b06f305dc1bcc80b06f319d45ab435183ba0d4612c82d0820b13e4082c3510a1103be0f1810481db03bc076c0ed06790d961e886f080bb17b402ec05d06790d6e1b38576844f2d9c113c079044d049667f8125824a33f2183cee9060f240477342559d7609561bd8eb8844f166c5b3420396e2080e55382038b4a080e5398ae083e711f40f9c5d103e717543c441f183be07c60ed87a083df07cc33341eb83d611f20a4c4d50a0504760f687a4820b01a411340d78c0a0a62069cb5701a70e9c069cbfd0bf1034655385b0819f01ec3d740bd96ca02f630a80bb91521e3a03bc9f300ef27fc1ab4053954e2d6a011c275078d004600880238e22008e5ac8023848e008e5b480238f8e008e011805396ae014e1ea805380ea014e0bb8053845e0b02011c0110047033c011cb6900471f2c011c71100472d64011c0770047135c011c4cf00471264011c88f0047134c011cb670047059c011c2a5004707dc011c2970047008c029c3d100a70f2c029c3d300a7014c05dc07b0177086405dc075017701a405dc0bb017b1e5c05ec05f017b06443de40bb823202ee5b480bb8f9602ee12380bb8aa602ee2a480bb96e202ee05d80bd901602f640a80bd80aa02f622680bd8f5602f65ad80bd8af202f61b380bd83f20f6a05dc7cb017702f405dc0d301771ef405dc33d0177111c0c84053819e014e5b480538022014e447805389a6014e5b38053854a014e388805380ee014e5ac80538932014e26b805383ee014e011805387a6014e1e5805397ba014e1e88053852e014e267805382ce014e38a80538e1e014e2a98053864a014e2a4805280af))))) (q (q (q (ReplayFast.packedGroup 6 0x84401416b90ee115a0aec16b02b9017608d805c8f7b1f2c3de43bd877a2da2371c6e316b115ae01f856a9107222c5ac486d91062d6240fc0c110d915ce2b98b5e86cb05241b24499903e1262309ca970c25033e0bd80ce83df07bc5b441f78e9607da2efc5df16ad22c619582ce915b1804456c11908c522ae18188ab8a920b3a229ca3108a5229651885788dab3b5c36aced90dab1b5476948a19f9a22867ef8772913f10a444fc42b15b522765af889d8f961eca42cc86f10e920165af88058f961eca2b5c04f0ad701342b5c56b16c91a36499849288071d74201c53f0807100c346c8050d1b2d6c346ce210d1b1c0c346c72d0d1b032c346c7510d1b0e54346c7570d1b0e64346c8590d1b3ac4346cdad0d1b3b14346c6c70d1b3b6c346cdff0d1b3bdc346ce0f0d1b1d94346c7270d1b1a34295489b849a2b82133cb5b04cf21a413348998f222266124878e912f2d5c44bc67b112f18642b548938b66224e5e785b884cf1f5c133488d96be22363e58438911719ec445c63f0df122260bb8b568d6b0d3c35ac6b516cd220e38888838ce21be237ec3e10dfb0f6c37ec6fd1107268428544a1809a12860cb84a18942072a440c175091521fe2cb887f8286089243ec655045521ee5af887b90d21eb243cca0b15b521d65b888758626116a439c079045520ee5ad883b849620ea06bc0d716b521c6215887188522b6a436c0c510db02fc436c66f101514c623d85318a622b7a03bc07715c91b5676886d58e421b52433c44b16e50bd617a8b5690cb280c5b4411d96b60476553811d823a0342431c43510c714ac431cf230c771d8c31dc4330c771b7c77642f596b20bd617a863a8a1f143c2a1486197821ed2224c44910c103460688b5a90c31104430c14110c3000c19e42a38bd20a8e18a82a384960a8a221c7430885187607d861c89272d9c249c8a90925217e5b4885f8f9a1bc242ec0590679216e212845c90b3365442cc1990b7d099e3d0826784ce1e8a42bc04d10af1094085485584860cea0afc16302bf057c234485381ce214e209810a90a3186c5b4484f809e042a175c2eb16b103b63ae80ed87de03b609a80ec8bd733fc2f5ccfd0bd504d667f8135826a33f2426cf730a5b14b47d5484b999a212e06e8cce9093100c402483b81ce0a72153ce49054d0d8e1b18b568f0f36943c3c7871b4514ae792852b8a5620ee3b8883a908b3aec422c8cf1d7120fe3ef8814907b0b5441847158e861c5633d880a869f1c541a7c34f16ad20ee7ba876c8e8f1d1c41dc74310771c1c0e346f7807e1bda41cc1210bd120de2698502906b3aec41ac8cb1d7120ce5ad88338fae1e8a20cc4d3083310645b4483185fa0d1a0a7c075029f2d5c0a7c73d029d20be310845e905b134c2fa482b87a22da2414c869105321bc414cb5b1053143c5b846a189921a823fec6f90ffb1ff42e4417d810605f2410c42508b91f4621287d180820442309c6ff0c2714e456d45458082184a185c31306170c2c3d644c796de131e2a284c7898e15523e6c93908b915965b785658aca15523c1cb6f0f0715143c1c4c90aa91a9e5b786a784ea1a9e17284c28d4710f4231461b87a211721d9c3b30d4d15863e685618fa2186a2a5c7cd0a971f443c144bd8fa212f21b8c6a306e30ecc1b844018d4610061d9856081eb1a8c07ac3b30801003e00780f4880b003c2a540cb8766032a1f7c3b307dd0e5e1d9839687331a8c1cc436187660d82010c02108091d761d9875c8ed31f443b4436f8d460dbe1d9836e8a571f4429545378f9a14da2dfc6a30b7d1db63e6876c8a5b1f3429647818fa21e023b8c7d10ee110863e8842087230ecc1c8c6a307210f961d983e58d460f92402c6a31ad5200e3518d6c805700ac6c347ff81f61ffe08c85888ffb06943fec26f06891fde18987f796e21fde43b87f796b611fa3faca970feb154c261445996b6116655384588fe708943f9c22d0fe7009c3f9c09116e5135e26b86668fe319c440842eb85d61fc606087968fdf25cc3f7caaf15bd17d62fa8b6e8fdb11ec3f6caa708d11fae47c87eb91e22dd224acb71092b2a9c3d3417d82fa12523f3c73b03091f8e33d87e38e7a205a3e9c0ff083d1b5e03d86d78c8a08921fecee907fb23fc77343f182de0fc60bc835487571b7c36b400f8056003e1fe800f9b16003e00783ab9ae60eae5de8d7480430ecc010c021075734641d5cd1707570eac1f846df9dfa1b7e36f8efe8fa33d1c3e8c42b1e911f367d087cd82923e7a015c02b0d473584351c17b1ac5003e6c2800e87e31d741f8434f869e1a8e3518b648e372a941a246e1864e18aa2fac4ed0a0517b60e785ed972e07422eccaa515b9014e12180528a7b154c300453b809a14ee212811481db3334076c0ed199d0f7e2a9858e86b33a941acc3591d4d0ee61ae8b72876f16441dbc0250f2d0d2e29d8ada866f14f419bc5d907bd074e253834a83430edc0d0cbd9077103962fa80e5834217ba029c2eb00a7014c072cb6901cb2dbc072c14901cb03940e9c33b03a70d1c0e9c30d03a7140c0e9c71b03a729dc0e9c60103a70044451414989ae2dba072c2eb01cb2604072c97d01cb2d94072c14901cb2d9c072ca3b01cb2894072ca3101cb2dbc072c5a301cb13ec072c60101cb1174072c46301cb154c072c3cb01cb0f4c072c2eb01cb) (ReplayFast.packedGroup 6 0x23fe13d88ff96d223fe3e588ff8c0223fe264860891fb0c3447ec87711fb057c23848fb8b3623ee5e688fb84e623ee13d88fb89f623ee3d688fb887223ee43d88fb90ee23ee12388fb863623ee16788fb91f623f62f688fd82be11c247bc61311ed217608d885d81f6217247dc88d16d123e61e188f9839e23e623d88f98dfe2b822cdc59b16d123ce30285ec8b3715b42cdc4ed0b372f342cdc4fd0b3709f42cdca970b37166c479cb6511e716ec479c58b11e7167c479c8ad11e7039c479c8f316b5166e2cd88f9866623e62b688f9979a23e613d88f984fa23e647c88fb91ea23ee00888fb809a23ee47d88fd8fee228a47dc7c711f71f2c47dc4b711f708b447dc1d111f7071c47dc083081923e627688f984f623e654b88f091ef01340e348f1885e23c65c988f195b623c630988f1940a071a2cdc56d0b3713b42cdcbcd0b3713f42cdc27d0b372a5c2cdc8f10b372da42cdc59b11ef167c47bc0e711ef2d6c47bc8f311ef2d9447bc42511eb013408448f3940623ce57088f3954e23ce5b885488b3704642cdc8ad0b370a5c2cd48f1979a23c600888f191da23c613a88f184e623c627e88f189f623c62a788f18aa223c65ad88f18c0a23c607382a091df0f3422e48ed914623b63d688ed848e0d1a475c42b08c523a6264847291b707fc1644885888a118a356c31b0599187e5538ade86370c6c30fc3130c3f2d6c30fc88516e1040e1e881039266040a2bec03f0211124e27e849384fa124e215849388c6124e31084938d5a124e00184938a92124e5e684938c3e124e249857d848615f230fcbcd0c01124e21584938292124e269849396ce124e42884938bfa124e342849388ea124e5b2849396ae124e4b784938956124a201c8db033d0cce1998403848e100e3fb83c6801f19ec007c03f16ad002e710800b8042002e6c0800b8056002e6cb800b9b6e002e368800b9c06002e70b800b8e66002e3a9800b801e002e3ba800b8e82002e3ac800b8016100e75984038eba100e29f84039092100e6be84039b26100e6d984038d92100e70084039c26100e39684038ea2100e3ab84039d62100e76584038eee100e0658403872a100e2df84038ce6100e36384039bfe100e70784038e4e100e3a7840386e6100e75784039d8e100e77084038ece100a287c4290a1d185e30b861f8c3e23a65ab88e9808a2d92473c46111cf1174473c41b0c4120e607c829a85bf092c16fc2df10730b3441cc05f1071137e47384df96de137e2a784df85ee137a473c17511cf1814473c04d03952396501880289bf2dbc26fc4c90c01068612381a182ea06863de81a18c0a06860cb81a1899211ca0c9cb7103271dbc0c9c38909bd05a65b3816982d2064e0c981a09007052440148dd90aa2d7a416c82d16dd13be2778b6e82e305c446ec25304fd1bd607c86f491b700242f948d9839223660e888d982e21a7a46bc60511af067c3d048d596de23560b388d59012235640388d59002235654b88d582ea235617b88d591aa235e2b588d7917a2d9a46ac8cb11ab2dbc46acacb11ab071c46ac1d111ab129446ac50511ab132446ac60511ab067c46acb5b11ab1a9c3d048d389561be2468c4a50c09233e4348b5a919b09d416747c58f8a2d6a465c2471197090c21c48c988e208ba463c1490a05047e167811f823e0b42462ced3118b1c8476848c387a21bc2460c1490a0522f65b788bd89a6140a45ac7cb16d1208621f882188762dca32bcb710caf2d6c32bc5b10caf121c32bc64909e715e413b446f848e11be3e5833a88d70134235c65716c90be62a4867882cf2a5c0b3c56502cf2dbc0b3c2f702cd09e645f8279819a09e605c827981ce09e6273810a82cf2a5c0b3cb6f02cf11bc0b3cb5f02cf0be40b3c50502cf22f40b3c16704f3208413cc8c104f3033413cc0b904f309e4235c3c708d722d4235c27508d72d94235cb5b08d71094235c04d08d714cc4294279952e09e6237827996be09e6282827982ce09e64008279900e09e6404827996de09e645e8279904209e64608279817209e6066827984f211ae447846b848e11ae269846b96ce11ae2b5846b838e11ae0e8846b8dfe11ae09d846b8c0a11ae0cf846b96b611ae3d0846b959211ae565846b954e11ae279846b96e211ae273846a91832a5c460c46f11832d7c460c2f911831414460cb6f11831a14460cb65118322d4460c24711832304461c4d316cd230628288c196de230640488c1900e230654b88c18ad6230626788c182ea230613f88c1838e23060e888c182b623060428354916b052445ac419116920860a4882196be2086269882196d220865b388218f96208650288218a2620861b28821926620864108b64917f042445fc113117f036c2734657809e195e01f86578cae17ba45ecb59117b030445ec797117b0af445ec17504fd0be65b782f98e220be65ac82f985f222f600884c29177181445dc56b03a10cb619684a28e3f00fc38fc6570e3d1bb6376859088df11bc45dcb6f11770bb442a48b991562dc2237c89508df22e4237cb6f08df0bb4237c50508df2da4237c46f11771bc445dc3651177106445dcb651177109422e48b996de22e617688b98292141245bc41916c922d65b4888b94061bc2401c4190de1109e2698b6685472f74213403d807a0a8a015c02b1b39115e0158d9a8043)) (q (ReplayFast.packedGroup 6 0x2f340cec4fd033b09f40cec19d0343017c0d0c10f03432d940d0c0e7034330340d0c45d03430d94456419d96d20676123819d825e0676276819d885e0676012819d96b606762cd819d979a0676139819d84f6067627e819d84fa067627d819d952e067602f819d821e0676084819d88ea06765b2819d81ce0676023819d96ae06763e0819d92ee06764b7819d800a0676297819d868a06765b8819d954606760ce81a1911e06860d082df85be0bd647c82f5859e0bd60f2860485bf039c16fc31505bf118c16fc85d05bf10ec16fc2c905bf078c35841a18cda06865b881a189fa068654b81a18fc2068640b81a18e02068657c81a1949a068631581a18892118a0cec42f033b13f40cec025033b2d6c0cec27d033b04bc0cec10f033b039c0cec52f033b2dc40cec247033b166c0cecbcd033b09cc0cec463033b21740cec83d033b179c0cec7ad0d5904be276812f885e04be5b4812f804a04be5ad812f979a04be27e812f84fa04be27d812f952e04be2c5812f825e06760ce81a196ca068601c81a185be06863e381a085bf1c4416fc43905bf090c1a3419d89da06765b4819d952e0676012819d96b606765e6819d84f6067627d82de825f13b4097cb69025f2a5c097c58b025f2d94097c025025f2d6c097cbcd025f09ec097c4fb025f04bc0ce42df8b160b7e5b2819c854707dc5ab419d8666067623f819d8f9606763e3819d8bda0676479819d832e23a2097c4ed025f2da4097ca97025f162c097cb65025f0094097cb5b025f166c097cbcd025f09cc097c27b025f13ec097c2a1025f0a74097c47b025f1704097cae1025f1e34097c6ff025f27b4097c605025f0024097c357025f04bc0cec1c7033b185c0cec045033b2d5c0cec675033b1c040cec585033b205c0cec2cf033b07e40cec5f9033b034c0cec07b02d104be012812f96b604be276812f96d204be54b812f8b1604be5b2812f8b3604be5e6812f84e604be13d812f89fa04be0d6812f848e04be4bd812f885604be4b9812f88ba04be1e5812f879a04be1e9812f96ce04be097819d91d6067616f819d833a0a8e23382a38a0e0a8e2c282f4825f2d64097c711025f19c4097c3db025f160c097c669059901c629780e6804b2da4012c02500e32d94038c59b00e313b4038cbcd00e309cc038c4fd00e309f4038ca9700e3162c038ca0300e316ec038c10f00e32b84038c47b00e32a9c038cb7100e301c4097c12f05471eb4151c8ed060504be5b8812f90d204be189812f90ea04be42e82cc80e309f4038c4fd00e32f34038ca9700e313b4038c02500e32d94038c5bb00e3162c038c10f00e31654038ca0300e32b84038caa700e32dc4038c59b00e309cc038c46300e32174038c49300e3223c038c86900e31fdc16640398f2e00e642e8462804b166c012cbcd004b09f4012c025007300e4038c68500e30c94038c1ff0c0101960a4860080bf10bc47a4053940a2b8201cc59b00732f3401cc273007300e4029c24700a704bc029c24700a7090c1e3403996d200e601280398b3600e62768039979a00e6139803984f600e613e803989f600e654b803980ca00e6388803996b200e602f8039876e00e60388039825e00e61e380398072014e22e805380a60a8e50288c2825f21a4097c7f7059d00e62f6803996d200e61a38039852e00e622e8039812600e6040803980a600e61e5803987a600e61e8803996e600e6378803980720672038c02500e32a5c038c4ed00e30194038c71100e309f4038cbcd00e32d64038c7970c71017e5ac805f952e017e3e5805f8f8e017e2f6805f845a017e117805f8992017e14b805f8f2e017e1db805f80be01c6038812f832204be1e5812f889604be22e812f96e204be215861e80cb09ec032c27d00c900962cd802589da00965e6802584e6009613d802584fa009654b8025825e00963f680258666009601282a396d2019647888f4804b2da4012c4ed004b23ec012c27b004b09cc012cbcd004b166c012c12f004b1fb4012c30d004b228c012c333004b0a8c012c4fb004b2a5c012c7cb004b1f1c012c7ef004b23dc012c22d004b08bc012c42b004b25ec012c4c9004b01ec012c065004b118c012c45d004b0204012c3cb004b0f4c012c191004b009420bc069082f105c16447ed859e1fb643488ec85470a8c3f6c2cf0fdb21a43f6c8a30fdb091c3f6c8b50bd90a8e19982a3861a0a8e2f682a391460a8e3e58b68825f09ec097c4fb025f1fb4097c17d025f04bc151c247054717b4151c7cb16d104be451812f91f604be5e6812f861a04be43b812f8b3604be434812f84e604be166812f8fda04be13e812f825e0a8e21288f4825f2dc4097c4fb025f05f4097c297025f09ec097c4fd025f2a5c097c445025f1884097c60d025f04bc151cb59054719c4151c58305472d9c151c3cd05471174151cb6905470a8c47ec04d09e91fb647d87ed8b361fb627687ed979a1fb613987ed84f61fb627e87ed84fa1fb654b87ed91fa1fb647f87ed91461fb618687ed90ee1fb643487ed859a1fb65b887ed8fda240623489018b66240656f890181f2240642e89018c42240621589018c1a24062ab8901825e24065ac89018ce224062c1890191de2d9a47fc24711ff17b447fc7cb16d123f627d88fd979a23f62cd88fd91f623f647e88ff914623fe12388ff8106) (ReplayFast.packedGroup 6 0x245e48b83f492330fd448cc5bf122f196c1f643fb8f020fee29f83fb87f6245e68c89158d9a032a3b1c7631169244e1ca85be8a1b2dc4286c5490a191c3e387890a8327064c5b4491182a200523a4cfe10e910226165808981120b32486c8f9121b0f9c486c4d50d550b9e173850092170ffc485cedd12171b54484cef712110c861908b729213000435a49078106241e04282ce920b1d7c47a48678eae23a241ecb65107b3b4441ec6b3107b3b6c41e4561889e219a20ec561083b0ffc20ec8c5083b3b7420e49018d8e23e247dc75711f70dcc47dc8e911f5099e0cf826691ff1d3c47ec37311ed23ee47b83e0909319cc424c6c7109323e4424ce0f10931c9c424c40910931d5c424c8e910930f84424c8f710930dcc203c40710930fb4424c4d50cb71aac1f1446788ce196e17d8b6e8b831bfc37842b7856e1706169889884a329cc128c2510b83098c3d3434f848e0d3e0bb822e83c30d3c0f0438d869e196a005c5c100170e34005cd4100170d3c00546d5869e1b523c0cd41109115861a785618b8215821b8c38d06e335041b8c34f06e103d66a080f486c335041b043959a820e523adc34f0eb51da62e0876886df0e341b7cd4106dd0ffe1a783fe8eeb17043c04391871a0e466a083908e9b0d3c3a643e59a820f961c683e487c70e341f14405880a1dd61c687748da70e34369c4050da523e61c68dfe91ef0d3c75748f58b823c82015c02b1b6900860108d8291e300ac6db48ed871a3802475c38d1c0523a61a78eb091870d3c75948b58b823c8a44bc5c11e4921ce0108d80906f2a5c41bc4ed1025064e7d88192906b3b6c41acec1083b3bdc41b4353883a0d4a343c8350d0d0fde54b84c286a70d4c1fb46eb82ee071a2a5c4c30a97050c300402380462d7a295c0b90dd50f862e083e19d960f8676383e19dc20f8677a83e18eca0f8600083e18a560f862a583e19e460f8646283e090c705d4239484d8926158a13bc2770689173e51985ce88031014200c021080300ac200c34f08033504200c38d080336d4200c6d10803380c200ce1708031d74200c53f08032124200cd830803365c200cdb108031b24200ce010803384c200c73708031d4c200c75908033acc200cd7d0803364c200cdad08031b1c200cdff0803383c200c72f08031d44200c75708033ac4200c67508031dd4200c75508031d6c200c77b08032d5c200c0cb08030e54200c5bf08031aac200c3e308031ae4200c74f08030dcc200ceaf08033b1c200cedb08033bdc200c00108031ad4200ced708033b04200c3ff08031acc200c3f508030cdc200483d9d8220de76b86b58b821ad6779886288af032c2f544058056101626a840480570084015c02b08af360422bc4570d6b06645ad44578042115e01584579b02115e22b83598d22362a1a7c6b5069f2d941a7c34f06b30d645b344059b6a10123fbc7450fdb2a4c405477d8c420a5a382c1c70e0b05cc34f450196de14021e4c3c90e0b0f3c5b9407792fa01da0c2c17b030b21cc0c2c079030b2efc0c240219a8200820f0c5c103c33b4c0f0cecb03c33b7c0f0cb6503c30e340f0ce0703c31df40f0c54b03c33abc0f0cef503c30dcc0f0c76503c31d3c0f0c52b03c31c9c0f0cf2303c3383c0f0c76303c337fc0f0cef103c31b1c0f0cedb03c336b40f0cec503c336940f0cda303c309540f0465b8b82196e1c6865b9c0e196e6d6865b87d2196e700865b9c26196e396865b8ea2196e3ab865b9d62196e2a5865b9d5e196e1b9865b8e9e196e355865b8e4e196e1f3870486b3196c1acc35916ad0d361a68b568e631f6c408472187fa0d5a38bc3350e2f0cbc33246fd96ae1bf639e88968d5b13546d646759d9619d676f86759dc219d676886758e423b12334ce130e5918e63b88639884218e67ba884c8a1b143422d461f8a5a187e3a4861f8706187e35f8fe08c2f20dc5b7460391521e6a2fcc5f916dd136e26d8b7086c722cc1b145f9896e17e6264858e8b833c7c2e0c82b1e3902b62d680ac8b371bfc2cdc4a915b5165e059859781ce042a2a3c02504fd0c4e073831390ba0c4a213c63f084d01b65ac806d818a01b2097cb59025f1be4097c12f0b05137e0ad84df844a137e09d85968927280c249c04d16c910be123842f8f8e0cea20bc24311010f8676083e18ec60f8676e8ef087a30f4422e43258f8e228a189c551059900961898025804a0c961218b5e86270094189cbcd06750bd639882f58e7e0bd65b482f58af20b7e50281ee84fb132413ec54f0c0109ee5ac827b84ce1bf20f0c1e106a909ce2088884807300e4087405980b20b320d0c04116c906762a38600825f269c1f0404b96b6012e30283c2804b13b4012ca97004b012c012cadb004b0094097ca0516d1017e5028b68804b2a5c012c4ed004b012c012cadb004b009402fcb6500bf280c5b4402580960096012805f96b6017e309805f89f6137a025c12f009713b4025c42f00972da4025c02500972d6c025c59b00972f34025c273009709ec025c4fd009709f4025ca9700970674025c7cb00971704025ca050097017c025c10f00970424025cb650097039c025c0e10097037c025c1a100970ccc025c71700971174025c4630097144c025c04b05bf0d9416fc43b05bf180c3f941a1836a0f0a0cec12f033b10bc0cecb69033b00940cecb5b033b))) (q (q (ReplayFast.packedGroup 6 0x11ca49ac3f3126b1f5c40bc167102d248654b8921804a202a17cc55305f1242654b8909804a1dba46dc1e3045d222e5b7888b89d2140a34dc69b07791efe01288108977090c25d45378dfe1efa25ec9331115095640e8ae0829b236c0a6414b9f62052e7b8814b96ca052e769814b84aa052e76d814b9d82052e778814b9dae052e3b1814b9dda052e482814b897a052e7ba814b8a6e052e0c9814b8702052e294814b8ee6052e210814a91f3282440145f382f617ce0ba880a81830314060c0c1101515de0cf8577800e17ca28ac0c50a2b03042bb414f80ea053e28a814e8c0710ac301c96f0c072144301c57d0c0523de414846891eb19dc5ad48f190ba043a1dcc44f077123b64918b7089bf137c0e3442d885a23b6241848c91931f64464c739102921ae3e1886b90d60f1a171c2e3119123ae0bd88eb82ea2052474c5890ced238e06288e388ce238e5ff88e38afa2d5a46fc6ff11bf20ac37846618a92164a2e8c5d116ad0e3e058838e8ba3174433046958af21a52461cf6311871fa47b246c98d92230e77888c39eea230e3b18770824324cc35e4093812622d2034c2e300d301a4090c12102a522d623188b588ba22d604b88b581022dca0fcc93303f3034c0fcc1f9074920d64058835902e20d6060883582ea20d612b827e883b0b1420e40d581aa20d2091c123116b16242c841238246053224dc49b16b518c621c863182ce18c244bc7690f21137e26f81d0901b1cf427743a796ae0e9e46f83a791c60e9e4f783a786ae0e9e38083a7901a0e9e0fc83a6912705ec449c73d038d21e612386f08f271e4c5b24859905221623b4c3110ed121ce21487cc8dd31644374c8b10dd31ba44084835821a04423f5c24710bd1e063eb878190f61e0640887818dd215323bac04d02111dbe3eb88108edb2abc3b6c7db0689180e3018b5684c707541314769865e1c02131c2630689137e0d784de8c3f12dc3df4437877a2dc20a5cf730c3d00be034802f845e00be017814a8327064c21b416582ca10da3b3c76f086d1d965b48765926a1d963e786f08ebf18fc2c840e581ca1e6a391c87916c90dbe1b8836f86de1c8e76c87239de60eaa370cdb107d51b566be802087571c8c1d543ff89920ffe2a7859286c30d841ffc91707fd043607d810d821a21d2363c493038d02ee01f80ba88670ffc36a43218d8e0c86234832181020c82218c7cb08710eae21983ab8dc20eae7ba83ab897a0eae48283ab875610c23acc303068d14de3b485368dc31da43b646c98eea1db2218c43111e90fae47883ea805700ac36446d191e21b22010c0211b3116fe0108d96873321cc6cb4395872a0e621b0c3610b7d10d621a8896886710cc45a437d86fa230a1bac37511d10fae1f588ea8d931b4447543e987d223b201ec6c911d900ce019803c8d371a6c5b4407d80fa2d62335c6e116e113463e384d0869f1f1c1a7419d833a2dba036c66b00d909f613e8b6e86830d045af455b82f6156a3abc82b127512ce54b84b287af20ac1eb470592422d6a173c2e716dd1b1e4498b708d3727e434dca310de11a6624986998c0a13d227dcb6f09f713ec34cc4cf097d0dde5b283779da60dde1bb883488933d8c224c4491ec919d676f86758cea3b4a1f3c3e711f101f603e8590865b2dc4196caa7065b0cb424a45d996ce176677e85d987fa1762345c765112d1a263ac88c28c932d9c324c6890c931a2c324c6490d331fac34cc2690c6511462bc84508c773b5c48445dd8bba2d5a1d1c3a307c106060b981818e0a060634f81808a232d6c288c6050a2314441aa45578dfe071a05ac63b016b013405ac557016b02d442940c38186039a000c7670003000434cc6df1de90e865b383a19dfe0e82343c2c50d0d19763f283448c77028c31dc0a50c77030c32e45db8bb62d5a31ccb690c7315e42e545d987fe176636a85d99dba176677985d99dda176631d85d98ebe176645a85d991ea18e2266c4cd16bd14fe39a883e86e725cc2ec430780560c1e368830791d60c1e70b8307880a0c1e3998307882a0c1e3a6830790e60c1e3ae83078a7e0c1e3c083079afa0c1e6cc83079b620c1e364830791da0c1e70983078e5a0c1e3a883078eae0c1e47483079d960c1e3bb83079b260c1e6d683078d8e0c1e47c83079c1e0c1e39383078e9e0c1e1b9830791ee0c1e763830787c20c1e770830792160c1e1fa830787da0c1e1f183078d560c1e2df8307872a0c1e0658307999a0c1e66783078d320c1e34d83069233032c48c4887809e221e30c838e8dc32bdc370438d9dd20e3228fc51f110d1e6629f87808f271e643c9cbf90f250e861d083e081772d5c05dc04d0177013c05dc493017702ec5b2493183ae08f2497cdad125f240470746b580ea16aa343c6b50d0f1a1c1a2492d80ea24aa3b0c54f0ec124ae0bb892b807e24ae375892b89be0742375c03f0dd5134603a834e83f70bec0fd41cb8392072e5dc81ca89971344265c4cb0c0924a60e48929838e24a60bc8604924b127c492c4a5124b0fc446442d985b2123a200ced108032d94200cce70803362c200c7030803066420045578aae249606d865c92472d7c491c8770f59248614c892197960a6a48fc035123f06540e4491d8a9e1302336caa70f81180e5b386038cda180a48dc62312370cac4094919872a24620c8c191039d) (ReplayFast.packedGroup 6 0x48e0a1812389a6048e264812396d2048e5b381238886048e09181458c0a05164288145839605160278145809a051601f81458926051605d814596ca05165ab814590f205163d5814592de0516454814583ee05160e78145949a05160bd81458432051607281458c7e05162c88145818a05160fc846c80fb0bec03ec07d0c0103be23d8ae080fb2da403ec2fb00fb00bc03ecb7100fb017403eca9700fb2dbc03ec02500fb048c03ec46300fb117403ec09700fb22b403ec14500fb2d6c03ec54f00fb064403ec24700fb1ad403ec92900fb2d5c03ec04700fb03bc03ec92100fb204c03ec1a300fb030403ec46700fb003c03ec68300fb0cac03ec3b700fb01f40abc10f02af1e5c0abc03902af05040abcb6702af037c0abc6b102af0acc0abc2c102af13e40abc1f702af17a40abc15d053d03be5ad80ef96de03be2a780ef925203be02680ef808e03be48f80ef8aa603be0bd80ef82ae03be07781bb845a06ee38e81bb8bf606ee15c81bb83ae06ee5b381bb8c3a06ee35881bb854a06ee2c4810e83232d6c0c8c05d03230bec0c8c02f03232dc40c8ca9703232dbc0c8c0250323048c0c8c463032311740c8c097032320ac0c8c8ad032310e40c8c3c7032311fc0c8c01103231bdc0c8c94103232d5c0c8c0470323124c0c8c191037724840ddc1a3037703040ddc91b0377003c0ddc68303770edc0ddc07d0377043c0ddc61d0377123c0ddc797037705040ddcb670377037c0ddc6b1037713e40ddc2c1037707dc0ddc5e903770a7c0ddc23f02bb057411e41918dee06465ab81918e7206463a581918af212220abcb7102af05ec0abc73902af1d2c0abc22d02af073c0abc22502af15e40abc02702af063c0abc7e90c55051602e8145952e0516091814585f60516300814588c605165b48145952e051628a814596de0516012814585f605164468145802205162be8145928205165ab8145838205160dd81458aba0516116814585821e5a091c42902471094091cb65024716ec5b4409f85821792044c42b011310a4044c4250e45017617d805d811201760a2805d96de0176264805d96b60176267805d8c0a0176269805d96ce01765b4805d82920176261805d88c60176221805d90a201760e5805d81760176027805d809a017601f805d892601765b2805d96ae01763f5805d915201764b7805d839e01760bd805d84320176072805d8c7e0176091805d8bca017604f805d81f20176159805d857a01720a2c2fb0a0504de160815281132d6c044cb6f011310ac044c42501132d94044c089026f052409bc4d3026f132409bc419026f2da409bcb67026f144c09bca03026f239409bc247026f1c7c0a3408985f6140a017c191005f1bfc017c02f01130834044c613011310ac044c45d011320ac044c2e701130524044c70b16d100be5b7802f84e600be0c8802f8dd200be309802f885600be351802f8b1200be54b802f804a00be17d802f8a7200be09f802f88ba00be37f802f95c200be126802f88c600be04b802f85ce00be2b6802f805e02263c0808980d202264158089829202263d58089967e02263788089848e02264a28089889e022623d80898b8e022604481378bf604de18e81378f5a04de35b8137821204de3268137808e2dca044c4690113136c044c15701130984044c089026f0b8c09bc1450a9900be37f802f95c200be415802f829200be3d5802f861e00be59f802f8de200be123802f928a00be5ad802f86be00be560802f925a00be272802f96ae00be5b7802f899200be302802f8dfe00be570802f905600be0a4802f8f5600be187802f967e00be5b4802f8de200be3e1802f848e00be269802f96ce00be23d802f8b8e00be3de802f8a4600be5b2802f809e00be023802f806a00be454802f87ae00be3c8802f87ba00be107802f896200be257802f826e00be0ab802f89b600be190802f94ce00be185802f805e1c1e19783928dd32dbc374c2fb0dd3130c2a44443928a110e3e5844391f2110e27b861a822b2a5c08ac81f022b2dbc08ac025022b13ac08ac8e9022b039c08ac443022b1c1c08a420d96de083617d820d898615220c8cb6f032309cc0c8c2fb0323238c0c8c463032311740c8c6a30323025c0c8c44f032320ac0c8c5890323250c0c8ca97032300940c8c75f03231e040c8c501032309f40c8c549032325140c8cb6f0323133c0c8c069032308340c8c5c70323071c0c8c0470321171e10c85c6841b232c106c1f5041b0834374c3330dd11e0617d87808ebf2dbc3afc2730ebf238c3afc6a30ebf16243afc45d0ebf20ac3afc2fb0ebf2d6c3afc2e70ebf05243afc4c90ebf134c3afc4cf0ebf25143afcb690ebf2d9c3afc6050ebf072c3afc04f0ebf01343afc03f0ebf02ec3afc4930ebf2d943afcb570ebf1fac3afc96f0ebf22a43afc1cf0ebf05ec3afc2190ebf1d7c07249458292144a4a1cb6f12870bec4a1c4c30a91238e17d88e38852238e21288e396ca238e47189438986250e54b89438b762da2471cb6f0a910bee17d8b6e829f03140a746ed80f61bb224eca97093b2dbc24ec909093b238c24e448f8b12123a4a0c10b12831ffc084493f96de24fe00886009277127c49dc4a5126d072654a8ae4828f071c0a3c1c9028f051c30249398952072a13bcb7104ef1f6413bc7db04ef15e413b493787e2)) (q (ReplayFast.packedGroup 6 0x1d3c0e0c8fd03833b1c0e0c02b0383385c0e0c73303831d4c0e0c689038310140e0c75503831d340e0cecb03831ddc0e0c0b5038300040e0c3770383242c0e0c5eb123106fe7b883aa837b28ec25e41bb8e9e06ee20381bb9c9206ee48a891283530b740d4c4710d25068e0d485c883371cec3a34191858e06462f981918486064604081838c9a1fca0bec5fb02fb18840becb7102fb21dc0bec62302fb21bc0bec61d02fb066c166415d849e1ff20abc60502af05f40abc18308d1053e2768b6e828b0a6c0a2c1ad0215050e5b48143874a050e4fd87aa82772d6409dc63f06b504de03d822a824723c423141158bf623da072c0d9021d030e1e480bf889e118a04fc45f013f113c04f40b59d9619d204fc3c9013f2dcc04fc44b08bd01f616e886280eb1a345b3406d8af201b653985d480c72dc4031c7ef00c72a9c031c6f300c71abc031c78d00c725ec031c06300db01b403acb5f00eb01b403ac33f00eb19c403acb7100eb1abc03ac97b00eb2a9c03ac78d00eb1fbc03ac83100eb0c3403ac27700eb1e8403ac48100eb203c03ac1db09e501b65b8806d8d5e01b64bd806d954e01b63c6806d8fde01b643b806d84ee1fc2031cb5900c7018c034c01116bd018e5b88063954e018e4188063868e018e19d8063909a018e2fd806384ee195a02ec921106900e60a08462805f1814017c3f10a4500465b4801180720046017801196e200463e3801189b200465ad8011802201765b7805d8f8e0176267805d8422017610e805d89920176472805d8c0a01765b2805d888617b2008c039002300bc008cb7100231f1c008c4d900230f1c008c57300230bec008cb5b002317ec008cb6f0023140c008c60100231414008c01100bb154402ec81f00bb02d402ec06900bb22fc02ecb6500bb011c02ec03f00bb124c02ecb5700bb227c02ec74300bb117402ec46300bb043c02ec91b00bb025c02ec06300bb03ec02ec29f00bb045402ec47b0f8100e65b4803996de00e601c805d89a601765b3805d805e01765b8805d80ba01b617d806d924601b6266806d848e01b63e5806d80da01d603a807d83ee01f603e809f96e2027e43b809f954e027e5b7809f8986027e54b809f804a027e490809f8182027e409809f8d06027e33d809f8e32027e3ec809f84ee027e0a1809f8af2027e231809f936a125203ecb6f00fb134c03ecb6700fb2dc403ec14900fb091c03ec7cb00fb01d403ec1f700fb05ec03ec73900fb15e403ec12100fb2d9403ec04d00fb109403ec14900fb214403ec7ab00fb1bfc0e34075925a2d5a036c7cb00db091c036cb6f00db134c036cb6700db1324036c4cf00db2dc4036c87700db2a9c036c55300db1694036c4a300db2934036ca5500db29cc036c55100db01d4036cb5700db07dc036c70100db15e4036c7d900db235c036c06d00fb030403ec5c7013d01b652a806d949a01b6380806d952a01b60b3806d870a01b6036807d8cf601f60a0807d8286118a03ac0bf00eb01d403ec13709a100e6017803996e200e602e803985f600e64918039899a00e6300803996de00e62a98039802200e65b880398b4a00e652a80398d6a00e65ab8039949a00e6380803994e600e65b780398a0600e62828039924200e61018039818200e644f80398cf600e624b803880bb030c02ecb6f00bb048c02ecb6900bb132402ec05d00fb2d6c03ec02f00fb2dc403ec2fb00fb01f4072c24701cb0ccc072c8e501cb0f1c072cb6501cb21bc072c1dd081901f603e80e58186039602e80e5824603965b780e58992039626980e58292039617d80e5925a03965ab80e481ef1ce407bc58501ef059c41f40e596ce03965b480e583ee039637f80e5805e03965b880e585f603965b780e58986039654b80e58c26039629c80e5913e039657080e5875e039630d80e58f56039652680e58af2039659e80e58e0203961b380e58f5a039649080e58182039620680e58d6e039637680e58c062d92061cb6f0187048c061cb69018701f4061cb5b01870174061c02f01872dc4061c2fb01871544061c0c301cb091c072c8cb01cb2394072c01101cb02d45b240c396de030e2a880c38276030e5ad80c38992030e30280c389a6030e5b380c396d2030e37f80c3925a030e5ab80c3813e030e0dc80c387e2030e22680c382b2030e15280c38e0a030e06180e581ee22fa04fcb57013f134c04fcb67013f2da404fc149013f17b404fc1d1013f2d9404fc04f013f106404fc8a9013f048404fc899013f1e3c04fca4d013f295404fc701013f039404fc07b013f18fc04fc09f045d048e17d81238c02048a0a1c41b02871044247412380fa048e02e812385f6048a061c1090187030c085412396de048e2a7812396b6048e37f81238a06048e28281238a72048e09f8123913e048e57081238c0a048e231812388ba048e23d8123812e048e38281238ffe048e06f812381c2048e03481238246050e08481438022050e1bc814391960742091c047024706fc091c1b902472dcc091c1d7045901f65b7807d80fa048e5b4844280fb017403ec1bd00fb070c03ec2fb00fb089403ec60100fb071403ecb5b00fb2da403ec2fb00fb2dbc03ec88d00fb004403ec55100fb02d403ec8bf00fb053c5b2405d96b60176017805d96e2017617d805d96de017602e807d952e01f603e81238292) (q (ReplayFast.packedGroup 6 0x2d621a9c3530ef9119e338846788ce2d62029caa700a5016e03388da80b3016c02c43f38cf60fca25dc5bb09ed12c63e38b6884cf1814133449b8f3e126e24d84b18f4a12c63ee84b18bf62332008cb6f00230bcc00844af885212be275812287230fd41c8c391095f1b3472441a39342068e5ab81a38956068e31781a2891f1804247cbcd0aa912064b7848189221206285873088f31bdc33740d181a22dc2236cb5908db19144694469954a11a64b78adc88c30a04230c2890945113e384880a88972d7c225c2f10971112630281d085c32dbc170c02505c1046608c8462888f109c223c07b088f18f4112443d884a13821d1cb6707473bfc1d1440796be101e2fd84068823009470344078f66101e5af84078f8e2da21fdccff07f7142467e439b831e0e6e265839b8c0a0e6e2e6839b87760e6e1cd865487bb0e1c1c043d192ee189a1e7c0df02150ee6308860a876f0fbc1dbc799076f35f41dbcd93076f36b426a438d88120e36393838d89aa24ba1c3cec9070f3b041c3cedf0c750dde1cc837787de0dde3cc83779afa0dde6c983779b660dde1f583779c2e0dde399837787d20dde70983778e5a0dde20583778d120dde48083779c1e0dde393837788120dde0dd88fa86df011c1b7c24506df01cc1b7c3cf014106fe5ad81bf862e06fe06f82a080570e64015c3ef00571e64015cd7d0057364c015cdb300570fac015ce1700571ccc015cdad00570fa4015ce1300571cb4015c40b00571a24015c9010057383c015c72700571024015c867005702d4015cec700570c8c015cef700571a2c015c40500571054015c74d00571dec015c00100571774015c02b037f33f40dfc391037f0dc40dfc433037f3bcc0df435f8b5a19da1adcb6706b70f341adc3490b990cfe5df822a86473b74191cedb06472314760432185ca1e22185c2e50ec10bee03c85aa85cf14a4173c44916e10b8e28182e397a61552170cb6f05c30bdc30b42c78bf60b1e06682c78a560b1e2a88650858312a4160cb6505832da4160c4290f990a9e25482a796ca0a9e5b482a794760a9e49985c0843f013410fcb65043f00fc10fcb57043f22a410fc00f043f15ac10fc04f043f2dbc10fc025043f0bdc10fc8bd043f140c10fc149043f106410fc331043f1af410fcb69043f1da410fc4930f2106de2d18068815b2dbc056c503015b0bc4056cb6f015b02b40dbc503036f15540dbc2a7036f0b040dbcb57036f01340dbc743036f19ec0dbc04f036f15ac0dbc703036f06640dbc529036f0bdc0dbcb57036f2d940dbc63d036f1d0c0dbc67b036f17bc0dbc8af036f22cc0dbced1036f39fc0dbc787036f1b340dbc75d036f00440dbcd17036f1e640dbc6d5036f1b840dbc6d3036f381c0dbce17036f1d540dbc74d036f1d0c0dbc67b036f0fcc0dbce21036f1ccc0dbc753036f1a240dbc77b036f20540dbc7e1036f14fc0dbc80b036f36c40dbcd7d036f3bfc0dbcb65036f18f40dbcb69036f3ec40dbc493036f1f1c0dbc38b036f141c0dbc631036f14640dbc3c7036f339c0dbc7b5036f05940dbc843036f3dc40dbc0cb036f087c0dbc5cf036f1bec0dbc913036f17340dbcd95036f20ac0dbc1b7058f0c44163c323058f1e4c163c77f058f2b5c163c491058f362c163c8a1058f09b4163c38d070102b616080ad96ae02b63a180ad8cf602b631e80ad8f0e02b636680ad8eba02b628e80ad8e0602b60cc80ad8a5202b616380ad85c202b638880ad81ee02b649a80ad9cfe02b600880ad99ce02b645f80ad84f202b67b880ad9c4202b668b80ad87f602b606580ad9c0e02b63fb80ad902a02b640580ad8daa02b66be80ad922602b620280ad8fc202b637080ad9b6202b66ca80ad9c2e02b66d680ad8e6602b61f480ad882a02b670980ad8e9a02b639680ad881602b634480ad85ce02b628180ad96d202b616e80ad8aaa02b613980ad8f8e02b61c580ad85c602b65b280ad9da202b615380ad8c6202b628c80ad878e02b677f80ad940602b63bd80ad8ea202b63da80ad82ca02b62fd80ad908602b643380ad8b9e02b637d80ad816a02b642280ad815a0bee00082fb9d8a0bee76d82fb9dee0bee34582fb9f620bee0db82fb86220bee3c982fb95ae0bee24882fb91420bee13682fb87020bee77486c885cf202c173cb6705cf2da4171c7c705c728ec171c6310f690b8625d82e185e22dba16ec42505bb0f3422e40ad905602b61e880ad88c202b62cc80ac858f2dbc163c503058f0bc4163c44708710b065b782c18a3a0b0601f82c18bee0b0628182c18e220b065b482c185e215ca15ec63f11110ae63a18814847b10f41c3422785ca24da108ce490423135448b420f88960ee2106c4e7105d081e5b38207879a089a0fccb6f03f3134c25f402b87de00ae3cc802b8b7e00ae6d8802b807a00ae709802b8e5a00ae3a8802b90ce00ae6be802b9b2600ae6d6802b920200ae707802b8e4e00ae3a7802b91fa00ae763802b9db600ae01581f99c2e07e639981f98ea607e634481f9880a07e63a081f98e9a07e676581f98eee07e605a81f9800207e62ee81f98d8a07e667f836e83bb081c0eec30f0a3d07165b781c585c211e20e0c3ef03831e640e0c5bf038336c40e0c03d0383384c0e0c72d03831d440e0c867038335f40e0cd93038336b40e0c9010383383c0e0c7270383) (ReplayFast.packedGroup 6 0x48e2e6812280db24b4036cb5700db2dc4036c17b00db1d2c036c54d00db08bc036c57900db2d94036c14300db0a2c32c404382a6010e009804385e6010e30e8043861a010e181804385fa010e5ad80438076010e123804388de010e496804396ae010e21480438072010e0a4804383f6010e5b380438af6010e5b8804380da010e26180438aea010e021814d8ca20536111814d865605363ec814d82f605363a5814d829a0aa62a682a98af20aa65b282a982860aa6198828b954e1c5a036c14900db10a4036c1fb00db2d9c036c57b00db0abc036c2ab00db15b4036c06d05170864145c28b05530304154c27f04450a2e39c828b8e960a2e2f2828b959e015a111c0c10447113c3cb41538026054e17981538c3a054e18681538606054e17e815396b6054e01d8153848e054e19d815388de054e496815396ae054e21481538072054e0a4815383f6054e5b381538af6054e5b88153952e054e56a81538986054e3d581538566054e52a8153949a054e380815382a6088e111828b8e120e12111ca5504472934111c70104471e5c111c0c50709054e46a82ea80db054c036c483045d00e65b88039848e00e628180398c0200e654b80398ca200e62a98039855e00e655380398fb200e63ed8039845a00e625180398cca00e601c806d82f601b201dc4290077004c01dc61d00770bcc01dc243007700ec111cb6703f7134c0fdc1fb04470abc300403b8076088e30e82238606088e5b8822385fa088e5ad8223861a088e17982238af6088e55382238d36088e51882238bca019207cc6ff01f3170407cc8a503dd00ee009803b85e600ee154803b856200ee01d80f98cfa03e638080f996ae0396121892c8077187401dc2fd00772d6c01dc7d900770d9c01dc2b100770a5401dc30300772dc401dc30d0077116401dcaa700771f1401dc03b01cb072c072c0e501f3013407ccb6501f3149c07cc8e5036d03965ad80e58fb2039641b854280770bcc01dc27d0d3d004e177801385e6004e21780138c3a004e181801396e2004e18680138852004e231801388ba004e41580138de2004e37f8013802600ee299803b898600ee2a1803b93f200ee249803b940600ee07c803b8bc200ee4a0803b96ca00ee2c4803b8a7600ee145803b97620472009c4290027118c009c0130077046c01dc2f3007722b401dc2ef007710bc01dc45d007720ac01dc6f100772b5401dc2230077207c0a9401389da004e27580138852004e177801385e6004e21780138c3a004e22e80139056004e378801395aa004e2318013812e004e040801385fe004e23c8013802600ee07d803b8926042a009c60d00271624009c03b00270cf4009c15300271c54009c0e50027004c5ab44798c3a11e6177847985e611e6181847996e211e62338479885211e6217847988ba11e641584798de211e656a863885df0bbc23cc2f308f3052423cc8c108f32a5c23cc61d08f30c3423cc32508f3207c23cc93f08f312bc23cc42908f31e5c23cc4790cdf1c24277466383ca1892103cb67040f134c103465792562d5a31ccb690c73009431cc9210c73134431cc7450c7318e432bc5790caf2d9432bc64b0cc5195635683e880af015c5b442ef85de2d7a328c8370ca32ffc2f745198a322d7a327c48b16c90bb617684b88c7b00f431ec3e90c7b36f431ec7871b590f767d883dd96d20f7615483dd908a0f761c583dc8a2b1454297463b8f8218ee570863b96ca18ee37f863b940a2202318c079125518be38a8b56867f0cfc112415b96de056e2a4858e827f071c09fc15b03a101f60ba807d848e01f6258807d838e01f60e8807d827e01f60ad807d831201f603e862f8d422dba313cd930c4f3654313cd8b0c4f1a44489461d85e60d1a30dc17b0c3707f430dc8b110290e5e052839781560e5e05c867687230e5c1c8c91307231aac1c8c3e307230fb41c843f382f60fce0bb83f382ea0fce1f98b568c27090c245434784860d1a308cb5f0c23090c308c2f10685182e44d8ada8c0712442ca45f38dc617ce2c3881082bf18140afcb5b02bf17ec0afc27502bf21dc0afc90702bd058e0b185428bdf2a5c3df41bd837a2da22f5c243068d0d2e54b834a8b47168c4a245e58aa61a922eac42511dd1736233880a8b8f016419e458d8b1a2dba0afc60502bf0d540afcb5b02bf09d40af45ad915a039a2d1c82b08b90ef60a483bc869710ac1a5459196be164625884d8877f2a4c1df458586ae161638087ec8b03091c2c0c24309fd15ee499857b89ee21422b9c817102906962d881a5834a15ce2488adc86473b1c191454d8486123224ec2430b010bbe17788548087053c24e4033808600ca28cc4b10a0d138e28c8b5e824b085409243a796d20e9e5b883a794be138a1bbc3b706ed030e4fd83a6813f030c04f42d9940a1eba036ca7100d9077659e81dc85ab0b543ac403b85b22d62019c03b006514fe214864e847b08f45b8411590de0452298c57b16dd0b8e1718b6e824304845b445198962146228fc86b16bd0ffe17283fe8a3b10ac4c1448f891e2dba28ac42b0a61049610b812489ff13fc5af448b8dfe122a1acc5bf06b30d6436a44f3806e13ce070810a89cb1bfc272ca05082d138637f86c689a3202c268c1df1021132e21584cb8d6e042225ecb67097b3bf425ec7d506ed049609284bd87f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x157c00dc13f0037071c00dcb69003711c400dc35500371bfc00dc0870037021400dc28d00370a5400dc18d00372d9c00dc69300370fe400dc5cf00372d5c00dc5f1003701e400dc36300350636453818d946217c2042c013010b01a4042c077010b050c042c007010b05ec042c13f010b0d54042c085031b062c0c6c471031b071c0c6cb5f031b0a340c6c293031b1c040c6c745031b2d5c0c6c925031b016c0c6c06f031b2dbc0c6c15f031b17f40c6c429031b04240c6c093031b16bc0c6c463031b03240c6c85d05a1050e0e881438396050e24f83f0823b2dbc08ec5490ac9039616b80e591562dba03bc01300ef090c03bc06900ef2a4c03bc07701cb157c09f4077802601de08e807780d201de121807785ae01de0728077952601de5b28077800e01de1468077852601de14a807787e201de238807786aa01de28d8077838e01de0c48077831a01de04280778a7201de2a0807796b601de5b78077915601de5b88077954e01de03b81438216050e06081438e12050e08481438936050e29981438b0a050e07581438b8a2d5a08ec069023b090c08ec2d7023b039408eca93023b2d9408ec007023b0a4c08ec295023b05d408ec8d9023b04fc08ec1c7023b067c08ec605023b11c408ec355023b14e408ec541023b2d6c08ecb6f023b094c08ec171023b22ac08ecb71023b2a9c08ec077023b042c08ec0c1023b033408ec0b9023b126c08ec5350ca503965b280e593fe039654980e58486034e16b80d395c2034e09580d396b6034e55380d396e215fa060c49d16bd01a603480c196ce030614680c18526030606080d38e02034e01f8b5681832a4c060c2e100db004c036c00f101501a6034806d851a01b6149806d8e0201b601f8b5680d3004c034c00f00b9018e0a7854280bb15ac00940538022345a009cb5900232dbc008c01100270174009c0690027090c009c143002706dc009c1fb00272d9c009c30d0027014c009c2ef00272dc4009cb5b00272a9c009c2d900270394009cb5700270bfc009c14900272da4009c01300c715ec031c1f700c7018c036ca9700db2a54036c7f500db1594036c67f00db0c14036c2b300db1794036ca4d00db2974036c06d01830474060c48701831f64060c1f101832134060c7a101831d94060cadd01831bbc060c649018310ac060c0d301830e14060c04f0b69018e5b780638022018e02e806380d2018e12180638286018e029806381ca018e5ab806396d2018e009806385de018e5b8806396b6018e55380638cda018e37980638c76018e5b280638dfe018e249806380c6030634280c19126030217fc06905ff2dbc17fc01105ff014c17fc05d05ff039417fcb5705ff090c17fc1b705ff140c17fc60105ff0acc17fc2af05ff01b417fc4b304590b665b782d980220cea0a1cb6f028700440a1405d80ba01a20dbc61d16dd01765b4805d836e01765b2805d877e01761fb805d96de0176009805d85de01765b8805d875e0176121805d8022017616c805d88ce017602e82ff86f20bfe39d82ff8e6a0bfe3a282ff8c260bfa16cc3f705b32dbc16cc01305b3090c16cc01105b3207c16cc77505b310ac16ccadb05b30b641a343f784860fde17783f796e20fde5b783f780260fde00883f796b60fde35783f78de60fde21583f789ca0fde03183f7809a0fde40f8108877f0efc1fbcb6f07ef090c1fbc01106750bfe02682ff96d20bfe17f83f785de0fde5b883f78af20fde1ab83f78cce0fde00483f78ae20ab21dfcb6f077f2da41dfc1b7077f2d941dfc011077f0efc1fbca0507ef184c1fbc21d0a090efe17f83bf89620efe0db83bf96ca0efe37883bf9056216a0dbcb69036f2dbc0dbca03036f0efc0dbca97036f0fdc0dbc4b1036f200c0db43f796de0fde12183f780220cea1dfcb69077f2dbc1dfc013077f280c1dfc2ff077f00441dfc5bb077f10bc42f42ff80d20bfe17f83bf96b60efe5b783bf802204aa17fcb6f05ff0bfc1dfc01316d10bfe0a482ff96de0bfe00882ff8a0a0bfe5b782ff8c3a0bfe18682ff96d20bfe0a482ff85de0bfe5b882ff96de0bfe00882ff8de60bfe53682ff8a7a19e2179c45300ad0bbe5b782ef80d20bbe181861c821b21dc08642eb83fe0bae0fa82eb83fa137a158c04d055b113408742ab83960aae29182ab82de1032154c8970f550a2e09f828b83a20a2e04286a0845f2d7c117c4b1078d05560aa891084470cac166405396de014e029801185e600460088b5e82a71cfc3f6405396de014e029815396d2054e269815396ce054e0a481538af6054e5b48153940a054e23786f0829b05240a6c4190a25050e034812b85fa0d1a029cb6900a71804029cb6f00a71524029cb7100a72dbc029c06900a70d1c029c30d00a7004c029c2f300a70bf4029cb5b00a71164029caa700a7014c095c3bf025717941fb4123852a048e1498123952613c2087c609021f04ac479406d818a01b633d879680870314021c467021d00ee264803b899e00ee302884c8073052401cc46f007328143784013802600e630e8039860600e6186803985e600e617e803996b600e601d8039848e00e6237803983f600e6496803996ce00e65ab80398af600e621480398072010e0a4804382a6010e021806d856601b6156806d898601b62ba806d89d601b6328806d8fb201b603681238182) (ReplayFast.packedGroup 6 0x6460cd8191808e064638f8191832206de4fd83bc81bb004c06ec24301bb00c406ec55f01bb123406ecb6501bb2da406ec08501bb225406ec2f101bb23942fa408580220216009808585e202161a38085861a02165b48085810a037602680dd96ca03762ca80dd8852037612180dd831a03762af80dd807e03765ab80dd888e037606e81b78df206de02381b7806a06de02781b7914606de2d381b788ba06de23181b7810206de04b81b78fe606de0a481b789a606de19881b796ce06de48781b78e3e06de0d181b78f2a06de181825081bb003c00940858026021601880858abe02161218085838e021637f808595b602160428091802602462148708810b0044042c013010b0374042c031010b157c042c243010b071c042c6ff010b2b6c042c4a5010b04fc042c51b010b2da4042c2f1010b0d1c042c429010b0c34042c10b010b169c042c287010b137c042cb5b010b01ec042c6f9010b0244042c4d3010b02140dbcb67036f1a5c0dbc69d0955037600980dd8486037601880dd8abe03760e380dd8dfe037656d80dd827e037628d80dd96d2037617880dd81ba06de35d81b7836e08ee5ad823b8d1e08ee008823b848608ee246823b838e08ee37f823b868e08ee160823b861a08ee3c7823b8b4e08ee26f823b80f608ee37c823b84761ff20dbc4a5036f06240dbc6a1036d037600980dd8486037601880dd8abe03760e380dd8dfe037656d80dd894a037609f80dd8a36037606e82538312094e35081b78c0a06de5b481b785e206de12181b7868e06de18681b78b4e06de25b860081bb004c06ecb5b01bb00c406ec55f01bb090c06ec1c701bb1bfc06ecadb01bb1aa406ecb6901bb129406ec13f01bb0bc406ec091010b004c042cb5b010b090c042c031010b157c042c1c7010b1bfc042cadb010b1234042cb65010b1294042c13f010b146c042cb69010b0bc4042c149010b1324042c4d3010b0a2c042c6a1010b1064042c803010b1eac042c19f010b2d9c042c367010b020c042c891010b126c042c833010b0c3c042c0e5010b021406ec2f316e10246300809184ea02462d38472806300c4048c7cb16d1018e19e80638b8a018e06e811080630bc4018c03100c7018c3144031802600c654b8031804a00c62ae803196ae00c60db80318e2200c604480318062024639d825280630bc4018c3470063004c018c06300632a5c018c02500631574018cb5700630bc4018c1b700630224018c711006316bc018c091006300c413fc0e304ff170c45640918026024654b8091804a02462ae809196ae0246121809180c602461788091836e024638880918112024612980918fce024603780918c4a02460138091812222d2129c92104a700fc3dd41b7914606de18681b785e20d1a031cb6900c71f2c031c8f900c72d94031c14900c7018c0dbc8df036f109422e406385e2018e03181b7811206de21281b796ca06de0a6850480c70bc4031c063036f2a5c0dbc1b70a05018e031825384a609fa146c53116cd09fe12180d284a728145b441fb905625120dbc8511289018e03181b785e206de29381b7885206de2d1850280c7004c031c42900c71c24031c01300c70bc4031c42900c7018c0dbc543036f2a5c0dbc5eb036f15740dbcb57036f090c0dbc3c1036f24840dbc55b036f0c0c0dbcb71036f06dc0fdcb6903f728140fdc3a903f7135c0fdc22503f701e40fdc2df16cd06de3e58b688353004c0d4c4290e1106363e68b6882e3053c13f416b885212ea050c013014319ec050c29301430a342c2408780de021e1e980a080ef004c03bc00700ef2d9403bc06900ef01dc043cb5f010f0214043c08702d705240b5c2bf02d70aec0b5cb6f02d70b940b5c55f02d72da40b5c5bb02d71e340b5c47b02d714040b5cb7102d719b40b5cb5b02d718140b5c52302d70f1c0b5c16b089d021e03b808796be021e0c680878962021e5b7808782e2021e0348087810a021e04381a9952606a65b281a993fe06a601281a995b606a630581a882e3004c0b8c07702e32d7c0b8c18d02e312c40b8c06902e302140b8cb6f02e3021c0b8ca9302e32d940b8c9ff02e32b6c0b8c60b02e3157c0b8c1710353004c0d4c2e503532a4c0d4c55f0353001c0d4c13f035307440d4c4df035311c40d4c937035318140d4c07b03531a4c0d4c41903532d6c0d4cb67035312040d4c8a7035308cc3cd4171800e05c61728171827e05c61aa8171835205c60b881b796ce06de06381b785462da20c6c085031b2a4c0c6cb65031b27fc0c6c077031b06340db41f183e22dba0dbcb6f036f0b940dbc803036f2b840dbc7b3036f06dc0fdcb7103e315242c7418d96de06365b2818d810a06364ff818d80ee063654b818d90060636570818d8f6606360c681b7967a172a0c6cb6f031b0b940c6c50116e1021e5b7808785ca021e5b28087810a021e4ff808780ee021e123808796d2021e33380879006021e280808796e2021e1e38087967a1e32042ca93010b2d94042c085010f2dbc043c087031b2da40c6c9fb031b06340dbcb67036f0b9445e40878026021e0a7808789de021e2e68087818a021e33d808796ae021e214857c810b2d94042c01b010b0afc042cb69010b27ec042cb69010b21cc43c401b803602161728b6e8037004c00dc06900372d9400dc00700372a4c00dc1430037)) (q (ReplayFast.packedGroup 6 0x1f2205ec013017b02ec05ec0d1017b01b405ec243017b157c05ec2f1017b020c05ec789017b1d0c05ec4ef118d01b6009806d806201b602e806d885601b6121806d96ca01b6388806d8abe01b6326806d96d201b605d806d831a01b6178806d868e01b644a806d810601b6375806d838e01b65ab806d808e01b605e806d96ce01b6231806d88ba01b6040806d812e01b63f9806d8e8601b6170806c817b004c05ec04f017b2d5c05ecb65017b289405ec56b017b22a405ec21f017b030c05ec701017b1e4405ec31103dd02ee5b280bb80ba02ee21580bb81a202ee0c680bb912a02ee56b80bb96d202ee17880bb868e02ee37880bb817602f64fd80bc81070344041cb6501070bc4041c14901071064041cb690107020c069c89501a706a4069c34701a7200c069c0bb01a727ec069cad5017b134405ec303086d020e009808380ba020e21580838e12020e009808396ca020e20c808389a6020e26480838292020e018808380ba020e05e808385e2020e069808381ba020e03b808381ca020e12680838482020e1278083868e020e041812385fa048e181812396ae048e5ad81238b62048e5b881238946048e19881238fb2048e19a83a481cb004c072c01101cb0374072c0d301cb157c072c4d301cb2d9c072c05d01cb02f4072c2f101cb090c072c08301cb2d5c072c44701cb220c072c6e301cb08d4072c81101cb02141a340838026020e01880838992020e03b80838abe020e5b280838832020e0a4808381a2020e1218083807e020e37580838516020e0a180838dfe020e34f8083810603961b380e581ca048e02b8b7081bb004406ec01301bb00c406ec0d301bb157c06ec4d301bb2d9c06ec58301bb2d9406ec41901bb132406ec4cf01bb052406ec2f101bb090c06ec6c301bb0d1c06ec0dd024704bc091c46d024701ec091c4270cad037600980dd8486037613380dd8606037628d80dd839e03765b880dd809e037601f80dd8ad6037637f80dd96ae037639c80dd856e015a069c0d101a72b5c02e40d18026034600880d196ca034601880d180ba034605e80d18856034617880d18486034660680d192de03464bb80d18e12034606880d38992034e26980d39006034e5b480d396ce034e44a80d38b06034e1ed80d380ee034e09580d38afe034e06980dd96b6037656480dd84ee037623081a481a30174068cc0d01a3090c068c0d301a30bc428240bd861a02f6178834681771bfc05dc05d017700c405dc417017730345b2409180220572042c011010b090c042c6e3010b1ff4042c2fd010b0b54068405d80260176018805d81220176042805d952e01765b4805d85e20176121805d817601760bd805d82ee01765ab805d8cf60176475805d917a01765b3805d80ba02f628280bd85e202f654b80bd917a02f654a80bd824602f60bc80bd82de02f61a380bd861a02f626480bd8d4202f61b680bd817a037637f80dd8ac6037656380dd828e03760cf80dd890e03763d280dd860603765ad80dd86ae037613b80dd84be0cb205ec013017b07f405ec4c9017b2d9c05ec2bd017b0cac05ec177017b2d5c05ec67b017b05ec05ec2f1017b2b7405ec0bd01bb0ab406ecb5b01bb2a9c06ec3f3117102f600980bd829202f65b380bd96ae02f65b280bd883202f603a80bd890a02f63c980bd9342098a05dc0310177024405dc243017702f405dc4cf0177132405dc0bb01bb146c06ec1c701bb181406ec6ff01bb2d6c06ecadd01bb2a9c06ecb710afd02ee26980bb96ce02ee5b480bb809a02ee45b80ba817b021405ec2f1017b2a5c3144091802602460188091817a024604880dd82de03760bd80dd810a037654b80dd85e2037612180dd8852037606e816396ce058e15e816388d6058e2c380f9899203e635080f98d3e03e60b18142817b004c05ec243017b00c405ec48d017b2d9405ec085017b2a5c05ecb69017b0bc405ec347017b10a405ec0dd017b0c3405ecad5017b1f3405ecb67017b1c7c05ec51b017b04fc05ec1c7017b129405ec0f9017b042c05ec711017b02f40c5cb570317169c0c5c4df031717e40c5c067031701bc0c5c3550317062c04940f9806203e612180f9810a03e621480f995aa03e65b480f9891a03e65b280f98f9a03e606e80f996ce03e638f80f9838e03e625280f98a3603e617880f9868e03e618680f9850e03e60c880f981f2066e2d384de81f3004407cc01301f32d6c07cc09101f3021407cca9701f30bc407cc07b01f31be407cc0f9033726840cdc5330759064601881918486064604281918852064656a819196d20646246819196ca06463e6819181ba06465b381918e3e06460e3819185e2064644a8191854e0646401878881f3021407cca9701f30bc407cc50301f3130c07cc4c901f3067c39540dd810a037617880dd89a61412042c013010b00c4042cb69010b157c042c0dd010b06a404240dd8486037656d80dd8b2a193a042c013010b021406ecb6901bb05ac06ec24301bb00c406ec55f01bb123406ecb6501bb1f3406ec71101bb193406ec2f101bb0d1c06ec89501bb037407cc80b01f3134407cc30301f30c0407ccb7101f3118c07cc45d01f3025c07cc0f903232d9c0c8c4d303230dbc0c8c7f30323066c0c8c7b10b8103e600980f9848603e62af80f9891a03e65b280f996d203e607c8191838e) (ReplayFast.packedGroup 6 0x13c069c1b901a7041c069c03f01a70c84069c69301a70634069cb5701a70524069c42701a72d9c069c33101a711ac069c8a90551034600980d1808a034617280d18e2203463d680d1817603465b480d18122034623380d18dd603465ab80d18186034602680d1854a03465b388bc81870b94061c5fb0187072c061c1c7018723ac061c17901870cac061c30b02bd02ee00980bb96d202ee38880bb80622232048c0130123091c048c2430a0d020e209808390a6020e1c7810880c3004c030c08300c30114030c09100c3018405dc711017702ec061cb5b01872a9c061c4d90187091c061c505018710b456f40bb802602ee21280bb812202ee03080bb8e2202ee02680bb821602ee04180bb8176030e2a780c38c0a030e0e580c38b36141205dc1790177129c05dc1050177039c2a84091802602465b48091884a02460228091911a024644e80918e22024613a80918aa20246026809196b602462a2809184f202465ab80918aba1412041cb690107004c041c0bb0107020c048c42b0123154c048c04501232234048c89d01231f2c048ca0501230134048c71101231c34048c713012317ec048c2750123153c048c55101230424048c10b01232d6c048c54501230314048c0e70123037c048c4f3012309e4048c54901232d5c048c369012302c4048c55d01231564048c15301231cf4048cac9012302f4048c77f012307b4048c57901231224048c8e1012102f621580bd8c3202f604880bd94be02f62bc80bd8bae02f61b380bd86ba02f620680bd910e02f61e580bd87a602f65b980bd8bd224c2048ca05012102ee00980bb810602ee21580bb8aa602ee02280bb848e02ee28380bb878e02ee21c80bb89b202ee2a780bb8aa202ee5ad80bb8a8a02ee2a480bb96ae02ee33d80bb8e7a02ee042857281230b7c048c489012318d4048c20901231d5c048c241012324f4048c4550a39021600980858a8a02165ab80858e7a021633d808589e602161238085809a02165dc8085847e02161228085838602160d8808596d2021634280858216021613c8085879e021627a808589320216073808582a6021623d8085816202160828085810a02462bc809186ce02460f6809186aa02463bf809182c2024630c841e810b0b7c042c635010b2d9c042c35b010b01ac32140838026020e2158083808a020e026808396d2020e03080838e22020e38480838216020e0418085848e02165dc8085847e02161228085866602161e3808589b202162a7808590de02162a8808596b60216073808584f202162798085879e02162508085810a02460e5809189ea02462548091894e02462068091812202ee23880bb86ce02ee1a880bb84b202ee54980bb82da02ee1e180bb8af202ee01680bb8b3a02ee0f780bb8c862d9a048c811012303bc24c4085835e021608286048107004c041c06101071c44041cb6901070134041c045010701b4041c3c70107153c041c2ad01070aac041cb5b01072a9c041c4870107020c042c55f010b10b4042c55715c1020e553808395261792036c04d00d901860268061808a0186491806191960182036c27500c3153c02ec2ad16b50116022805d85e2017602e806181060186121806180c201b6067806d9242140a030c01300c300c4030c06d00c30114030c2f100c30174030c08300c310ac030c24300c32da4030c34700c30214030c09100c32254030c45d00c30b74030c82b00c30f2c030c3d300c32d9c030c061017714142af4061809a0186085806180c202ee24580bb8c9a02ee1d887f28123004c048c2f1012300c4048c34701230174048c42b012301b4048c04d0123020c048c04501230214048c10b01230184048c30d01232da4048c24301230c94048c5870123216c048c55f01230f2c048c3d30305021600980858022021618680858e2202164bd808592e6021604285f2808b004c022cb69008b01b4022c05d008b10ac022c031008b0114048c89501231174048c36501232b4c048c55f0c250116009804580220116269804596ce01162648045899e011617880458062011602e804580da0116041804584860116022809180f6024610c809183fe024637c80918bda02464798091846a02464d08091833e02465ad8091812202ee13d80bb893602ee0af80bb8eda1e8a022c013008b0044022c243008b0bc4022c031008b0174022c06d008b020c022c4d3008b2d9c022c0bb008b1324022c045017b1be405ec235017b024405ec04d017b137c05ec2eb017b157c05ec16f017b12cc05ec8eb017b113405ecac9017b103405ec4c3017b1b8c05ecb5b017b152405ec1cb017b090405ec275017b0cb405ec577093502ee5b480bb899202ee26780bb80da02ee01880bb85e202ee12180bb843a02ee19280bb8bda02ee47980bb919e057a022c013008b109c022c2bd008b1914022cb57008b011426f40838026020e215870880db004c036c05d00db10ac036c70900db020c036c2f100db140c036c01100db01b405dc08301772d9405dc05d01770bc405dc243017717bc05dc9210177033c05dc96f0dc501b6068806d80ba01b656b806d802601b65b4806d817601b65b2806d80ba01b6215806d831a01b6178806d868e01b644a806d8e2201b603680bd8dfe02f624480bd817a030e5ab80c388ea030e22780c389a2030e18180c3857e))) (q (q (ReplayFast.packedGroup 6 0xc3654b830d89de0c36220830d89a20c3615f830d8f4e0c36315830d86520c36551835682e303ec0b8c04502e30f1c0b8c82902e317ec0b8c86f02e308f40b8c06d02e310a40b8c171061b06a4186c681061b2044186c5ef061b2d5c186cad5061b150c186c0f7061b12a4186c2c1061b2b5c186c793061b1224186c311061b0c9c2c2417180da05c60228171878e05c641481718bf605c6214817190de05c611e817182e20c365b8830d86560c361e2830d8a2e0c36275830d8f060c364688542860f0524183c7b1060f12c4183c06d060f10a4183c045060f0b8c183c2e5060f13ac183c921060f1804183c8ad060f0314183c02311e90c165b883058a920c163e8830580b20d4a105c7ab04172d94105c2a90417082c1dc43038f6a0c0e430830390820c0e2a4830385ca22c2176cb7105db1114286417196b605c6052835e829f01ec0a7c2e10cad03ee07d814f85ee2dba07dc06d01f7053c07dc0fb02e310a40b8c2710211053e416814f96ce087a07dc17501f705c407dc14f01f720b407dcb6701f7087c07dc56501f710a407dc06d01f7042c07dc11901f714ac07dc0fb08c5059e1238167848610e2029c16700a7014c176c0c101a32d7c068c4b10871014e5b7805380a6034602280d185da034612180539012014e0b3805380a603465b380d196d2034640080d1900e03465af80d18f5a034621c80d1911a034612380d196de034647580d184c6034617b80d1827e0342029cb6f00a72a5c029c2f700a7134c281401380a6004e1c8801286030fcc00942ff8aba004a179c44f00250bbe28c801285d7014c31342e1888e004a0d1c4270025004600881a38346004a16ec01305bb014c25e42d98902004a16ac5090025087e10f8012857b0af4009402b80a600ae015801280eb01d400942bb80260aee02983768377004c0ddc05303750ade02983b68383014c0e042ab87f6004a056c0ad00250a9e0298912854b014c1ca42a380a61e6214ac053080109fe029830684f71bf4009400b80a6002a007c00f0025099e008886c84c715ac009425f8022220a12cc67b0025094e3f1801284a30ecc009424d8d9a004a0f5c1eb002508ee029837081eb014c07a423580a60f92118c0110dc5089e2af8012843b157400942198e12004a104c331002507fe303801283fb0e4c00941c38aba004a0dcc559002506de00885828367142c00941b1934e004a0d7c4ab0025069600886fa833f2684009419b8c8a004a0c8c63f0025062e372801283071b9c009416d8e26004a0b1c70d00250586388801282bb19ec0094139802204e20abc6db0025054e360801282771b3c00941378dba004a097c6d9002504ae365801282471b0c00941078022172207ec0110df103be00980ef82ee03be33d8b56818303045b740d3806a034e00e810a8183011406040c38026030e11880c3845a030e03c862e8177004437c4091920202461f380919b7a02463c386aa80db2dbc036c2e500db004c036c0bb00db2da4036c09100db1c44036c04500db1eb4036c88d00db030c036cb6700db134c036c50500db1804036c58b00db01b45b240c396d2030e06180d3807e034e5ab80d3809a0a92061c01301870044061c71101872da4061c04501872234061c7ad0187141c061c519018702ec061c0c301a705ec069c09101a7119c069c4df01a7071c069c13f01a701ec069c6ff01a70344069c58b01a72b6c069c60b01a72d94069c6e301a701b4069c5ef0ac9034654b80d18a0a03462fc80d18d4e034626780d1805e2d6a061c01301872da4061c0d1018712c4061c71101870114061c7ad01871f2c061c46701872484061c0910187034c061cb670187030c077c8eb01df2054077c2f701df17e4077c6a701df140c077cb5b01df133c45d40c38022030e00980c388ce030e38880c381a6030e5b380c38b06030e5b480c381a2030e02280c38f5a030e3e580c38122030e42180c381de030e37f80c39406030e5b280c3809a030a077c01101df004c077c46701df1c44077c58301df0344077c1b301df0b94077c0bb01df2484077c0ef01fb12ac07ec4c301fb0dcc39240ef802203be00980ef8e2203be25880ef85ca03be5b480ef8f9603be04880ef90da03be09d80ef80f603be15e80ef8dae03be5ab80ef869e03be01f82ea81a7119c069c92101a7185c17240d18026034602285068177004c05dc0910177119c05dc711017702ec068c04501a31464068c7ad01a317ec068c0d101a717bc069c4e901a712cc069c32b01a70394069c30b01a70b94069c15f01a7050c069c0d3039d039600880e58bf6039643480e590de039641480e5878a039642180e596b6039630280e582ae03962e480e5899204da068c01301a30114068c71101a31eb4068c50701a32da4068c0d101cb21a4072c86f01cb2d6c072cb7101cb143c072c86f01cb2dc4072c82901cb21a4072c5fb01cb1294072c49f01cb1e0c072cb5b01cb00bc072c0fd01ad034600980d1808a034628c80d18e2203463d680d18176034604880d185ca034606880e5894a039624f80e581a6039607280ef899203be0af814281cb0ffc11340dd8026037600880dd96ae03765b280dd8c7e037644180dd9152037649980dd9132068a069c01301a71294069c49f01a711c4069c4a901a72d94069c6ff01a70b94069c46701a7) (ReplayFast.packedGroup 6 0x10e024804280d3008c034c2e50c010126214804988c6012600d804980720126447804985ca0126280804996d20126300804996e2012603480498aa601265538450808703ec021c42900870204021c1c700871bc4021c4b1064100ee00d803b805200ee0bb803b8dd600ee160803b8b8200ee2588320803701b400dc029003710a400dc4c900372f1c00dc03b0037006c021cb57008700fc021c17700871bac021c45d0087050c021c64d00870b04021c5c100871a7c021c4b10087061c021c92b00870124021c0670087118c021c4290087208419c401b8076006e269801b96ce006e5b4801b978e006e264801b81f6006e0d4801b80da006e01c801b8052006e214801b82c6006e464801b8086006e22e801b8286006e415801b81a6006e040801b8de2006e258801b8f86006e00d809382f6024e3a580939126024e246809389be024e02b80938d3e024e5b280938092024e5b88093830e024e45480938412024e1058093841e118a00dc0fb003710a400dc03b0037010c00dc0810037117400dc82b003706a400dc0390037232400dc4c9003700a400dc935003713bc00dc0f9003705bc00dc48d0037006c049c057012704745b840818dfe020656a808191260bca021c4d300872d9c021cb69008706a4021c0290087013c021c04d0087098c021cb6500871064021c8a900870824021c493055100ee5e3803b835200ee01c803b808a00ee123803b866600ee2c0803b83ea00ee1e3803b804600ee458803b8bde1a9a01cc02900732d6c01cc0810073134c01cc4c900732f1c01cc4cf00732da401ccb670073040c01cc0390077181401dc03b008700fc021c0eb030100ee07d803b812600ee040803b96d200ee214803b96b600ee5e3803b89a600ee5b3803b808600ee081803b81b600ee231803b89d600ee310803b96e200ee01c803b835200ee2f7803b865600ee54b803b89a200ee179803b896600ee42e803b8ada00ee22e803b899e00ee014803b808a00ee5ab803b812e00ee3a5803b859200ee02b803b83ea00ea049c08101272da4049c4d301272d9c049cb5b012701b4049c103012710a4049c45d0127133c049c4c9012700a4049c56501270464049c0d7012706a4049c60501271a04049cb570127024c0b8c14301d7072c075c6ff10f1024e027809281af1f2c06bca0506c9010e040804380da010e5ad80438052010e21480438b5e010e42780438216010e02180d796ae024e269809396ce024e5b48093809a024e131809396ca024e20c80939152024e104809391ca024e1548093848e00ea040cb5b01030204049c09305c9025e07d809790de025e3d98097848e025e246809796ca025e5ab80979056025e05080ea812710a4049c4970b5902060d48081812e020603680818052020621480818b5e0206085808196ae020622e808190560206040809396e2024e1718093809a024e5b2809396b6024e07d8093952e024e2f780939242024e40680938966024e26880938656024e3a58093812603aa040c06d010310a4040c5af01032d5c040c10b0103118c040c1a90103025c040c0d701032484040c743010103ae1d280eb80ae03ae004853681af159406bc59901af1e0c06bc5a101ad025e27480978a060b92014c06d005310a4014c14900530c1c014c2e50053125c014c8ad005300a404bcb5b012f039c04bc043012f16bc04bc10b012f222c040cb5701032d6c040c2e50103020404bc5ef012f248404bc80d012f0cac04bc17b012f0c24049c333012706b4150408185ca140a014c02901030c1c040c081012706a4049cb6901270b94049c14901270114049c093012f13a404bc58f012f008c04bc275012f29c417c409385ca024e0a48093808a024e049809783e2025e2c7809787be025e011809794e21692049c093012f0b9404bc149012f03ec04bca97012f12cc04bc921012f134404bc473012f0c8404bc2bf012f0db404bc12d012f073c04bc453012f0d5c04bc15f012f2d9c04bc327012f0be4298409385ca024e0a48093808a024e123809380461802040c2e501030524040c04501030204049c2470127008c30040818292020617280818102140a031c0eb00c502061728081860e02060a48081808a020607d8081952e0206274808183860206256808196ae0206312808188e202061b6808196d202063e5808188a60206011828c805300a4040cb5b01030524040c1a901032424040c5650103140c5e94029805202060a480818352020648480818aca02062818bd280530524014c02901031594040c50317a500a60b88029911e00a6183802996d200a653880298f9600a61868029835200a6123802989d200a62758029896600a62f7802981ce00a61958029805202062b78081896e020630f80818c0a0206292829a80530c1c014c17100532da4014c7cb005301b4014c4e9005306a4014c4290053223c014ca7100530c34014c4eb0053039c014c10b0053011c014c24700532a5c014c42d005312cc014c64d00531374014c5ef0053118c014c1490053149c014c32b00531174014c09700530a6c014c7850053063c014c60500530204014c093005307a4014c22b005321f4014c02906230f5c188c4c506230f64188c5a906230e7c1d3430d81f60c360d4830d82920c36214830d82320c36297830d8aaa0c365b8830d88c6)) (q (ReplayFast.packedGroup 6 0x1460228051900a01462fd8051940a01463e58051837201461958051952a01465498051803601460b0805182da01460b1805190de0146185805181ba014616f80518af2014659a8051967a01461b3805183da014656e80518a7e01463bf8051899601460858051879e014630c805180a2020e070808396ca020e206808381d6020e05180838162020e0418085817a02161b2808481d70b94075c09701d72d6c075c5fb01d7039c075c31301d71544075c46501d70d9425f40e58a921592048c6730121036e172858c81af00fc2fb40cf82d6118a04ec2e50cc1025e06b80978f96025e04b809d80da0276128809d854602761ac809d89aa0276370809d8da602766d8809d81ae0276258809d9b7a0276123809d899e0276264809d8c2a02766be809d89a6027677e809d96ce02760a4809d9fbe027600d809d9f9a0276022809d9cfe02766c5809d9b2602766d6809d8caa027670c809d813a033e06780db82f6036e07780db82ee036e11380db87e2036e18080db857a036e70380db9202036e23580db91d6036e5ab80db952a036e1b680db9c92036e70980db9c1e036e7b880db8fb2036e3ed80db8b0a036e3aa80db8e6e036e39780db87fa036e3a680db8ea6036e3a880db8d12036e43380db9d96036e3bb80db81ba036e5b880db8326036e1c280db858a036e09080db83c2036e5b280db855a387a06bc04501af0f1c353409d8962027604b809d813a035e26980d796ce035e26480d7899e035e5e380d78292035e00d80d7829e035e06b80db911e036e06d80dd8a92159206dc4e101b72dc406dcaa701b72b8406dcadd01b708e406dc42b01b7086406dc0db01bb013c06ec04d01bb00fc06ecb6501bb048406ec1eb0af1036e21580db80da036e29180db812a036e20180db91ae036e3d280db849e09da06bc04501af1eb435340cf8036033e02980cf8c76033e55380cf96e2071204ec01b013b27e404eca93013b1bcc04ecb71013b15242b2409785ca140a04ac1d1012b0a4408540938e86024e0ae880a81031544247407396d201ce2ca8073940601ce21580738de201ce415845c80d701ac039c045078d01ae029806b90ee01ae434806b84ea01ae5b8806b85ee01ae035807396d201ce036807382d601ce297807381f601ce13980738a5601ce2cf8073821201ce01c8073892601ce27e807386ca164a035cb6900d705ac22e4069831601a6067892080930adc024c9010093383c024c727009306ec024c8fd00933ec4024c3dd00930e04024c35700930ff415d403b8aa2155201cc5fb0073039c01ccb5b007309d401cc10d0b8d00a60ae8b568037011400dc01b005300a401cc88d16d100a65b48029805200e6022803981f600e600d80398f5a00e62fd803982ce00e601c803b96ce00ee01d804982f60126077804982de01260bc80498966012640a804986560126024806990d201a62f380698a2201a62638b7080930344024c04300930b94024c15b009323b4288403b807200ee5b3803b805200ee022803b803600ee3d6803b8bf600ee068803b82ce00ee040803b809200ee0e8803b807601a62a78069808601a619f8069822a01a642c806990d201a6414806980f201a6039806980d601a604e8069812a01a65ad806996ae01a6358806982ba01a62de806880930204024c01b0093059c024c02900930114024c7ad009317ec024c0d10093003c024c049012717bc049c32b01270394049c30b01270b94049c93b012700ec0e7408189d2012601480498a060b9201cc01b0073059c01cc03900931294024c17900931bac024c1c700931234024c04f0093124c06e4039805200e60228039803600e63d680398bf600e6068803982ce00e60248039807202062a78081808602064348081905202062f1808180d20206007808181de0742034c5ef0ac901260148049808a012600d80498f5a01262fd804981a201260b38049807601262a780498086012643480498bce01265ad804996e201260ca8049831e012642c8049809201a60db8069908601a62f785648093059c024c15d009303bc024cb5700930cfc024c067009301bc2b04043825a010e185804385ca010e23980438656010e07788ea8077011401dc01b00771eb401dc60500772d6c01dc87b00770b940af4029808a00a600d8029887200a60b3802989a600a62648029899e00a65b4802996ce00a63e58029807200a6302802996b600a643d80288073050c01cc04f0073003c01cc03f0073013401cc2630073037401cc17b0c8100a607d8029808a00a600d8029887200a65b480298f9600a6269802996ce00a62678029978e00a626480298f5a00a62fd802982ce00a613a802982be00a60a18029809e00a60078029807e00a6026802981ba00a630d86408037011400dc06d003700e400dc01b005300a401dcbc700772da401dc7cb007723e401dc3c7007713fc01dc4cd00772d9401dc5fb007700ec021cb5700870574021c80d0d4d00ee214803b96e200ee297803b85da00ee2e283048053006c014c03900530114014c06900531f2c5b4401b8072006e022801b803600a6014803b848e01a2014c01b005306a4014c029007712cc01dc2e50a0500a607d8029808a00a601c8029803600a6014803b8076010e5ab8043891a010e5b2804380d2010e2148043831a010e0d480439192) (q (ReplayFast.packedGroup 6 0x2a5c019c6f3006701fc067402f805e00ce72480339fbe00ce0288033811200ce029803382c200ce67380339b1600ce3818033833200ce15b8033810a00ce05c8033819a00ce062803396d200ce00d803385ee00ce7e68033808a00ce73f803380fa00ce5b280339da200ce5018033810200ce27380338a5600ce1b58033910a00ce5b8803380ea00ce33680339c4200ce0238033819600ce1538033921a00ce058803389f600ce25f8033882200ce7078033832600ce393803391fe00ca058c4e701630584058c2790163039c058c053016305d4058c2f701630114058c21f01632b84058cb67016311ec058c145016320ec058c2af0163101c349404799fe011e1558047826e0f42019ce4900670664019c39900670334019c1610067339c019c0ed00670a8c019cd7d0067364c019cdb300670fac019c70300670adc019c3e900673864019ce2100671ccc019c75300671a24019ce1300671cb4019c7510067219c019c0b500671b4c019c75500671d34019c77b006709e4019c047006700d4019c0e7006714ac019c4d5006702e4019c60f00673dc4019cec700670c8c019c90b00670e1c019c3f500673aec019ceb900670fb4019c37f006703fc019c0b1006720ec019c03301f333fc07cccfd01f30c5c07cc13316e502065b4808180a602060b5808182c202060288081803602060428081819a020605c808181120206017808180fa02067688081808a020673f80819b1602060cc808187320206673808181da020615180819afa02066c980819b6602061f580818e06020615b808187d2020670c80818da6020672480818eaa02063a68081814e020622b8081854e020648680819c2a020639b80818ea6020634480818ef6020617b80818aa2020627d8081826a02065b2808189aa02067ef808180a60206307808196d202067e680819ee20206297808196e2020603a80818cda020625f80819c42020620880818e5a02060c980819c1e02063a880818e4e020643380818e9e020605a808191fa0206763808181621c3a03ec17500fb0bdc03ec42500fb13cc03ec04d00fb128403ec85300fb042c03ec3cf00fb154403ec4fb00fb11c403ec11f00fb0b2403ec31500fb0a1c03ec11b00fb04c403ec5ed00fb119403ec2450ed500be028802f810a00be066802f82c200be05c802f96d200be0ba802f85ee00be040802f96ca00be212802f809a00be250802f90a600be297802f96e200be437802f805e01f6030807d80fa03e60b080f9809a03e604280f9817203e606680f990a603e621280f98a5e03e65b880f990de03e602283c680c3018425f402f808a00be267802f899200be01783c6817b12c40de40b1833202c638180b182c202c667380b1819602c615380b18d5602c605c80b1819a02c630780b1818e02c67b880b1846a02c61f180b18bbe02c66de80b1896202c61fc80b1837a02c62f080b1874202c61d180b1905602c627380b18a5602c607380b18c0a02c641c846481030204058cb71016301d4058c01b01632da4058c08501632dc4058c2f701630584058c58701631804058c66d016302c405ec279017b05ac45640b1817202c606680b1820202c623180b1915a02c637a80b1856a20ea03acb6900eb280c03ac08500eb031c03ac0c500eb006c03ac17500eb05b403ac16300eb052403ac4d300eb133c03ac4c900eb239403ac1a300eb106403ac07501631af4058cb6701631814058c19f016306c4058c8a90163148c058c4690163013c058c1f306890206042808181720206066808196d202060ba80818c42020604080b1816202f626780bd899202f630280bd8a4602f6080846281630bdc058c08501630334058c0b901631884058c19d0163139c231408196d202060428081819a020605c80818112020604080b1808a0f1a040c88f010317ec040c869010321bc040c8e501032dc4040c0810a2d0226138808596d2021600d808582c2021617b8085810a02260848089804a022610f808996ce02262698502810b0584042c685010b2d94042ca03010b10ac041c05315b50146025805180a2020e066808389fa020e17b80838846020e029808384ae094a028cb6900a30584028c04b00a31f2c028c06b00a32d6c028c01b00a30144041c04501072014041c083010b0e5c042c2f7010b0224042cb65010b02c4042c551010b021405ec17d017b0d9423240b182c202c63e580b180d602c65ad80b1809a09e2044c1610113012c044c7cb011301ac044cb5b0113006c044c05101130114044c8050113020c044c5fb01130534044c0850113039c044c27901130224058c47b016306d414c408980a62b82042c161010b01ac042cb5b010b0e5c042c2f7010b14bc042c551010b2dc4042c17d010b1194042c82b010b1224042cb3d010b2b84042ca97097d020e029808880a328145b4404b96d2012e025805196ce01462698051843a014654b82e280970644025c21d00972a5c025c09700972d6c025c04500972014025c5fb009706e4025c32b00971cf4025c15d00970584025c46b00970144025cb710097159c025c7830097035c025c8bf00971594025c443009709ec025cb6500971094025c2970097042c025c5990097039c025c04b01070f0c041c0b10355014610e8051952e014604b805196b601460c8805182ba014639e805188d6) (ReplayFast.packedGroup 6 0x3f34047c07f011f39fc047cfdf011f0374047cb71011f10e4047c161011f0b94047c8bd011f023c055cd8b01572ee4055cb690157064c055c0ab0163106c058c27d01631174058c50301630d94058c4cf0d3102ae0cc80ab81ae02ae38180ab99ce02ae07380ab815602c642b8b648157028c055ce4901571354055c3ef01570a8c055c5bf01571b84055ce1701571ccc055c75301571a24055c40501571d04055c74d015736c4055c2b701570fa4055ce1301571cb4055c7510157219c055cecb01571ddc055cb6701572da4055cb57015707dc055c19101570574055c07d0157280c055c0bd015707bc055c0ab016336f4058cb3d016315e4058c2dd01632b74058c7390163176c248408f96be023e123808f8872023e0b0808f811a023e5ad808f80fe023e04780b181ae2d5a055cf6501570b9c055cb41015725dc0e440a7814a239a051c86f00f9023e0138166811b2d7c046c09716d1020e5af808380362dba03fcb6f00ff091c03fcb5f00ff154403fc07f01070f1c041c86f01070b94041c083011b118c046c089011b2a5c2b2408982d62da2041c33301070034041c11b010710ec041c43f01070b2c041c08d0107078c041c24516e501fe055807f814601fe5b8807f8c4201fe2a8807f88c601fe3be807f885601fe214807f96ca01fe123807f878e01fe43a807f88f601fe4328adc801b00345b44035818a00d62338110804f01445b7401787de005e15180179afa005e15b80179b26005e6d98017871a005e1f48668801b009c006cb65001b01fc006c035001b0384006c017001b0034041c0e301070364041cb5b01070224041c2270107280c041c59501072dbc041c0110107025c041c2d901070014041c33d010702cc041c0af01070064041c15d01070094041c08f0105022654b8089806a0226070808996b6022604b8b6e810b1f2c042c07d010b2dbc042c065012d00d60368035806a02160428089818a044a042c085011300d4044c027011302245b2408f848e00ca044ca0301132dbc044c06d0113042c044c34b012d021603f808580da021601a8085804e02165b28085940602165ad8085832a021608580858856021656e808588f6021614d8085853202162fd808580fa02162918085865623aa041ca0301070114041c7ad0107019404b408185760e0203fc01b16dd013e2a984c0808713240214027884a009e0368027804e013e279804f8432013e5ad804f96d2013e3e5804f940a013e5b7804f808a013e00d804f812e013e03287b2806f3d9401bc4411ec500be294802f858a2dc2013c037004f0864013c4f3004f034c013cb5b004f24e4013c1cb004f1bfc013cb69004f2dbc013c025004f148c013c4b3012d009603e802580ca025a00ec0c5003b057400ec0ef06990046012801196d20046036801180220076017801d96ae0076063801d80a600760b5857c802303ec008cb69002301b4008c2f700230114008c431002305d4008c011003b2d5c00ec0c7003b00fc00ec547003b014c00ec439003b148c00ec0d1003b1eb400ec167003b0a2c00ec5ab003b08b400ec5fb003b188c00ec63b003b009c00ec06f003b023c00ecb71003b11ec00ec113003b0074027c283009f1584027cb5b009f09d422d40119196004603f801196d2004617b801182ea004604b801196b60046008804f8962013e3e5804f809e02065b28081821e020625b84be809f2da4027c175009f0bdc027c2e1009f025c027c011009f12c4027c22d009f013c040c7cb01031384040404f83ca013a040c0fb01030964040c0bb0103041c040c26f0103048c040c4910105013e5ad804f84960202008c17500230964008cb690023134c008c4cf00231324008c1a300232d9c008c097002302ec008cb5b00231814008c0850023091c008c7bd0023148c008c84d00232d94008c04f002300fc008c933002322a4008c89900210216022843880bf017c305408185ee020602280818a8e0206063808196ae020601780818f5a020607d808196b602060408085821e02165b2808580a6021617b80858a8e02160628085818e02165ab8085805e02161708085820e021606680858bf602161638085814e021641d808588f61f02040c2f70103151c040c0c701032d5c040c02f01030114040c43901031f2c5b4407f808a10e203ec7b300fb01145b74075808a01d62f3807596e201d654b80dc80d70adc035c39900d70fbc035c2a300d735f4035cd9300d736cc035c3e900d7384c035c72d00d70e34035c86700d72404035ce0f00d71c9c035c1bb00d723f4035cec700d70fac035ce1700d71ccc035c40b00d71a24035c0b500d71014035c41500d71d34035cecb00d71ddc035c00100d73924035c21100d71354035c02b083900ce028803389c200ce0ae8033803600ce0228033806601ae1e3806b812e019654b806584aa17ba019c15d0067006c019c88f0067025c019ca97006717bc019c34b00671bcc019cae10067182c019c2e500672094019c82300671f6c019cb710067209c019c2e100671cac019c52f006709cc019c8e700670cf4019c82b00670da4019c76d006700cc032c1af051900ce0d28033850a00ce298803380ca18ca017c01b005f0144017cb69005f0214017c0cd005f02e4017c02f00672d6c019c175006701ac019c24700671384019c0970067))))) (q (q (q (ReplayFast.packedGroup 6 0x36632a80d99c26036639b80d98ea6036634480d980e6036626a80d99b5a03665b880d9842e036611980d9835e036610a80d9805e036600280d99b1603660cc80d981ae036615380d996ae036648680d98d56036607080d99c1e036606c80e38e5e038e6de80e38ea2038e1f180e390ce038e35c80e3816a038e3a780e391fa038e76380e39216038e10880e39c42038e43b80e3954e1182066c0cd01c701b4071c24316bd033603680cd96be033616b834281632da4058c0ed01630014058c217016308cc058c1af01632dbc058c045016301b4058c0b901633dc4058c0e301632dc4058c023016339fc058c0b1019b381c066c0cd01f7049407dc75d01f70a8c07dcce701f71c0c07dc0cb01f70a9407dc02101f71b4407dce1701f7101407dc0df01f736cc07dc03d01f7384c07dc73701f7105407dc74d01f73bf407dc7d501f7085407dc02f01f7066407dc05101f7035c07dc2a701f7362c07dcb5701f7023407dc15d01f703e407dc0e101f7102c07dc2d501f71a2407dc2e501f70c6407dc54901f70b3407dc07301f7212407dc25d01f7096c07dce2101f723ac01940b984be02e2076c0e301db2dc4076cb6f01db2d7c076c2f10681038e07180ed81da2dba07cc21701f308cc07cc1af01f304ac07040ed96be03b6121844a81c72dbc071c04501c739fc071c0b101c7381c071c0cd01c70494071c75d01c70a8c071cb6901c701b4071cce701c71c0c071c0cb01c70a94071c02101c71b44071ce1701c71014071c0df01c736cc071c03d01c7384c071c73701c71054071c74d01c70664071c00501c70144071cd8b01c70234071c40b01c71a24071c07301c70adc071c21701c708cc071c1af01c70854071c02f01c73dc4071c0d701c70b74071cb5701c73884071c1f701c70574071c0e101c721dc071c8c901c70a24071c28101c715e43234051808a0146218805180a202e2070c19101c305740d240b1802202c60588b5e81bf365406fc199054d033610b80cd846603360d780cd800a03366de80cd8336033606680df84ce037e06c80df834a037e0ae80df81ae2d5a06cc12b01b3085406cc21701b30b5406cc19b01b308cc06cc1af01b3099c06cc00501b32dbc06cc04501b30b9406cc4b101b3066c06cc0d901bf034406fcb6901bf04bc06fca3b01bf035c06fcb5701bf1d0c06fc5ff01bf218416840d9896211fa066cb5f0181031e06380cd868e0342063c343018f12c4063c347018f13fc063cb5b018f0d0c063c347018f2dbc063c011018f0334063cb67018f066c063c161018f12c4063c3c7018f138c063cb71018f034c063ca97018f02ec063c567018f2d94063c425018f1514063cb57018f1d0c063c0c701b30c0c46340d396e2034e00880d38126034e5ab80d3807e034e2fb80d38a2a08f2066c4b1019b0334069c4ff16b5033627180cd96e2033626980cd82c2033606980cd819a1482069c4d30a05033e3dc80cf90e21172066c011019b2a5c066c093019b035c5ab40c782ba0ae205dcb69017712c405dca970177239405dc2e50c5102e606b8b56816704a4059c12701670fc40e9405380a6381a058cb6f01630ba4058c01111b900ee137810680632dbc018c03b00630bc4018c42b006310a4018c0b100632b6c018c505006300ec018cb6f006302c4018c2f1006300c4059c33b0167091c059c80309ed00c60188b6e80772d7c01dcb6f0077109401dcb650077053401dc03b01670b94280408596de021617281f0807710a401dc0b1007710ac01dc03b010b119c042c425010b2d94042c15d010b2d5c042cb71010b2b74042c469010b2a9c042c1b3010b2d6c042c00501ad00ee058803b885200ee5af803b96de00ee05c803b804e00ee5ab803b816600ee212803b96ca00ee0a6803b96d200ee042803b869600ee5ad803b8076035a05ccb5f017310c45b440b380da2d7a058ca0b016310945b240ab96b602ae0df80ab835a0f3a04fc2bb03250236396808d8e5e023670f808d9c1e0236381808d856e2402044cb5f01131ecc044c43901132074044c16303b9020e5ad808381be020e18b829c80af015c5b8407f9b7a01fe204807f8e4e01fe26a807f8cb63842039c77700e71dec039c8c51d91008e011807396b601ce5af8073810601ce5b4807380da01ce0448073811a01ce54b807380fe01ce12380738d0201ce5ab807380ce01ce0268073892601ce5b2807395c201ce039809f8f9a027e244809f861e027e193809f96de027e008808f8e020bca033c597021100b65ad802d80da00b601f85f680472d7c011c2470047020c011c4d900472dc4011c08900470234011ca9700470034011c245004708fc011cb690047197c011c333004713fc011cb6f00470044011c023005b0b94016c02d00cf0574033c92100cf17bc033c4d100cf1d2c033c8b100cf078c033c56100cf027c033c5b300cf117c033cb6700cf15a4033c4530c9500b65af802d848e00b6046802d811200b65dc802d848a00b611f802d866600b65b7802d89fe00b6011802d89b200b65b8802d801a00b65ab802d807e00b600f802d8ac2118a00fcb57003f0b9400fc067003f078c00fc2cb003f22c400fc02d003f007c2f74089811a022654b8088811b2dbc046c08d011f3884047cb5b011f091c047cb5f011f0044047c083011f3dc4047ce07011f) (ReplayFast.packedGroup 6 0x1ac058c1d5016312147694055865601560bc805586160156494805587e20156302805582b2178a027cb69009f023c027cb5f009f03bc027c227009f12cc027c8eb009f2a4c027c09b009f2dc4027ca95009f008c027c067009f013c02acadd00ab10ac02ac46300ab1fd402ac56500ab128c02ac5e500ab1f940a0404f96d2013e03e804f81de013e0bd804f84c6013e113804f8dfe013e02a804f9252013e264804e815b2d7c04b409b96be026e5b4809b812e2d6a047c045011f090c047c2f1097101765b4805d89c20176077805d82f6017637f805d940601765b2805d91020176249805d93f201764f6805d907e017640a805d86ae01763eb805d8012017203cc2e500f333f403cc2b3098500860078021800a00860e38021804206ca033c06700f303045af406780362dba030c69516d100ee73f803b808a3a02014c2430045008637f860a803b0074010cb6f00430084014c02900770bc401dc22100772d7c01dc4b100771edc01dc3c70077028c01dcb5b007717ec01dcb7100772dbc01dc0d300772a5c056402996de00a60638029867600a62178029808a00a62fd83c680432dbc010c01d00430bbc010c06d00430bc425c401d8486008a002cb6f000b001400ec01b003b03045af4005816200165b3800596de00162698005800a007601d801d96be0076006801d80220076036801d8042007600e8029884a00a61e68029840e00a621e802996ae00a60258029809a00a61b78029821600a61e7802980ce00a60738029816600a61a4802986b600a61cd8029877600a61da8029813600a63588029847e00a6156802983a200a60bf8029842600a62608226803b02c400ec061003b2dbc00ec03b003b2d7c00ec021003b2da400ecb67003b134c00ec167003b00a400ec7ad003b223400ec5fb003b013400ec01d00f30ab403cc12900f3010c03cc5e700f32dc403cc16900f3131c03cc55b045500865b4802196de0086058802196ce0086269802185ca008628080218076008673f802196de0086030802196be008600880219c0e00866de8021824a00863ae80218546008603680218e0600866738021819600861528021804201e636880799c2e01e606f80799b6601e601e80799c2601e639b807989aa01e66d68079920201e670780798e5e01e620580798d1201e65b28079940601e6066807996e201e606c8079875e01e625d80798de601e67108079871a01e6393807990ce01e603c808f9c92023e3a7808f91fa023e06d808f9dd2023e773808f9206023e036808f96de023e008808f800a023e340808f811e2d5a06dc0b101b73bfc06dcb6f01b700ec06dcb5f01b701b406dce7f01b7018406dc01101b7381c06dcdbd01b7049406dc75d01b70a8c06dc70301b7339c06dc0cb01b70a9406dc02101b71b4406dce1701b7101406dc0df01b736cc06dc03d01b7384c06dc73701b7105406dc74d01b701cc06dcf7101b73f3406dc23301b7085406dc02f01b70f8406dc1931fbd01e65b88079807601e65af8079875e01e6030807996de01e61728079802201e6058807996ce01e62698079814601e6437807995f601e6123807985f601e65ab8079844e01e610c807981ee01e60508079844a01e6349807980f2036e2c280db8af2036e0f380db84d2036e13680db8cd61e7206ccb6f01b30b9406cc0b101b32d9c06cc4d30a0903365b780cd816203365b380cd9ee2033603080cd807603365af80cd8022033670380cd80da033673f80cd9f9a033626980cd9b7a033611980cd842a033601780cd824a03360b380cd8052033621c80cd8f5a033610280cd96d203363e580cd8f9e033617280cd89aa033619f80cd8b56033611380cd8982033603a80cd9fbe033628080cd86f6033672480cd852a064a03cc12b0c6d00ee5b7803b85e200ee022803b84860cea014c07b005301e4014c029007502e601f817280c3018405cc2e516dd0186066806196ae01865b78061817201865af806182ba01863a18061816201865b380618022018626980618126018649080618176018606e806196ca01860308b70819b02e4066c2ef019b0014066c03f0bed02e617e80b996de02e616d8346807700ec07e40b196de02c606680b196be02c610b80b1846602c60d780b1800a02c605880b980da02e2058c2e501630334058cb5f016302c406cc21701b308cc06cc1af01b3001406cc21501b3036406dcb5701b703e406dc15d01b7038406dc2d501b7006c06dcfcd01b7038c06dc31901b7152406d40e383263f7a06dc2cd01b7097406dc5ef01b503665af80d982c2035a066c0cd16dd033e2648662819b0bc4066c045019b090c19d40b196de02c606680b18162033e17e80cf8636033e18a80cf862e033e5af80cf801a033e26980cf85ca033e01180cf845e033e11480cf8baa033e1e480cf96ca033e28280ce819b2dbc066c0e3019b2d7c066c011019b381c066c0b1019b134c066ce7f019b033406cc21701b308cc06cc1af01b3085406cc0ed01b32d5c06cc25f01b3057406cc0f901b3038406cc02701b30b5406ccf7101b30b9406cc0d901f7141407dc54901f7088c40840ed800a035a071c0450c21036609280d98eba036615180d999ce036638180d98196036615280d98042036606f80d99b6603661f580d99c2e036636980d99c9203663aa80d98e9a)) (q (ReplayFast.packedGroup 6 0x1960d7806584ee019611b806583fa0196493806589a6019603481f8804b2dbc012c011004b1dbc012c2e5004b202c012c811004b2da4012c01b004b197c012c227004b05ac012c045004b0034012c549004b008c012c071004b3dc4012c065004b12c4012c591004b02f4012c22f004b024c012c477004b009403dcb6500f717ec03dcb5700f7002403dc6ff00f7124c03dc52f00f7021c03dc01f00f722c403dc1cd00f7075c03dc20100f7057c03dc56100f7055403dc15100f721d403dc7d30b8901966de806596de019617280658a92019629880659dfa019600d806580220196408806596d2019632f806580da01960388065808a019601180658a52019601d80659c0e019620280658ede019672480658e8201963a680659b1601961288065854601962df806589aa019637080659c2e019639980658ea60196344806580e60196405806589a2019611380659fbe01966738065801a019603e806580ca01ee3e1807b8f9e01ee3d6807b80f601fe1ab807f8e0201fe003807f8f1a01fe5ab807f904601fe01f807f819e01fe6ba807f80fe020603b808182ae020604d808199fe09fa03dcb6f00f7011403dcb6900f7006c03dc65f00f7004403dc81100f7134403dc03b00f7381c03dc40500f71dbc03dce4900f71d0403dc74d00f7362c03dc06d00f7094403dc2a300f716fc03dc4d500f71b8403dce1700f71ccc03dc75300f71a2403dc07300f714a403dc07100f70b9403dc54900f714c403dcefd00f736f403dc07d00f736c403dc03d00f7384c03dc72d00f71d4403dc86700f702d403dc00100f7008c03dc45300f71f6c03dc22700f73f3403dcfdf00f7339c03dcfb100f70a4c03dc3fd00f70e2c03dcef500f71a2c03dc08100f71bfc03dca0300f7124c03dca7b00f7073403dc0ad00f735f403dcd9300f736b403dc90100f7383c03dc72700f71d3c03dc8fd00f70f8403dc38100f71dcc03dc16500f71d2403dc6af00f71afc03dc07b070502b600480ad8a96185203dced300f70ff403dcefd00f73b1c03dc32300f7052c03dcef100f721fc03dc76300f701ec056c771015b3dd4056c52d015b3dcc056c421015b2414056ceed015b3b5c056cec1015b3aec056c249015b06bc056c79b015b18b4056c237081d02067e680819f6202066c5808195c20206379808190460206412808182ca02066ba8081999e0206040877280ff2dbc03fc04500ff2da403fc01b00ff197c03fc01100ff204403fc4d100ff00ec03fce0700ff1dbc03fce4900ff362c03fc06d00ff135403fc52900ff0b9403fc54900ff14c403fcdbd00ff3dc403fc02300ff114c03fc7db00ff202c03fc22700ff3f7c03fcce700ff003403fc4f100ff0d5c03fc00700ff27e403fc07700ff1e3403fc2d300ff185403fc09b00ff182c03fc82500ff1e6c03fcccf00ff20ac03fc93300ff029c0e0406596de019600d80658022019601d80659fbe01965b4806580fe019203ecb6f00fb006c03ec01100fb00ec03ecfdf00fb2da403ec07d015b009403fc07f015b27e4390408f96d2023e008808f82d6023e3fc82f280ff1f6403fce0700ff01b403fcce700ff3f3403fcfb100ff2da403fcd8b00ff21dc03fc81d00ff206c03fc81900ff059403fc78d00ff333c03fcd7500ff1dcc03fc38b010101c617280718a92130a024c07f00930124038c071011f1f5c5ad404980fe012654b804996de01263eb80498092023e77e808f89a60b8a03fcb5f00ff023c5b7404996de01266c5804996b601260cc80498732012612680498eba012615180499afa01266c980499b6601261f580498c7a012670c80498da6012671080498e66012620a804996d2012600e80499b7a0126036804999ce01263818049856e012648080499c2a01263968049881601263ad804981960126153804980fe01261be804980e60126038804980a6012670780498e4e01260dd804986ea012654b80498a520126002804980ce012601d804991fa01260148049809e0126191804980ba01263f080498fbe01265498049952a01267b88049871601261a280498f060126087804996ca0126768804988d2012602480ad91420592038c06d00e30014038c06700e32da4038c02900e30174038c7e100e321c4038c60b00e3180c038c34500e32d94038c36900e30134038c0710215026e0ef809b8ff6026e033809b9f9a026e7d8809b96d2026e1ab809b8e02026e4fc809b96ae026e379809b810e026e02d809b82ca026e3b9809b8702026e2e9809b87aa026e18f826080f3362c03cc72d00f31cbc03cce1f00f3383c03cc19900f30a9c486404f81de013e259804f809e01e617280798a92130a02ac5d516c9013e172804f81de013e259804f917a013e5b3804f811e013e077804f844e013e259804f91d6013e04d804f800a013e5b8804f952a013e02a804f908e013e3f0804f8e36013a02ac08f00ab2d7c02acb6700ab03bc02ac2bd00ab3dc402acb6900ab01b402ac17b00ab098c02acefd00ab004402ac22700ab12cc02ac8eb00ab05dc02acce700ab026c02ac0ad00ab388402ac70300ab066402ac00500ab3f7c02ac06700ab3f3402ac19300ab2dc402aca9500ab381c02ac02300ab00ec02acd8b00ab015403cc5fb00f301e4058c22f0163013c058c0cb016336f4058caa501630a9c058c3450163) (ReplayFast.packedGroup 6 0x2d6c012c81d004b1f04012cb65004b021c012c56108c50026003800996de0026008800980360026018800985fe0026297800996ae00265b48009940a00265708009903a00b2003cb69000f2dbc003c011000f0114003c01b000f0f1c003c247000f08bc003c00d000f1f2c003c227000f001c004cb5700130574004c81100131344004c0a100130024012c65f004b0b94012c357004b0124012ce1f004b00cc012cb71004b0cb4012c66d004b2d94012c02500ab2d9c02ac4d300ab0dbc02ac22900ab10f402ac0c300ab075c3f4403396de00ce01d8033802200ce003803396ae00ce0ae8033801200ce3b780339c9200ce0228033803600ce1e380338f9600ce703803380da00ce67380338f5a00ce1138033848e00ce0198055814a015642580558152015622b805589aa0156128805585460156152805585d601566d680559b1601562df80559b62015632a80559c26015603c80558ea201564338055845e01566de80558da2015670b80558e6e01563a980558d12015605a80559202015670780559022015602480559c3e015639380558e9e015647e80558646015677b80559d8e015620280558eaa01563a6805580e6015626880558142015632f805586ae01561728055871601567d8805582d601567b880559f9a015600680558a52015602a80639046018e55380639aea018e0b28063854e018e10880638866018e48580639de6018e1c08063886a018e39480638d7e018e1c180638bb2018e269806386de018e11480638186018e231806383ae158202acb6f00ab006c02ac01100ab011402ac3c700ab091c02ac7cb00ab089c02ac00700ab2d5c02ac15d00ab204402ac00900ab012402ace1f00ab1f0402acb6500ab175402acb6700490126413804989c22b82004cb6f00130044004c00700132d5c004c15d00132044004c0450013006c004c3c700131f2c004c227001305ac004c247001308bc004c4e100132b84004c47b00130024024c52f0079011e02480478f52011e5b380478c06015201ecb5b007b0b9401ec319007b16f401ec5e3007b039c01ec189007b065c01ec6a1007b11cc01ec4f9013900265b78009807600267108009802200267038009808a002600d8009878e00263e580099b1600265ad8009833200261cc800980da00266738009845e00266de80098e06002600b800990ce002615b80099202002670780098e4e00260dd800991fa002619180098da2002670b80098e6600261f78009854600266be80099b2600266d98009807a002670980098e5a002620580098d12002605a80099dee00262028009882a00263a6800980e600260008009848e0026113800989c2002657080098c1600260028009800e00265ab800982ba002626880098142002640880098f5a00267b880099f9a00265b88009954600261ab80098012011e087804796ca011e76880478c06011e02380638fc2018e2ee80639c92018e07a806389aa018e10880638476018e21980639de6018e21a80638756018e0c98fde800f2dbc003c011000f0114003c01b000f0f1c003c7cb000f089c003c06d000f05ac003c247000f001c031ca7700c72b84031c06300cb2d6c032c02100cb1a04032c4d100cb14bc032cb7100cb2a8c032c06505c9018e5b780638036018e0228063878e018e003806394ee018e570806388f6018e0a48063844e018e0b58063848e018e11780638de6018e5b880638a92015e5b88057801a015e172805780b6015e19f8057845a015e037805783ae015e2b0805788b6015e22f80578b72015e18f805781321fca003c00700af20ac02bc16b08b9001e5b78007808a001e1e380078f96001e1138007848e001e270800780da001e5b780078022001e00d8007808a001e1e38007848e001e3e58007844e001e003805780ae018e70f806396b6018e117806385ca018e02d8063807e018e0b58063801a018e57080638f56018e379806388f6018e5b880638a92018e297806380d2018e1b3806389a2018e3ec8063818a018e0ae8063806a018e409806383b6018e3d1806380c601c604b8071815e01c627c807188c601c600a807189b601c60378071863a1582034cb6f00d3006c034c04500d31bcc034cb7100d31524034cae100d311ec034c3c700d31f2c034c7ab00d3197c034c7ad00d30034034c35700d315a4034c5b700d30cbc034c5b900d30c74034c56100d30dbc034cb6700d307fc012405782d6015e01080578d02015e270805789a2015e2978056800f2dbc003c045000f0f1c003c247000f08bc003c2e5000f033c003c7cb000f00fc003c227000f001c034c06900e311245ad406996de01a60228069802201a61e38069848e01a6117806985ca01a606780698f9601a6036806982d601a61138069807e01a604a80699c3e01a603480718ede01c603b8071840e0092034cb6f00d30114034c01100d30f1c034c24700d308bc034c7ad00d3062c034c18300d301a4038c08f102501a616980698f1601a6269818480cb0524032c45300cb0bec5b3402596d200965b780258036009632f802580220096022802590220096268802585ca00963ed802588a60096012806596e201963578065954e0196491806590ee019626c80658de601963c680658bca0196123806584060196539806594f601961ab8065866a019624a80658482))) (q (q (ReplayFast.packedGroup 6 0x2d94005ced10017002c007c097001f0374007cb5b001f3884007cb71001f064c007c005001f1c0c007c199001f032c007c2b7001f0a9c007c009001b1b7c035400b800e002e5b7800b808a002e446800b8872002e3e7800b8f86002e54b800b812e002e0bb800b96de002e172800b80b6002e036800b807e002e768800b96ca002e003800b952a002e155800b89aa002e724800b9b7a002e6c5800b8076002e7ef800b80ce002e7e6800b80a6002e54b800b99ce002e006800b96b6002e002800b8e06002e0cc800b9256002e05c800b8366002e1a2800b8c62002e0a7800b827e002e0e8800b80de002e350800b9dfa002e083800b831e002e042800b83b2002e0a9800b9186002e0c9800b8d66002a004c3ef00130a8c004c6d500131b84004ce1700131ccc004c75300131a24004cdb100130fa4004ce1300131cb4004c7510013219c004c0b500133bd4004c40500131d04004c74d001301cc004c00100132404004ce0f00131c9c004c74f001323f4004c32300131a1c004cef10013086c004c5dd001310d4004c2ab001308ec004c36100133b641d5400780da001e5b780078022001e00d8007800e0026004800f96e2003e43b800f96b6003e0078015911e00565b4801582d6005600a801985fe0066502801996ae00665708019967a006626b8019891200660f78019905600662328019822e035a00acb6f002b003c00ac011002b005400ccb69003301b400cc16b0033006c00cc00900332dc400cc3af00333dc400cc0070033223c00ccce7003321dc00ccb5b00331c0c00cc3ef00330a8c00cc03b0033381c00cc4050033388400cc86f0033392400cc74100331d3400cc4d5003317ec00ccfcd0033003400ccd8b0033089c00cc1990033091400cc23f003316fc00cc21900331b8400cc8110033134400cce1700330cac00cc733003302ac00cc75300331a2400cc0730033006400fcae1003f2cf400fcb41003f07bc00fc667003f3d9400fcb67003f3bfc00fc5cf003f0e7400fcfdf003f36f404f4019861600665ad801985ca006637f801994060066249801989ea00665b28019821600660c48019832e006614780198c0a00663508019820a006607380198626006608f801988ca00660f1801987960a7a00acb6f002b006c00ac009002b2dc400ac011002b2da400ac3af002b003c00acf71002b001c00ac88f002b01b400acce7002b21dc00acb5b002b1c0c00ac3ef002b0a8c00ac03b002b381c00ac405002b388400ac86f002b392400ac741002b1d3400ac4d5002b17ec00acfcd002b011400ac00d002b005400ccd8b0033089c00cc199003316fc00cc0210033138400cc6e10033204400cc4d100332b8400cc60b0033385c00cc32b0033022400cc47b00332d0400cc733003307bc00cc6670033178c00cc08300333d9400cc75300332d9c00cceff0033173c00cc18f00331a2400cc36f00333f7c00ccdbd00330e7400cc073013d00565b7801580220056007801596d2005600d8015801200565b88015800e0056447801590ee00565ad8015800a005617f8015940a00565ab801595c200563058015967a00560d9801589ae00561e08015901600560c2801585ea2d9a007cb6f001f001c007c009001f2dc4007c2e5001f21dc007cb5b001f0014007c01b001f0114007c167001f0344007c00f002b057400ac1b3002b2d5c00ac60b002b2a9400ac0cf002b1bfc00ac7c1002b2d9400ac041002b017c494400f96de003e022800f8022003e068800f82ce003e172800f8036003e408800f9016003e0bd800f96d2003e218800f89c2003e56d800f829e003e305823080132dbc004c009001f013c0074009800e0026004801590d200565ad8015800a00565b780158022005600d801580da0056018801585fe0056297801596ae005625a801595b600563058015836600563d48015892200560d085f6801f001c007c009001f21a4007cb5b001f0014007cb6f001f0044007c045001f008c007c01b001f0084007cb69001f011c408400996de002600380098036002600a80098012003e5a1800f896a2b82004cb6f00130044004c015001300c4004c52f00130024007c813001f1cec007c811001f0574007cb57001f05ec007c549001f0b94007c045001f008c007c007001f006c007c00f00331de400cc03500332b8400cc039003311ec00cc0a7003307ec02b401596de0056008801580120056408801582ba00565ab8015902600560bd8015818a00562a4801585ca005602280158046005600380158bf6005600d801580da0056006801580420056007801596d200565ad801582d6005643b80158a5e005601a801581aa005601c801580b2005604b8015817e00562318015815e005600f8015802a006600c802580de00962b0802583ae0096167802585960096045802584ca0096135802581e6009609e802581e2009609c802582760eb2004cb6f00130044004c0450013008c004c00700130024012c04f004b2da4012c16b004b14bc012c025005b2d5c016c093005b00b4019c47b0067207401e402d96d200b65b7802d803600b6570802d8dfe00b624981c6804b2dbc012c06d004b2da4012c16b004b14bc012c01b004b001c012c5fb004b0b94012c549004b22c4012c1e3004b075c012c045004b008c012c00d004b00fc012c0d7004b) (ReplayFast.packedGroup 5 0xc4001c80500070424001c003001f0324007c0b7001f003c009cb7100270144009c5af00271544009c0eb002707e4009c5ff00270bd45b3400f8ace003e042800f86ca0832001c0c5000700fc084400196de00060038001952e00060008003812e2d6a000c00f00032d94000ca0300030934000c75d00030a8c000cb6f00030074000cdbd00030114000c51f0003001c000ca95000300ec000cfdf0003019c000cfcd0003002c000c16d0003058c000cf71000300a4000c05300031014000ca97000301b4000cce700030014000c70300030664000c0cb00031b54000cd7d00030a9c000c0df00031b44000cdb3000318f4000ce170003384c000c73700031054000c74d0003004c000cb7100031d9c000c389000321bc000c46900031dcc000c89d00030d14000c1b30003362c000c00300031f84000c09100030234000c8eb0003383c000c40b00031a24000c0730003005c000ce210003000400ac037002b035c00ac4e7002b005400cc0e90033069c00cc84f00332d5c00ccb6f00330b9400cc14f003311f400cc8a900332d9c00cc1f900330b0c3494017800e005e54b8096800301b4000c19900031c0c000c007000300ec000c0530003339c000c001002f00fc00bc0d7002f05cc00bc13f002f154400bc6a1002f0b94260401396de004e0038013952e0392000cfb100030e04000cb570003362c000c01700031c9c000c867000306ec000c0b5000323f4000c00100273b1c009c3230027242c009cef700271354009c01300330cdc41e400f96de003e008800f808a003e005800f800e003e54b800f80da003e212800f801e00663e5801980960066051801989fe00665ab801996e200665ad80198ace1a02007cb6f001f00a4007c00f0033013400cc00700330ab400cc4c900330b9448e40159ec600567b28015806e00560178015936e00563408015824600563f085d0801f001c007ca97001f025c5ad400b8052002e005800f940a003e02e800f8016003e501800f96de003e022800f8f5a003e2fd800f81a2003e014800f96ca003e00780148017001c005cb6f001701d4005cb6f00170114005c7ad001717ec005c0d10017001c005c06700173dc4005c02900172a5c005c00f0017002c00cc01500332d9400cc469003303745b84015808a00564468015800e005654b80158562005604b8b5a80172dbc005c04500172234005c00700172a5c005c00b002b0ac400ac09716b5003e09480428017001c005ca9500170aac005c4d500173924005cdbd00172dbc005c04500172234005cd8b001700ec005cfdf0017019c005cfcd0017014c005ca97001701b4005cce70017)) (q (ReplayFast.packedGroup 4 0x3f7c004c06700133f34004cf710013014c004ca970013339c004cd8b00130664004c04d001300fc004c2b700132d94004ced1001302ec004cdbd00132404004ce0f0013025c004c0dd00133884004cb710013064c004c727001311a4004c009001b1d3c006c345001b23f4006c6df0055000e5b780038016000e001800d96ae0036013800d9b160036036800d8e060036673800d8332003615b800d800a0036000800d89aa0036724800d800e003654a800d807600367ef800d80ce00367e6800d9ee20036014800d80a6003654b800d812e003606e800d9c4200365b8800d83260036007800d8a9e0036158800d925200365b2800d9da2003637f800d81760036234800d9b7a0036155800d80120036065800d854e0032007c007001f2a5c007cb6f001f0374007cb71001f002c007c003001f2d5c007c027001f0574007c005001f0b94007ca95001f2a4c007c067001f00a4007c4c1001f07e4007c149001f1324007c4cf001f051c007cb67001f0ac4007c605001f1bfc007cb65001f0744007c469001f0184007c65d11d5000e5b7800385ca000e0148003800e000e03680038006003e0bb800f81ae003e0b9800f827e003e2a8800f8d421302001cb6f00070004001c2e500070114001c00700072a5c001c06d00071f2c001ca050007) (q (ReplayFast.packedGroup 2 0xe1218002800b0bc40014001800212e2001cb5f00032da4000c00700032a5c000cb6f00030004001c09716b500065b780018022000600580018006000600080058096001601f8b56800301b4000c0030003124c000c70300030014000c00100131354004ce490013001c004cb6f00132a54004c03b0013) (ReplayFast.packedGroup 0 0x16de000600280018002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x11200000100000000112000000000000100010002100000000900220102000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x11200000100000000112000000000000100010002100000000900220102000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x11200000100000000112000000000000100010002100000000900220102000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 32, 41, 45, 56, 59, 92, 97, 112, 128, 181, 184, 188, 224, 249, 252, 256] 0x11200000100000000112000000000000100010002100000000900220102000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 16 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 15) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 15 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 20 ≠ false
    have hv : Q7.OrbitH7.ext p d 20 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 46 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 45) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 45 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 112 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 124 ≠ false
    have hv : Q7.OrbitH7.ext p d 124 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 61 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 128 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
