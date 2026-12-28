import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1aa34c4a855)) (.fork (leaf 0x108175) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x16e2d459833) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1de39c71867)) (.fork (leaf 0x17e27c4b81f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xb6d66234)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b632c4d85b)) (.fork (leaf 0x14224447889) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xda19426845)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1762bc558a3) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xd5da4346)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x18628c41803) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x102145) (leaf 0x18620c21803)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xc758723e)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e639c728e3)) (.fork (leaf 0x13225c4a889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1de2bc5382f) (leaf 0x145e84506))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0xe2dbe37a)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 1 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 10 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 6 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(prev h 14 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x102a03) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x4f01e)) (.fork (leaf 0x1722d4598a5) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d239c728c9)) (.fork (leaf 0x1822844f821) (leaf 0x126645488))) (.fork (.fork (leaf 0xda19422825) (leaf 0xbfd782ee)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1c237c6b89f)) (.fork (leaf 0x16a2644a893) (leaf 0x10e615266))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1762cc4d83b) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1622bc5388f) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xdcdb224a)) (leaf 0x1de33c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19a2444688b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xda14426845) (leaf 0xbe16c0f81b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1de39c5786f)) (.fork (leaf 0x1622a453889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xced96242)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ca38c52865)) (.fork (leaf 0x1b62ec4d893) (leaf 0x118629450))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x1f63cc6d8d3)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023e4748b9)) (.fork (leaf 0x1622bc54831) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe7dc8250)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 33 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(prev h 4 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 12 6 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 8 6 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 15 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ea3646a855)) (.fork (leaf 0x1ee1dc39837) (leaf 0x12c828))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x2023e460881)) (.fork (leaf 0x1762dc598a3) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13a844))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xbbd702de)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1a22c448889) (leaf 0x1338b6))) (.fork (.fork (leaf 0xe615429813) (leaf 0xea1cc32863)) (.fork (leaf 0x17e2ec5589b) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x13d673282))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xd9dac248)) (leaf 0x1de3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c23646b8c9)) (.fork (leaf 0x13623445883) (leaf 0x130830))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17e2dc4b837) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1da3345686d)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xcad8e240)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e639c718a3)) (.fork (leaf 0x1b22844c889) (leaf 0x13683c))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1be35c678c7)) (.fork (leaf 0x1822fc5b8af) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x1288a0)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 3 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 11 7 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 7 5 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 95 [96, 91, 87] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ee3646b897)) (.fork (leaf 0x1021fc3783f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x610a212422843084)) (.fork (leaf 0x1ea2e45a895) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1d239c54869)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc357f2fc)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ae27c4c897) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1de2bc558a7) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xdfdb824c)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x19e27c4888f) (leaf 0x106605262))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1822e45a899) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1d22e454889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xe21a432849) (leaf 0xd259d338)) (leaf 0x1da3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x17e2844f81f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xce19431843) (leaf 0xb2d5e2ba)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1622b454831) (leaf 0x14685c))) (.fork (.fork (leaf 0xfa1d439865) (leaf 0xeb5cf252)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 5 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 13 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(prev h 9 6 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 0 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 16 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xfe1dc39867) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x2023fc7e881)) (.fork (leaf 0x1762d459833) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ce38c53867)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xb8d6a236)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1c23746d8cd)) (.fork (leaf 0x16224446889) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xba16c2a853)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1f63cc59873)) (.fork (leaf 0x1da2b4558a5) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xd7da8248)) (leaf 0x1a233c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x15226444809) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xce12423843) (leaf 0x19222424809)) (.fork (leaf 0x1722dc53837) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1da394668ad)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x120810)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1e6394718c3)) (.fork (leaf 0x1422644a889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x17a2d45683d) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe3dc037e)) (leaf 0x1e234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 2 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 11 3 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 94 [90, 86, 30] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 14 6 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021f43685d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x72064)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1c629451883) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11e80c)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1aa2d44a815) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1be35c4f897)) (.fork (leaf 0x1f62ec5583b) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1de2fc588af) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x10616d) (leaf 0x12689c)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1f23646a899)) (.fork (leaf 0x13e2444788b) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x15a29416825)) (.fork (leaf 0x1722dc5a899) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x2023c4748b1)) (.fork (leaf 0x1722a452889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xd0d9a244)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x11519b) (leaf 0x1378be))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xb0d5a2b2)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1622bc48831) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe95cb252)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(bitC h 53 0 2 (by decide)),(pinD h 13 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 9 3 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 0 2 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 16 3 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1aa3144a855)) (.fork (leaf 0x1021e43b875) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x85)) (.fork (leaf 0x1e62dc59893) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x14227c4c821) (leaf 0x125643484))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xbdd742e6)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x13625c49883) (leaf 0x10d613266))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x2023e440879)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xdbdb024a)) (leaf 0x1be33c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b235c64859)) (.fork (leaf 0x19626c45883) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xa212422809) (leaf 0x4207c0e81b)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x133e604be))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x121892)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d239471865)) (.fork (leaf 0x1b627c4d893) (leaf 0x11762744c))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1e22c4578ad) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0xe6dc6250)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 3 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 12 4 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(inc h 15 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x14622c41803) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xca15426845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f23a4728c9)) (.fork (leaf 0x16a2b4528a3) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x11f80e)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ea3945a875)) (.fork (leaf 0x1de2bc5582f) (leaf 0x144e82502))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x12781e)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b634c6585b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x132834))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1f22e45a899) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ea3cc59873)) (.fork (leaf 0x15e2b45588b) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xd45a1246)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1d239c71867)) (.fork (leaf 0x13e26c4b81f) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xb4d62234)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xf21d432855) (leaf 0xed5d3254)) (leaf 0x1e635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 10 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 1 3 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(inc h 17 4 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ba3646a895)) (.fork (leaf 0xf21dc39837) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1762d459893) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ce38c638a7)) (.fork (leaf 0x17e27c4781f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xb7d68236)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1a224447889) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xde19c27847)) (.fork (leaf 0x17a2ec5583b) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f63cc71873)) (.fork (leaf 0x1762bc5582b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x124818)) (leaf 0x3b06e0d019a3286208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x15224444809) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x107145) (leaf 0x1322240c809)) (.fork (leaf 0x17e2e45b897) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xc7d8830e)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ce394718a3)) (.fork (leaf 0x1722644b889) (leaf 0x11462126a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1822f45a8ad) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17e2bc4782f) (leaf 0x146685508))) (.fork (.fork (leaf 0x1021c43786d) (leaf 0xe35bf37c)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 2 2 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 6 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(prev h 14 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021f43a86d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x5b036)) (.fork (leaf 0x17a2d459895) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d239c72869)) (.fork (leaf 0x14e29451883) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xc0d7a2f2)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x134838))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1de33c5788f)) (.fork (leaf 0x1f62ec5589b) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1622bc5382f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0xdd5b324a)) (leaf 0x1de37c6784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f23646a8c9)) (.fork (leaf 0x19a2b44888d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x14227c1081f)) (.fork (leaf 0x1822e45b8b5) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1de33c5786f)) (.fork (leaf 0x1d22a453889) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x122814)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x1ea3cc728e3)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1822c457831) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x129822)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 4 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 12 7 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ba3544a855)) (.fork (leaf 0x1ee1dc33837) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x20238460881)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1822844f899) (leaf 0x124e42274))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xbcd722e2)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x12e25449883) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xee1cc33863)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x12589a)) (leaf 0x1de33c658c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1c23646b859)) (.fork (leaf 0x13623c45883) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xa212423809) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ee2dc53837) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xcbd9031e)) (leaf 0x19a32c6284d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1d2394718c5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x17e2ec5b8af) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1822c4578ad) (leaf 0x14968b288))) (.fork (.fork (leaf 0xee1cc29833) (leaf 0xe65c5250)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 3 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 103 [101, 99, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 7 7 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 95 [93, 91, 87] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 25] (by decide)),(inc h 15 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ee37c6b897)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x640a813024043084)) (.fork (leaf 0x1ea2d452895) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13c848))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xc4581300)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x16e27c4b893) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x17e2dc578a7)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1de2fc578ab) (leaf 0x144681286))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0xe05b9370)) (leaf 0x3b86f0d019e3286308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f637c6d85b)) (.fork (leaf 0x15e27c4788b) (leaf 0x107607262))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1622b41882d)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ea3cc71873)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x123816)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1d239c718c7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x138840))) (.fork (.fork (leaf 0xd619431843) (leaf 0x11a804)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x1e22c456891) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x12a8a4)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(prev h 5 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 13 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b235462855)) (.fork (leaf 0xee1cc33837) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023fc70881)) (.fork (leaf 0x16a2cc51833) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1ee39c53867)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xb9d6c236)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x16228448889) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x20238440861)) (.fork (leaf 0x17e2ec5989b) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e634c59873)) (.fork (leaf 0x17a2c4568a5) (leaf 0x141852))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd8daa248)) (leaf 0x1be3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b235c6a899)) (.fork (leaf 0x1922a444809) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xba1340e80d)) (.fork (leaf 0x1ee2e45b837) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1da3945686d)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xc9d8c240)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1e639471863)) (.fork (leaf 0x1b22644a889) (leaf 0x11562326a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1da394668c5)) (.fork (leaf 0x1822fc5d8af) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x148689288))) (.fork (.fork (leaf 0xea1cc29833) (leaf 0xe45c1380)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 2 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 11 5 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 7 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 95 [96, 93, 87] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(prev h 14 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1021fc3b85f) (leaf 0x12e82c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x79072)) (.fork (leaf 0x1722d452895) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1c629c51883) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc2d7e23c)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ae2644b893) (leaf 0x110619430))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1622bc4782f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xdf5b724c)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1be3746d85b)) (.fork (leaf 0x19e2444788b) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xee19c1b827)) (.fork (leaf 0x1722dc5a839) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1722c454889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xd1d9c244)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x14227c4d81f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xb1d5c2b6)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1822c4568a9) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xf21d439865) (leaf 0xea5cd252)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 5 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 13 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 9 5 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 0 4 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 16 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021e43a839) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xa611421803) (leaf 0x87)) (.fork (leaf 0x1e62ec59893) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1c22844f891) (leaf 0x125e44486))) (.fork (.fork (leaf 0xea1b432825) (leaf 0x11d88a)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1a626c49883) (leaf 0x10de14266))) (.fork (.fork (leaf 0x103153) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762cc5583b) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xdc5b124a)) (leaf 0x1de33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1f23646b859)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xd214424809) (leaf 0xba16c0e81b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1de39c678af)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xcdd94242)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1da39471865)) (.fork (leaf 0x1b627c4d88b) (leaf 0x117e2844e))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1fe2fc5d8af) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1822c4578a9) (leaf 0x1458da))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0xe75c7250)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 12 5 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 8 4 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 95 [93, 87, 127] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 15 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x14624c41803) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x12620c09803)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1d239464869)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xc658523e)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023846c8a1)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1822f45d8ad) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1de2fc578a7) (leaf 0x145683504))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0xe25bd24e)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b634c4d85b)) (.fork (leaf 0x19e2bc4780f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1f22e45a839) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f63dc79873)) (.fork (leaf 0x1762b4558a3) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xd55a3246)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1ee3a473867)) (.fork (leaf 0x17e27c4d81f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xe619431823) (leaf 0xb5d64234)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023f47d8bd)) (.fork (leaf 0x16e2d459893) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0xee5d5254)) (leaf 0x1e636c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 6 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 14 3 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 10 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 1 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 17 6 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xf21dc39867) (leaf 0x12b826))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1762d4598a3) (leaf 0x150e9a532)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ee39c71867)) (.fork (leaf 0x1be27c4b81f) (leaf 0x139842))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x11b806)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f636c4d85b)) (.fork (leaf 0x16224447889) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xea1942a845)) (.fork (leaf 0x1f62f45d8ab) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1762bc5588b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xd65a5348)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x13224444809) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x105145) (leaf 0x12222408809)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13d84a))) (.fork (.fork (leaf 0xde19c23827) (leaf 0xc758730c)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ce394718c3)) (.fork (leaf 0x1422644b889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1de2fc5788f) (leaf 0x146685286))) (.fork (.fork (leaf 0x108a0f) (leaf 0xe35bf24e)) (leaf 0x1e2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 93 [94, 85, 125] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 10 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(prev h 6 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 14 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x104a07) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x5a034)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d239c728a9)) (.fork (leaf 0x1c22844f821) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xc05792f0)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1aa2644a893) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1f62ec5983b) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1de2c4578a7) (leaf 0x14167b284))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0xdcdb2362)) (leaf 0x19e31c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1c23646a899)) (.fork (leaf 0x19a2b44688b) (leaf 0x103e00260))) (.fork (.fork (leaf 0xda17426845) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1722a453889) (leaf 0x13f84e))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xcf597242)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ea39462865)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1d239c728e3)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1822c457891) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe7dc838e)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 4 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(prev h 12 6 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 8 7 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 15 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b23544a855)) (.fork (leaf 0xfe1dc33837) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2023c460881)) (.fork (leaf 0x1762dc59893) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xbc5712e0)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c23746a8cd)) (.fork (leaf 0x340580a012223846010) (leaf 0x10c611266))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xde1ac33863)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x13de74282))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x12581a)) (leaf 0x1a233c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1c23646b899)) (.fork (leaf 0x19623445883) (leaf 0x1308b0))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xba1540e815)) (.fork (leaf 0x16e29c4b837) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1e23bc738cf)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xcb58f240)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1b22e44c889) (leaf 0x1368bc))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1de39c678c7)) (.fork (leaf 0x1822fc5789f) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1622bc568a9) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0xe5dc4250)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 3 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 7 6 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 95 [96, 87, 79] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 15 3 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1be35c69897)) (.fork (leaf 0x1021fc2f83f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2402803004003004)) (.fork (leaf 0x17a2d452895) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e23a4728c9)) (.fork (leaf 0x15a2a4528a3) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc3d802fe)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1be35c6785f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1da394568a5)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17e2bc5588f) (leaf 0x143856))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xe05b924c)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x19e2bc4888f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xde1ac1782b)) (.fork (leaf 0x1822e45a839) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f63d479873)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xd2d9e33a)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1be2844f81f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xb355f2bc)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1822c456891) (leaf 0x1468dc))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x12a824)) (leaf 0x1b635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 5 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 13 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(prev h 9 7 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 0 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b235462895)) (.fork (leaf 0xfe1dc39837) (leaf 0xf15db256))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023fc78881)) (.fork (leaf 0x1e62d4598a3) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1ee39c63867)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xb956b236)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1a224446889) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xb615429813) (leaf 0xea1cc2a853)) (.fork (leaf 0x1f62f45d83b) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e638c59873)) (.fork (leaf 0x1da2f4568ab) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xd85a9248)) (leaf 0x1a233c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19226444809) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1722dc4b837) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1da3946686d)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x120890)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e6394718a3)) (.fork (leaf 0x1722644a889) (leaf 0x114e22442))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1ba354668c5)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0xe45c124e)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 2 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 11 4 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(inc h 14 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1be3646b897)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x73066)) (.fork (leaf 0x17a2e45a895) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x15629c51883) (leaf 0x128649276))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11e88c)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1be36c6789f)) (.fork (leaf 0x13e2644b893) (leaf 0x110619268))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x17e2c45782f) (leaf 0x14267d284))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0xdedb624c)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b23544c859)) (.fork (leaf 0x15e2444788b) (leaf 0x105603262))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xde19c17827)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x2023c4688b1)) (.fork (leaf 0x1d22a452889) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xd159b244)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x14227c4d897) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xb155b2b4)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1e22c457831) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe9dcc252)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 13 3 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 9 4 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 0 3 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 16 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021e43a869) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x7)) (.fork (leaf 0x1e62ec598a3) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1822844f891) (leaf 0x125e44274))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x11d80a)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x16625c49883) (leaf 0x10d613424))) (.fork (.fork (leaf 0x101153) (leaf 0x2023f44087d)) (.fork (leaf 0x1f62ec598ab) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0xdbdb035e)) (leaf 0x1be33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1f23646b899)) (.fork (leaf 0x1962ac45883) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xd212422809) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x16e2bc53827) (leaf 0x13466127c))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xcd593242)) (leaf 0x1da3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1da394718a5)) (.fork (leaf 0x17627c4d88b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x17e2ec5789f) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1622bc56831) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0xe6dc638a)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(prev h 12 4 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 8 3 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 95 [93, 87, 79] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(prev h 15 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x18622c41803) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x11620c05803)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x11f88e)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x116a2b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13583a))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1622bc568ab)) (.fork (leaf 0x1822f45d8b5) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3545a875)) (.fork (leaf 0x17e2bc5388f) (leaf 0x145683286))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x12789e)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f636c6985b)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xee1cc1b833)) (.fork (leaf 0x1722d44c839) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f63dc798e3)) (.fork (leaf 0x15e2b45582b) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xd4da2246)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1be27c4d88f) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe619431843) (leaf 0xb5563234)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x2023f47d8dd)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xfa1d432855) (leaf 0xeddd4254)) (leaf 0x1e636c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 10 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 1 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 17 5 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ba3646a855)) (.fork (leaf 0xf21dc33837) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ce38c63867)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xb8569236)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1c23746d8d5)) (.fork (leaf 0x14224446889) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1a233c2884f)) (.fork (leaf 0x1f62f45d89b) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f63cc69873)) (.fork (leaf 0x15a2ac5288d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x124898)) (leaf 0x1de344678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19224444809) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x15222414809)) (.fork (leaf 0x17e2e45b837) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16a2b452825) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xc8589310)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ce39471863)) (.fork (leaf 0x1b22644b889) (leaf 0x114621440))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x144858))) (.fork (.fork (leaf 0x1021c436869) (leaf 0xe3dc024e)) (leaf 0x1c234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 2 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 103 [104, 101, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(prev h 6 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(inc h 14 6 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021f43a83d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x5d03a)) (.fork (leaf 0x16a2cc52895) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e23a4738c9)) (.fork (leaf 0x16629451883) (leaf 0x13b846))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xc157b2f4)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1ea3545a895)) (.fork (leaf 0x1762ac4d83b) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17e2c45788f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xdd5b3364)) (leaf 0x1be33c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b235464859)) (.fork (leaf 0x19a2b44680d) (leaf 0x131832))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xda19416825)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x2023c4778e9)) (.fork (leaf 0x1622a452889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x122894)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3343685d09e13826c4901a) (leaf 0x13783e))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1ee3cc738e3)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1e22c457891) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1298a2)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 4 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 12 7 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 77 [78, 79, 73, 93, 109, 13] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ea35462855)) (.fork (leaf 0x106a0b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x5)) (.fork (leaf 0x1e62dc598a3) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1c22844f899) (leaf 0x125643274))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xbd5732e4)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ba3546685d)) (.fork (leaf 0x13625449883) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x2023c440871)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x13e675282))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xdb5af24a)) (leaf 0x19e32c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f23646b8c9)) (.fork (leaf 0x15626c45883) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xd212423809) (leaf 0x13e25c0f817)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x121812)) (leaf 0x1ba3346588d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1d2394718a5)) (.fork (leaf 0x17627c4d893) (leaf 0x11762726c))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1a233c668cb)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1622bc56891) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0xe65c5388)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 3 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 12 3 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(prev h 15 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ee35c63897)) (.fork (leaf 0x12622c41803) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e23a472869)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0xc4d82302)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1de39c578a7)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15e2ac4782f) (leaf 0x144e82286))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xe0dba24c)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1be36c4d85b)) (.fork (leaf 0x19e27c4788b) (leaf 0x10760740c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1722d454839) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1762bc568ab) (leaf 0x140850))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x123896)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1d239c718a7)) (.fork (leaf 0x1be27c4d897) (leaf 0x1388c0))) (.fork (.fork (leaf 0xd619431823) (leaf 0xb4561234)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1161fb)) (.fork (leaf 0x1622b448831) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0xecdd2254)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(prev h 5 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 13 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 1 2 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 17 3 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ea3646a895)) (.fork (leaf 0x1ee1dc39867) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2023fc60881)) (.fork (leaf 0x1e62d459893) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xba56d236)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1a228448889) (leaf 0x133836))) (.fork (.fork (leaf 0xe615429843) (leaf 0xda1ac32863)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1418d2))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xd95ab248)) (leaf 0x1be3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b235c6a859)) (.fork (leaf 0x11e23445883) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e2dc59897) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13e84c))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xca58d240)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e639c718c3)) (.fork (leaf 0x1722844c889) (leaf 0x115623444))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1822fc5d89f) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x148689510))) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x128820)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 2 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 11 6 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 7 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1b235c63897)) (.fork (leaf 0x1021fc3785f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2102202402803004)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d239c64869)) (.fork (leaf 0x1c62cc51883) (leaf 0x12964b276))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xc357f23c)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x16e27c4c897) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1f636c5d89b)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1de2c45782f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0xdf5b736c)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f63746d85b)) (.fork (leaf 0x15e27c4888f) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xda1ac1682b)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee3d479873)) (.fork (leaf 0x1d22c454889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xd1d9c336)) (leaf 0x1ba3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x17e2844f897) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xb255d2b8)) (leaf 0x2023045c8a1))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14d693524))) (.fork (.fork (leaf 0xf21d439855) (leaf 0xeadce252)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 5 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(prev h 13 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(prev h 9 5 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 0 5 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 16 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12d82a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x4e01c)) (.fork (leaf 0x17a2e45a8b3) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1f23a4738e5)) (.fork (leaf 0x14227c48821) (leaf 0x126645274))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xbf57723a)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10de14426))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1da3345688d)) (.fork (leaf 0x1f62ec5989b) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17e2c4578a7) (leaf 0x142854))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xdc5b1360)) (leaf 0x19e32c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1b235c4c859)) (.fork (leaf 0x15a2444688b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xba14426845) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1de39c6786f)) (.fork (leaf 0x15229c52889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xce595242)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ca38c62865)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11862926c))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1ee3cc6b8d3)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023e4748d9)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0xe75c738c)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 90 [89, 92, 94] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 4 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 12 5 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 8 5 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(prev h 15 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x18624c41803) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x14620c11803)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1d239454869)) (.fork (leaf 0x16a2b4548a5) (leaf 0x12d653278))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0xc6d8623e)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x17e2ec578ab)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15e29c4782f) (leaf 0x145e84286))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0xe2dbe24e)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f636c6585b)) (.fork (leaf 0x12223c46889) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x20230440841)) (.fork (leaf 0x17e2f45d89b) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1762b45588b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xde1b43582b) (leaf 0xd5da4246)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1de39c718c7)) (.fork (leaf 0x1be27c4d81f) (leaf 0x11f637270))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xb6565234)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x150699530))) (.fork (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xee5d53a8)) (leaf 0x1aa34c62895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(inc h 6 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 14 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(inc h 10 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 1 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 45 6 (by decide))⟩⟩,⟨⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(prev h 17 6 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x247c48e8a3885830fd41f442af922a28aa150c59501fa164a14fc54102c90a763018530850f275c143429b8baa176451c42999cae0d7c72c429192ca0e02147c7b3154a1ec2146c77b15ae1de2145ceab030e3ab2143c5590cad03260648164850b228c42042839292254451482f307050a062e38abb0b9109fe3dc87bb147109ae063816484cf164c55d859084cb1c943d44263828e0592130cca50382329a12fc7ab15ae1ea212ec6db0d6101c603884bf1449096e3a287090ef509660b282370e3e1ec201eca2906560ccc01e835b02c5095e23285d70b3504ce41c8133107d095608e834884a717b42f9821a84a315542e342438e5220e2120c84115aa20fa11fc66f046d08e63d68ad30f6108de3de87b702c908ce23287bd0efd08c6420883f15aa088c51582ef07d508b617f8229881a0f82113c899114a28e2111c41113b6289210dc8490435088644688871471087e16682b7043b0a4c14a815c840f081c410821b909a059210bc5cb042a28ac17f83b5071508562e88ab70b9502ee2548a1f0176084e06e80df02c508464dd83e684131f6c3ef8160840f207409c8820840b0a2c143815c84073b3476e41a5834a343a100c1a51a1907fe0d28d0a83fb069468441fb834a341a060c0c1183907d60608c1a83e7030460c41f18182305a0f5c0c1182906460c88c0e83d3064460641e78322302a0f2c1911811078e0c88c068327064c5f841e183262fba0efc19317d907760c98bea83b7064c5f441d9837e2e3a0ebc1bf171907560df8b8a83a706fc5c441d1834e2db20d9c1b316b9073e0d98b5a836b06d45a741cb836a2d320d0cb3f0396068459841cd83962cb20e1c5d1154a173a0dbc54f0b9d06be2e9853f0b3106a60698a20834b340c0008d0483372fcc2a38bf483272f940b88be68323300c602811f8ab61574512811f1455063e5f98a6917e9032e60f857b184103066088175182501ee5dc80c11775002e0058bcb17722eec065800b037606fc5e5807b16fe2e3c5d0800b179a2ea45d940cb9726298c5ca407b97762ee45ba8a5716ed002e0e6807b037e2e440dd8b83036e2dcc0d98b63019606440c9819b034a063c0058edb1db22bca005c00b1601063e0c78b0e834b06a458c419b834a2c9a0c9c19b166d06460c88b46819706bc5aa407b837e06ec0d381b3036a2e945d38b93172a2e3c5bf8b8116ea2ddc5b78b5d169e032c0d08193165e2cc45958b1f00f62c72065cb3f16722cec06581c2839b2ea45db41cb83962c6c0b38b1c8397064c58f41c389ea28820dfcb8502e62e1a0ddc1a7036e2dc20d3c1bb037e069c0d0819316822d0c59d8b2f16622cac58f8079163906fe0da8b50837706cc5af41b7836e06d40d78b52836f06cc5b041b59692000c5a541b396ae05a45ac41af8322069c5a241918336064459a419b834a066c59241a58352069458b41a9835206bc76c8ed715e106be0058afe8353063c58641a783220684599419183360644591419b834a066c58a41a5834a069c76b8ed515dd069e0058afc834b063c58541a18322064c590419183360644589419b8336068476a8ed315d906860058afa8337063c584419383222c440c9819b1da23b3c574419b80162bda0c9c18f160906460c881931da63b44575419380162be20c8cb07031f286c581400b942e2bd2004c009153a002a0c4c0091536002a0c3c0091532002a0c2c009152e002a0c1c009151a002a003c00914fe002a002c0051492001a0bac005148e001a0b9c005148a001a001c0051486001a000c0011482000a0b8c001147e000a0b4c001147a000a0b3c0011476000a0b2ca1d143228d20b1ca1b142e28ca0b0ca19143a28c20aeca17143628ba0adca0500150566501800a82af27ec005415593c2002a0a9c9dd0015053e4b4800a829322f400541478e82001a0a2c73f000d04fe39e8006827b1cec00341398e72001a09ac737000d04ce39a800682571ccc00341298e62001a093c6ff0005049637d800282471bdc00141218dea000a08ac6f10015044e376800a821f15c4003410b8ade001a081c56d000d04062b5800681ff15a400340fd8ace001a07dc565000d03ce2b1800681e3158400340ed8a5e000a075c52d000503a62938002819b149400140c989a6001a063c4d1000d031626780068187133400340bd8996001a05ac4c9000d02ce26380068163131400340af8986001a056c4c1000d02a624d80028147125400140a18922001a04fc48f000d025e24680068127122c003408f8912001a044c487000d020e24280068103120c003407f8902001a03ec47f000d01ee228800280f3113c0014077800e11340024075800e112c0024073800e1124002406b800e111c0024069800e11140024067800e110c0024063800611040004061800610fc000405f800610ec000405d800610e4000405b800610dc00040578852002202ac25b0009014e12c800480a3094c002404f84460002021c21d0001010610d8000807b049c00240398246001201bc103000100be07f8000805701dc002402980ea0012013c0610001009602e8000804700ac00040218052000200fc025000100760028023000d006e0028021000d0066002801d000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x382a0ffc2eb1c3107f60fe81ff083234ca0ffc4211a8107f66a18d4c83e707cc0fe84191a6107f62108d3e83e7350c6a541f183e207cc20c8d2e83e7108469e41f19a8635220f3c1e703e2106469641f1884234ea0f3cd431a8d06960d281e7086633ca0f3c4231a01079610081e5086633c20f2c42319fd07760ff81dd086633ba0eec42319f9074e0fe81d3086633b20e9c42319f5073e0e781f3011a2fec0f341cf8196309a0e6c1cd03e207940ee8bf8839b032c61241cb83a6101c20d81cf0396073421242f9860a28ac17c88c71451104673d83b51cf904662068411074628aa082c17102760464082443d859210f21fbc1690946127a042c5d307ed01960b4808500de019219bc171066d08b61168a2c8997288c3208aa70c7d0f9e1f38a2c81a7034c06b44c987ce28b21f0c3e114590fa61f48a2c86930d2451544c78cbe2892262c65b1449130e31e8a22898318ec51144bf8c82288a25ec65d144912d632c8a24800f001c37944ab80021c0a0c2c18512d912764888a2a830f061c4f2449b800a1d0a24cc90f145510ae0c4842a816f02dc50f44978d66289a24ac6af144d124e0b984d4844b00041124183830622fa195c32b145112460b88104891f05d42b9448d82d2019205cc0b9143d00b60b3802c86670ccc514432d865a28a2198c33114510d2e1a58a2a86a70d4c515435186a228aa1a7c34f145501660018058891705c42984219800e08620dcc1b9144912264758a28890f23b4514448591de28a2241c18913fd00260048a0689031ad4513447f8c72288a22ec8e5145103460688a20819f033c51043e387c628b222dc50d144111660b4849e88af144451044558a0e2882229c50f144111462848a20889f1adc51344418a16288221ac6b1144d077e3568a2683ab002421a41b58bb225142cb408d83be02345ec8bdb17a22f3c5d48a1f01ca2ee45df8bad036a2e4c04c8b94811b07545dc8441143e2ea45d681b5172602345ca444d813a026c0ae444b85a2222c15c444998a2176c62942f785ee057206ac0d5144106de2e981b6888f08541e485d702c911164318869147110962128b3c83ab07545e143a7874e3a82221c3a71d3d11060ea8bc48837106c5b44407880e2de221fc715112e207221ec2d10e2a209213ecd7704fa35e221dcca50cda329a21ccdc7109e372221bc5e902fe05940028162886733a40d38ce6886332cc65a8ca5194e326453e8c90885f35dc3df8d78885b195c5124429856a297415e44278db61ab21f2c6bf0d5d0ed64af83b514550d3608e835085c3129c44b8229846e0f940b241d79096211c51c41d18fc206fe1148a2c83770eec097838c834f1b7c513419385be0b8451081918976141a0c7c5590b8d030651482f3072e0caa05fc34d145502960b3845c80f71f9c3f181608017063c21380c1032206cc600819303ae074400581a7037606fc5f08bcf17c62e4c5d4807b17262f3c5b280a5143d01ee5b68b8100f62e545c98bd1179e2dd45bb80bf09d6288203dcb8f16fa2e345d18bb300f62f1a0e8c1d1173a2ea45d841d79752075c5d98bc900162f8a213c0cb1855063e61e8c3b084e063c616442783662ff40f481f503c3032c61441b383c2109c0ea8bc90366075c5da442797be07545e18bb917762f745e88a65179d07560d98ba9176106d60d08b98836706840e88b9e834307542138429036606d421281a08853106c5b54427880e2dea212cb3908fa2cea211ccf5000e33da210cd35000a34da172c421144238141728e068843381445b8e06883f107c5148e73129639c220fce71073639ca1d3ca2d1d3a0e9c74d441d9d7a062475f41d99d8a002476341d783a22e8c0ec840703762dfa0e8c1d7083a106c0e8441d880e2df220dcb65144612a45b344199a4e1cbc69441b18362289220bc5450c71103e51285590daa197a203cb7500e22dda1fecd711b0a361c6bb8d791ad62a1c6b143fb82e6058a1fcc71310490fde2a785cc87d728a409a812911c90f96387878287bf22544498a3887bb0e9c1f443db8cd2199c11b43d98c7e288a1ebca230142059407e81030c750f4e2e583c9014205921e8ca2911d62b3c47640c7944202cc0638508879f0f1c338827e879718dc5114181830228da1e4c5c701e2172a1e3c6750cf208da1e2c6e10aa6171a1dfc3b107150e9e1fb83a714510ef61f28a2c8773288426f83a98db6141a1d3c9b914450e8e3968842873f022c510439d86b60d740b14393861a0c2c0ae40af9442142c05785068723239c51442639086098c41c437f9cae249472c414990ce21ac0b24115822a052451c4379913622a451c41c9994a072465343738bea17cc51c436b8c2618441b4c74b02c10d9e493892b14710d9662b8c6c86c71c2441143618e520d664218aa91079035e06b8a2086af289c2bb86b686ab14e4511434585fe0ec41c043438e5a257412f42c185de0b0219fc2ff067b0ecc1c0433b90862aac42043378a7614c219ac381151e0e12197ce85030a3a1a131c0b304c50ca672b8e59125e24c40b240d981b22882187c1650e1e2092180c8a704810bf61778a2881a7288452a80d285f70ae454482b480e301c425e8a2085e3366c6d742eb9c26060c70a42cb9d4e0b2a174c2ff07c10b5e54583e685ab198451242d385e60f8a145c28b1d610b2e1458eae8587)) (q (ReplayFast.packedGroup 6 0x1514133439b873628a232fc47f01fe130a32ec24d044900d601a802c8cb70e641c145d18ba615342e846598ba615340e145ff846e17fa2fbc5f70f05195e3de861c835f174c29f81af153e166a329c38f146d194605880c508a117962e98164816720e42f2884301660592327c5d50b95191e72f8e610532391472540b5816a02b422844c1944619a425382039446130455884c283432ea40d041cb8406119c0e546459aae35aa320ce57127e39620bbcc5102ee314a1a8c21b06b2090439184b102c902fe51580bf150a0d4231fc84d096220fa31ece391c95181e0c785590c0d17a662885e918a518ee63d8c828c7328942a685cf02060b5231bca250a9a131c08185ce8293371c0a48dc88c6702cc056882081e712f4079842c8c57288c29f86c507b1030e41280c31039189638484aa8c471eb456887ae8c3f11c43d6461d88ca25442d2461b8a72058230cca2b1c8e0a642868e4f1cbe16da30bcdf1112e37ca30acd110e2e344a307c843016620e2306c71511e1182e6528677194d181e04085ce8c031c3c3c1813f104917fe0b282290e1e17de54f87808beb11ec510433d8a86248c22e40f5944a199c19e40ef97a22f3c07780f502c517ce2458160820304041ec45f19b7e37522f6cdd51bd117ae1d8838a849f093c1124089811201f422845e58e3e210c09f87b28b87170c2f1c21b107d171611b81650e3e1eca2e1caab0966162a2e0c2c9056d023e2c9808f0b3116fe55885948b7b38f47278e5e8b730b7c21445b78a2a101c145843303c20b2c0f445b58106027c22845b38cd205922d8c11f069116ae6418c988b4b1df4565877e8b47129422c45a1828e21022cfc47b068509ae51084bb107e04cc135845a8b1f129c413458d8cd212cc25e4589944222c42c4458b8436059438f88428b13288425d847b08a9161e232877d01421652230c461014915d6512854d0cce131a2b9c457155211022b8c71501271dec0498782861f081c10d84a7061d15be10d81650e1e208a2b6c399070515ae1cc81ba8ad31c544db881c8acf0eb41c7838a8acb28942ac84bb13ae10b205ec47f017a0f62296c52d144910fe4db843e8ac71afc1ab4561812202540ae431186220c941f4455f812e16422a8c543127e117219ec551098d03e6097833c81ef03e407b8a368abb26dc511449783be2af424b455b92ba063a2aac5830b0205822a5c58507051526098815c87a7255c2ec85ca82571ea43d6812b07a514ee2bf857d02c114de23180a48a6b12944db8534866f15f419b45358e2a148209ec487027a0e42299c8c3118a0582298c6bf0af6113a297c39705e914b6257866905aa2ae425e42f79242248c0b24033812a00ca17ac38314e60e2a106c2f505ed07de0fb820d146d0b061608a2c8a570f84294c18d03160572184c309060e0572293c397145100ce01981410059149626b84588a471c9425545219116207228eca270aee1afc24043bf872e0bb41df451b9c6a39220ffce271bee07fa28bcdcd1bc113466d18dbc899f368c6db44cd9afa364a251c1d31acd127e6a98d668847354c6b644218846108221bccab198110966558cc6883f31fc64a441d98fe326a0f5c1eb18d9032e0658c48883330c462441fb8196310a0f3cc311885074e20c81d303ce07ec68c4419883235520e9c41d03a6134466c441d87ca133c66143e58786133465643c3874e128c64b43a7874e127c64043a783d6109463741eb83c607ac62c41e38196078c62240cb83b6032c6194143944e050c1f2429d8bc205ec21b42458b0223140b885550a7a0a720c4c6c7031222544a789b513fd07361e18244834306845df81cd083e2f5a0edc1a103b610745e0432f865e0e9a20dc41b074d134e19784d28a2b106c26945119ca63992287ce551cc514367298e628a1738bc72145099c5e3902283cded05d514166e28dda8a0737146ec44ff9b86376227ecd9b1b6113e66ce8dae89ef35cc6c444f39aea3622278cd751b1513be0fe8d5e834b33340d244eb999e0692274cca3196d139e6508cb689cb328c65c44d998ea322a005c00b18c907d60058c62834307d40d08b9a83eb2e5c5d741d99d6a07620f4ceb303b107867598eb8811b023462641cf811a312a005c08d0016313a0d9c1cf1869023626c81e103ea07a404681b317fd13660e78c3889ab073c61b41d99d6e0762145cea905150e9e74c83a689a73a5c1d344439d2a110a219ce9308850cbe737832e883739b419744079cd6106a182ce69080d0bae7008304840337f410042e59bf60bac1728e0c85d70bac70d41fd9a4607f20f9cd1f03e507c668d81f08843345c0f3441983f610cc2108d15083234aa210c4211a7110ce6a18d44834b338c0d241e599be07920eeccdb03b9108e66b81d283f713440fd842319aa10cc6754423884633e2268ccbf099f32a4266cc93094731f424fcc6b084b31540f5cc4103c7032c61741db97aa0732065c41f019607ac0f18bf717a6076a065c0cb1845107e5de841d972e2eaa0e5cb2b0395080e59481ca83b3080c0ec841d1d8507660ec8eca8407080c20f841d1d81107e0ec8ec8865f0cbc741841f1cf10cbe1978e8c8837106c740841f1ced106e1978e8a880f101c73f841f1ce9101e1978e88860b0c141728e10860b0bac70f420184020b94707420185d638720ffc1ff05ca) (ReplayFast.packedGroup 6 0x35e23c7ccb118f2107a30cc36f0c311bf604786fd0b3102b642680ad108116262c486e114411e26407880b08b91e1e3a884790f511266515849915c612722b1c5f9144e1b5423b8aaf0ac51e1637085590cc50d7e72b8e5912620d7a3bfc5eb14de0d123bec59b0eeb2a7c2cc45478a8e288a361c06b00ea15ba2c5c63f0b151af635e86c314711dbe23985d70b951db6514821b02ca1a0c38983eb093518661b68618807328ac34283b100720d4a3b5c21b09d212cc1204769896e1152342c68514551c0e036870287ef12b41fb47638d761b34240476186b6084a3abc55709150f0651583c104a9142e669857919a10236285808d0eaa311a046c08d18bd1d566288c5314ee30fa1afce5706be39622e0c2890b81182651485450e2a147e22e8ae30721146628c851f02c90afe15f82cf058a28da124c24904490ba62fc8609144a28b4206828905d10956515840d04a917ae17f85ea827304dc09c47438c12288a3a0c4d709b6058239fc83915b220ea39ec87f056d1cee21c8dd08e73174c2a085988d9f229c33ac8b3057113a610d81650e46210a272c4e909ca32946538c9d192229f46474615936e288a209c03102ce00b40b084670ce90bae175841283e30bac36741dd83ba07c20e7c1cf18bd142e0468c608827104c28542e5882638fa0fec2e51b9a379a0f9c1f30c2a07f46b046c983e63572362c1f31ab50b9617286c48d8f37ac363441593b6105451245798d92288a184c015061113762bc84dc8273021c09c46b792ca257435b838a8d631d1435847378ac6289a292c605094a149239ac3b507150d36515840d06990ffe37a83fe825b011c096435f86fa0d7a24bc497144d1cce30185390afa122a11ec717142e08f211dc717142e08ea20cc19b08311cc6510806d01a91b9e2fe86e6896b12d4512472b8726089223fc53908fd1ca617f8a2a8e4f0e5c1c147219bd21b1a38ec47b0b8d0c26184865c8e3714f424547198bae1732241c9b509051bce51186f308fd1b9e25286e68e230b7c15f40998132287a383ca2101aa293c06b442188421b3a096c087025a00c2382c37f14551c0e51080d514a20362380cdd10d8a379417245e58bae179237fc6130c22058237ec10b02c917b66df85ed0d8d145e6bb8a871af107fe28b81fe8df7289c2bb86d509010da63a683688df322ac23d87ac8def28844558454897b12f455a84c48deb26ec511411794560d7408b80be816f02dc50f46f395820f2a378ca25191e10ec377cc99195d076e50f8ba903b51bb620385bd882616f20e4c1c904c228da2e4c54f12ba172455f85cc8dd7174c2a685ce84d7289422d80f304d50a1e1438a248dd31fb43f881608dcf1fc425c84588ca70e543294431996a10c46478c9884bb09745134617994a19dc653435f86be0dec5158163125e185a372c4131c791b8e360894709051b7e34182f71456046e08d80be86db0db44928a2a89c7138c270816081a3033c52c80d0821b288c08686bf08fd1b4e45188388d2b1b5c216464f808a034a30cc6830006058a1b1c88b06c5185e001816489571ca4255450991460d0a1d1c8a3074511de23b8a268a0f15dc2cc44778daa1472014c1a90052033a09fc42f1b01024e3c18093027e05920bfc6d30c9d05ee6288c5302f605fc0b1444188f61102071c0e101c628da169ca2d07ea0b4a0edc1a103b61a045dc4205840a1702208c4db0afe11dc29b41b9834e1b540dc425d89be0972100c4110c2e1a546b884f105e213fc28385090c3238f471682011bd237546df8dab07fa36622dbc4110c31135620885b68837104420d44218c2e141a0ffc6950c2e07fa182c41106090b9630b82e48337066c26a41d38c2a10820e5c19b0c2a072c0e98d6c83e318540f843e58336072c1f28cc683e718540f944ef8c2a13ba0e7c19b039d06ce0cd81b28197072c0cd80ca811b066c04644a38396066c30a84a28787066c0e583c283f7072c0cd81fa8da3072c0cd83e5198107ae0cd81cb03d5078e0cd81cb03c5076e0cd81cb03b506860cd81cb03410e9e0cd81cb074e326a26cc00b09b114562088514865f104419744d38822134a203c411080d142e34a850a8d9f1a5428446c78c2e0802175c6171bde0baa362c6951c55104e34a8e2c85c7104c1d782e3041e0752213c427144d1ae608e81b88d6f0bb451546b5886231e464146778cf619dc0b246b392be0e0205bc0b9149602da358c7270c491abe40f8acb10411ab62cd8ab30b291aae1dd814107011aa623d895d0f5112a62548a228d4f12cc41e46a39cae1a0c72c46a18396066c0f1844906c911a61c18a930709117e4518884814b11a422f80a48d3b0e8409783868d3309f46b58d4f1aad076614584330596076225ac4b5158210b2345c7450e9205821b7c92506de28aa17dc6bf144507d645988a305f5002e0cd81f50d3230fc34b868b00151a660e7800a8d2f05dc61646959c420be4711419b8336288a0eccebb03b11a2e0d9808c8d130ec41c644dd89ba11d429b468587620d22341c93f127a05922a8c55114511a065e880e5179d051651487110f06051422e467d85920afa2c6c58d144904e60248030825304e409488428cf3276c1f44031806200b233ac5390b25116e22d807f08a9168609a85a08ce7288c333854307b119c6396891a8737252c1cd46619292))) (q (q (ReplayFast.packedGroup 6 0x17a6426884082f305e410c417b992228942f4817b0f1d150e2a1848e8cbb11bc2e544fd85261972275c1650436124a0f9c4eb03e506960d281f289df13ac277428b834a13ba0f0c28b03c10f3e1e784fc90570f3c6d541cf839e20aa046c08d1055079666581e49053317441442178736085a213c427144d148e3ed85228fbb1f7451646c380ee1b0a184c011061106563a18194878f23141e345638ac6289a208c74908210cde30888c50aae0cda0e9c8c703a50dde1ba8377042510fe164843e91b72884458847b0fd21e5c05782368faf0a243eb48d99116117a456ca250c2612e436a82868c9f332466281e51159037e51080df0c9d1eb636687ac91af24b40c345198aae1a52230c46b08c103be5e88bcf0a3203ba46ac28905920ada34aca2509761a52469c2470449234603780ce8b4712e42d148cf84360462368c6d103a5233616687fa81a301c4068488d911a395a25aca2513ae1b5425a400993a6002245fccaf0849039e0738a208df31be43f543e584360bdc45f816483bb0f940ee47b58f7a11cc3da486990d21b0a465c10b09390d961b2841c9193228c3c3430180e60c02463cc790da1230623a85c6917f1c8c389849a90a328944eb84bb0dc212d62ac84b4905b242448184b4903b360c41647fd834e1202285c6e50a151be61fd8cae84db0b34136442b846e1be20bdc365000a1ff40bd43a58dea0fd440e41ef874a0fc416781ef08551e0638787b70f010fee21d8c9086fb395c72c832906fa0dec1fd4519800a14620e2cca5194e071442840d1841603422f4cc91195e1e3c2f486168bf70b9472743c78bf60f1a40bcd771af21e5440b45e98bd20d9209fc13f105922f66b588b6917733240f2436f9cae0dbc72c41db83b6079a45ccc5b105122de6c0882c915b1b140ee84f8911b223472c48a986ca321238ec6db0e39110e1b2841e8597110c165489d9b0220b46d342af85ee0aba076c6e51d2203b244dcdbb0e01226666281dc91230d946428c9881db393c72f840701d922361bd837d02c5222610d85c502ca08dc568870f0935221e36a86588e37174c2a08596878f155c38d42a18a7e1afc150859908c6040c3ea84ca847f0f1c11f48838962090243cc9b5136228e242ec85d043921b60b08525896e1492213c6db084e2b0c21a427d84fa353a435c56f10d32a9c18744cd893e1332433c5470995218e23185928603019c10d84b10601218642686ae90bf0344510485d8092034c055802c90b7084c0694859945a0a243ee4417944626dc20b41c7994a071c65340098dba00222c5c8b10b15215e45988a70851111e0db816508de111a1acc72306b1215638a881a8d4f21343534853938228e2379ca23136e151437942a385460aa432f483b987e07ec41d45238e1a148a428c1c702c520ee2248364890b28a43898484906f229c4424835994a32ba04bc07f012e172a251c4a3099920c623d83c4905f19a4333856e902f1f140b248118e5a2042409ca2d07da100c1f4481191621fbe25d89d70e7d10ce21982ca880b28b41f6840509911a861f683f1146d076e3f781da89f3204c40b84f88403204c40b82008b6f20443f786a08a17205c2db44d5902e1352266c8130999072e40887ef0a16072a1f2c7ef10220f9227ec81309f90bc640982f081971fbc06544a38fde204425143c38fde20441e141fb8fde07ea368c7ef10221b420f5c7ef102207aa0d0c7ef03410d964088364874f20443f783a689b3204426c400b9022002c63a8c8c8517205c14542cb902e0b2a416c8131b2d20ae4088c729053204463843cf90263662087c10f093908fe1e7823f04fd197e51683e914f60f8a2d9c9d90e7d081e32f8206857b0adc53082bc8923199c2d940e783f2039c3984111822212420ecc44d056903b640b84d303b103a607480ed0721209e3ea8736825711ec057812a884b10940ee4821823e171a3e1c0af0f85206638a874c8a2f145c6b14817902e28ac75189d91d49205e75184151d49204e6c687e11b1d19b664f8430817f047c20a890d017d04060878100838f19b40e38a249023319c3a18c688d6b28946488c9d0d69203e51683f505120f8a169ca2d05120b4a1deca2d077a0f82406c6e51c9d201e3a7875102c120161108824890b28a449084848a9304dc2a44437886e074a3ffcca5038a329a3fec1c718f2329c64186ee8ff70b7c04582b883c71fbc5108bbb0d02078a3fcc2f30a5d1fde14b82b48feb01c406747f183b61fbe5c9809917291fae6428c990f1d1d0e3a18a268fd311ec45887b48fcb1b146b747dd87ea0bcc1698a7b07d11bb639086ec8faf0b2404582ba877b2a441de47d58c0618140b0474d9116209226ec74d09b91f4e1d083848fa304ec0a0821c8f9f0b6416282b88f9b04dc098821c8acb289437085648f9707746578cc48f93042419541dd8a1607720e9c50b03a5079628581e489d7142c27541a58a160692251c50b09451f1e04e804700591f0e455812a86d71d341b545bd87760cd227ccd571ae20ff42788d9909f236ac27f8dbf0842375428687210b7a135231dccb3086210ec31d47c1846e08a423285a486df0db41b781628e3311cc38c46778cee288a3d8c9d709721cfa3d6c54f0bba173a31cca250c722aac31b479b8e3e212419d460b8c16288a3cbc47b0db60f223cacd770f96) (ReplayFast.packedGroup 6 0x288c35f83bb0b26118c3ea814f0916047c1a785190cbd02860508a211cce0cd41c586ab0fa20c6c0488cbb0852235415b88b305a20c8429c82210cbd0c866a78c79185a06cc0468c87193e10c445d86c509b213942778a230d7e023c2c984630cbe367c6a784391b66288c51286f10bf219e411388990d2a08246ab85571d22080213dc60308fd09ae2bd85bc847b0e6c1c54221944228942fc86d7097619e40aa826b0fb61d02050c56b14461afc38b83bb0b721fec16f87d7052e1f44168838d0642088429f823b08ca1654050877884431f4414b8a230d7e023c2c984670f8e08741138221144908ee187821b0f1d089e51185f911e6132c03b86c30c620c3a110c18b0209073618c8352832f012c20941958faa053c075865f07d2088c34a41558bf21b5c298414f841221b200bc01507760c8c1c5401594461afc38b83bb1452251c4db854508ba0e445718577002a06ec49f808f0436005c3ec81130e8617e44a58a25103e053c1a640178e2e28a41dd8947144615144db845d07222b8c2bb86bf002a287c0198155119a288400b8041043e0f0404c8101144905561c086ab02761bda0a7c4a70d05044e3ec8599029e023c51189b7017a0f6437e868302aa044c09a834d144a0cec4528227044227ac24141018bf21b5c2274015802a28a438b83bb128e288c2a289b708ba0e4457185770d7e06543ec888b14521c5c1dd8947144615144db845d07222b8c515872f0082065c4458a23145226dc3ec858f0776251c2a2845d07222b8c515874302020f640aa86ab0efe063404785990dfa289410d814f0226051419d88730312089a0cbc77f127e023c187894a832b0f040ca8a25009a288445384df0dae24da0cac88b144628a44db87d90b1e251c2a2845d07222b8c51585770d7e0f0413d8a25116617e4339877f011e1bf410d81350675005650f8717039a28a438b83bb128e288c2a289b708ba0e445718a2b0aee1afc00a8017052601042dc8429078228844598a250de612ec25388f5144628a435f8a2509760eec4a38577144628a451286f3094e1c5c2a289b708ba0e445718a2b0efe065437e808f08b6065c0028801047507360138a23145226dc1dd89470e2e15141c8845d15c628ac1dd894b07021aac11e87d10122073415b83e107c61004167840307fd24de25d894c804f353c51483bb128e288c2a289b708ba0e445718a2b0aee391c71884391b661afc63c8743017a009a327c7430929009e6ee84d90fe2066c0468c8709ca287c2a283bb128e3a4473386ab0efe32ec013818d185a023c14588d5144a323c0c886a31b3e3274641863b0de2193a47ac3e10efe105437e81350e7d08ee0e6823a910b050449b45ef8bde075a2dac04d0e2e0eec16f86ab008209ec54f83bb051a0e6c1c545a19cce101a24bc2cd11e90dce1b9859484f709ec3a387bf0f050dae3ec8a210116210c39f884d00e2033c38381a70416084c512817506d621fc049448994521504491848888b716840b285410df9049625d89d710721b5c07985190ed611942da845b0b4a04943a0426b907e09ac079809904360adc23285b505a21de21b5c49706d622124a6c47d009a11523e9c12f0fa5252e15582a507c5216e512840d023a06c235cca25081a1ae2377cc830dde22620ddc3a10375064620c84491171014e36b819080a3288442d805100a609ea381ca2101ba1c0a4a3c94d0715250e2bd83808d570eec35589370701234651081410276057422688d083b30b7c0ec493f945201cc03b85410dfa117249bc13b02b900ce025803292630bcc1c548ed98f2320c4768a228e63288406e8730892b12545568480925b03341c84519944a275c28c426984d20ada472c6c511c924ae459873e83c7287c5d481e2925336141e74925886e10ec511477b8e2a1dea3c5c7470f161e0a266cd63085e1332490caaf090120be16682bc8def024410f42db858a0b6c15d44eb905e13aa2fac4bb107d179e10d85e703ad12be2fa86f685ab12bc16a491f8dea0c3a3fac83f15a220f20b5c16b0fea12d248ec74307c11ebe11b87ae8d531bd432f4575944a1b542fc8574878b288423d88b1123216241e287408b3f22c42cf4425936e21821fdc72d11621aa2136c3a104d9077621283fb03b9246636d85810aaa1d043b4426d807609b248bc549070521862538860818f031c05a86ae922b030c04988249227374436347c394421b6c45587c29223022c38848c18db62302487c6c91add242e39688da80cb063403247af88e61eba2baca250a9a199c2ba458f909a163a482c2370b8a11cc31148fd82d20e4a2f9c5550be523de55582d491eb113438848f38bf2124426548ef8d36132a476c41d0df1063e2aa818f02c123ae0c5822c91d30634116418f88f21b540c748358e1a12aa321c5f90922190a0f4c103043507860f081e8855328ac2ac82a882f705ec41a4097812e05922bac2d5155615d22efc6f1113117762ee85df1471124e25384b309250ce61a0833907c10fce3e584f8816f0fcc05b48e78342079a472cd6f11c3361441542c785120b1c15e4795843a06fa07bcbd101ee2f3a1f7c8b7103a1e5424f8617086d0ab603884b4855328ac4eb872d093102de50f82a9055a0fbc07180b682fb31440be8c5291bf108c21788b691bb138446c48c791161d343c7caa71045)) (q (ReplayFast.packedGroup 6 0x1f4448882cd05be013409783bb1286005400084fd049e28ac0688015044a091c12783bb12861c54130831f014a0fa4111836a84c31c5400b40d19452029451182a10d7e080419d824101a22892100c84b063506360138cbb07760e040978c2d036602340058bb90342064464484e5040228a43fc8d4f05160e2c1ca838f1c6628843e8813b0376250c7338e9110f621bc43a887f155e00546d98439014a1aac5118c7903d205541f6831307ea289464886b51cae367c200818d117639141f086c5081603dc5d485b70fd6107c44c8d5707fa35c441584f11b7e0bc42828dd503e2143426a8e5f1c9e1b943638dd11b76369c46f843704c2072416c8561057d029600084fd049e28ac18087ef144a197c42c86f50c02288c35f82a102ca02940478539029d0a861508a2284030eec01383810fa2080432f801507160c7c32f86f5080228ac1918a228403288451280511445009e0138a2105be0804179830b061a28a422681d905721f4410e89490f8e0d6450f420184020a4c14a86aa86b3119c5108a29119a0b4438a828c853f275c3534201804e28842dc8a1e83770e6c1c540e994521574074413d84360d640b24027804e0bcc51482ff1456288c09ac9b70645009e0138a1e824b289437f8694804f04943fc8a230d7e04940dd80270776250c00a8a29128e15144db808f026a288c51489b711e60fac424833b11660e043e88428826b28941c087d108020dca062c593144628a44db83d1072204f438686fd096202f4253868f0d3e1f541e58079018a115a092ca1f026a15ac61681b3011a002c21c8db3077608f46a7802712863a446ee801518f2321c2728e670b7a0e2c65d87d1071e0e5414587f10b7210a40c88bb905ba320c64f8431024a2164200865f1b3e39141f6831f01ee38cc1f9841d175216da092cd4f185a06cc0468c79190e1f443f881911906327c21888bb0d8a10a445985b9001613941458a230d7e10e46d98ddd144a1bc42fc81551132065c09280991aae235415b8d9f05a2080471987150a8a023c11d4197944614fc2cc81030995065629f88f2828b1cbc1a94135943e28a438a83bb047a009c4a1801514461afc4db8545028a28ac27e80f907021aac047893f0fa2024410d843d056d009e50f80270ff20a5c21487df0fb610e46d987f103360234013856b185a06446448c791906327c2188a230d7e002c27283bb12863a446ee80151a9e08f427781351cce16f41c58395053e1fc40cd808d0ad630b40c88c8918f2320c64f8431197622ec3628395071e002c27284ef08520b742dc8bb90872288c35f83bb12863a446ee80150dae12ec0aa809909b623545d481951b3e0fb418f831301ee38cc72b85b711da22646ab84f9040239140cb882c853f2894648865f10b2065c64c831f1b3e391471983f2826b0a5c3f8819b011a009c2b58c2d0322322463c8c83193e10c400584e51a9e13bc1dd823d085222cc3ef87db087236cc51186bf12863a446ee8015026a38cc20183bb0fb6288c35f89430dae17e41ff83bb1286009c2b587db052e10a4459823d026a38cc51186bf1d220a641c68741053e0f04399429f944617e43f8819b011a30b40c88c8918f2320c64f8431001613946a784ef087236cc35f8ddd01321d0446a8cbb0e6614e46cf88bb09961b1432486f111320a7a1ffca2b07fe1d042274403944a324432f885919320fc46cf81971c8a0fca200c30911d222121f9c2dd05b20eec733838b19760e3c18988bb0392395c36283f2832f0c2447588e90ac20574442819687ff155c39943c18aae391a1c6c5f90dae113a14fce6709f104d651186bf0e2a0c544db85450c061ccc05e88f1011e0bdc34186fd145602fc1a68135144a12ec39f40e994520bdc2438485053d009e0138a1f1452288c4db8297002a0b3415b80910d5613f41b940279452288c2a289b70d7e1f6c1dd8947052e250c00a8715143e182422e8429145622cc18480f90702221418a88e901d2009c51280bd097623d21b9ca2b064728a44a486088643114c55684508637211c10d846506e50c5635f854510c6053a00ac0151459089e3ec858e8443248429841e98cbe0cd40288a24828b28a44a389b70a8a147a00ac01505e628a4511854505f21c5c4db89490721028627086e68087132c2cc808f03d1005e5118a29136e2524304854508ba1f64445858f0d7e24fc04785930dfa086c231814502261d2c3ea40158776005400b8a810715010641186351049005e1dd80150442287c00b83bb047a222c3ec8a230e2e010429f8539044e010c15286ab118e05a442680a0844f288c02085390a7e00541dd801707160c6c19a865f144a0eec11e888b0fb21c5c33c805114420b7c04585b50f1619f40b486a70142231a110c57b066902861b4809280a3137c0aa4041802a15ac1dd8335047a288c35f808f0fa200541dd838b06360cd400b888b0fb2288c35f804109be0554512865e808328840268a2114461c5c16f808b0cfa08ec113817500a2289200bc0150ff2005413583bb047a287c00b8e3318f200542b58c2d0fe206446418ddd14461c5c1dd80a1143e005451183bb0002010c2dc8a2100820cd41c5831b032a136c0aa8a250cbd010650f80430b72288400a800114460eec1c583150636010429c8411029d010602185b91442010400080150ad6) (q (ReplayFast.packedGroup 6 0x1356515840d05de045a261c68b0c490fbe45b83ef0f8a35da067c27904ee033a25ec479068512ae29d859286070c0c1c044978fa20cfa159c2890565125623d895d04a1105620a89d91455122e11b8238839f22cc13b825e82db073c628808d036630b453a8c5282d705b40b541dd83ba288a244c7df11b90b4616f88b30e5a097a0f5c1eb05a10886442822086d707ac1b5448780d21eba242c9191441120e3a382b48577228c15d437591860dd200bc7d9002d014e0298a2088ff1f7c2d1445b91d228b219ec33d145100264ad800885af28b416b83e088b312f451241df83be289a22bca2511ee131a0afc1a702bd0c861908a20860f0c1c27e44538fbe1492200c4011b8d114651582ff069910d605786510d0e1a7c2614431945238cc285442b8ec6289a1eec38114de0e2a111c22307b910760cd8191074e30b46238c3f07761f4a204c74304460f82094c12902c9100e2f281c2873f28ac1a98a6d069d0aee45988b1073e0aea200c84f1b910ea6510847509b60ea20efc4351586077a1ffc9d709661cfa1fec62300f216921f9c5770e710fae395815c87c719341ec40db81b6288a1e8c39b07050f0637a865e874f112445c43958af60e0a1c7c74708550e361d583af01c5046e515840d02350e1e11183e086eb1c2c255437392ba1fa2012ca2b004a058a1b8ca2b12ba12621b5c2d111310996451826486b311f43d4432394520e643e48a28863728a41cc803c862b1b3436e81d68617075c40242e78e8e1f02169cc830d6a327c31d42a99456257415442d18fe2066c62388b9190a0e9c37c8a2283b3397c20381d8857f15dc0d742b385922442135c60508b109862c28380849f0ecc17f8388848f1a2c29141dd87860772118cc910da108863e3815c83ef28845dd868103f507a66a784cc83b3134c21981e0814b0a6c2bb80a50d7a1dd2052c577053602920d4c7e70a6906361688a1e82df229c2fa415f80e2140406741358e5a16ca08ec11f0e5e0d22089c4650d5903ce07985e281d304d45144015802a28b2012c39d04960d4a00bc74711b1005650f80170b7a1f4400a8025002e044c2bd811d02be288c2fc8a250fb2288410586030c0a0da4026888b025e1d0c17983bb05be03a416988d1047a1aa4000858705420c3a0afc88b09be288c301860506d2051e3ec8836823b1afc5114015825e30b40d9808d00161f443f881911912139421485b9144210e46d98ddd197615ec09d81130e86005c1798015077608f451185f90c063a4416983e3144a324435a8d9f07e2100445d8c791c8a07cc6418c99023a158400083151c661fe46a783f2823b044c51185f9192204bc61687d10fe2064400b82f30e8616e4510857b07c631e46418c990366023464486b50016139465d88bb03e6005451284011c8a28ac1f882d31b3e3a443018147077608f421484391b66377409d8141043e0adc6a782d102be1c5418a85450fb6230c08e415f9c660fca0a3c6bf1445044e0898a1e82870dc41ba80e28227005c1dd833502be2884012801704d6022c16f8a230d7e051c07282f30ad6013408983bb04421f440a180e9034e19f443e888110e2217c11e80710b0e065c187823b0d522a9c38784eb1449057e08984df002e00941dd8a2302860cd2089c0170776044c19a4147944201343fe81a88227005c135802502261afc511411d936e23c42c7882510921bf2089c113092a2882089c7d10b72287a00bca2d0aee28a451189b7002e0bfc1918a2a805708740ec401783ee07a400b818d1442288c2fc8a2504161d0c51489b70a8a0eec38a832308ba28ac1a682e90d72216c0e884250056186200bca29144626dc2a286bf077602f4118801702260eec34e4113811e065c0b2871308ba2b8c08940178462288c35f8a29136e0634510804d004a0eec38a83231456120408e80168227288c4db80bd0dfa051c089411d834e04bc1c3815f02de1b5408e8a248463287c0c68a21077616e43e8838083d328a41dd894703d107de51483bb128d07a65148a23136e151438a8390831b288c5168a29136e151435f802507761c544a48323072228ac17c85770c9e0634512822d0fa20e020c6c6d70bf212020aac2f109fd03a616687d1122103862b082b681b7129420b40d18d7e15142cc40c58a76023a02bc4a70c85012e3ec89ad10962062019c40b05ce0752012c025145900b62eb8596804f200c40485f6804b009c43f886f004a0bcc1868a2900ae1f44159821d1292012c01684670ef600cc50f4057943e00941798a2912920094186830b0ac20bcc51482ff14560be4013887b10de21fc02b82df092e19f438a84890aba245202bc02710fe21ec01282f905fe28ac1798a29106a21bc510830101d215c402b803311fa14ea02bc025004e21fc43782f3145215c41dd87d305f2015a052c6bd0b35015e5108a2914461afc2a280c4804b287c01389eb13e22abc43f887510de21ec1dd81bb07160e040c680a50d561f4448882cd058a0b2404582df009a04bc01289430e2a288c00b86bf0a8a231c18f80430e860f8a012ca29071e288c012838b071e015c1c08aaf03d205541f68a2503ee019403780d0804b036c51186bf01161f4409789430bf2065c1108201034e0cec42f81a90e5a01c401280e1145608c41f084090d41036e512820b11a1034605380da814b) (ReplayFast.packedGroup 6 0x28b434e81b905f20e2c1cd83dd070216cc51389071212240c462890115c61dec38c809b02ce1cfc44f8209115e20f410d884b0ba6021439c86bd0f1a061204dca2d0d3a06e417c838b07360e04513890912062314480871501361d0c2948037098a16d45128a23043a00ac22685330d160f6c13483fc813728b434e81b905f20e2c1cd83810b66289c483890912062404461873f1166026c216840d0eca0f9c2a0831f0c2a147a3bdc92b013722143e8809b05691d9628081d1027620f438c821a885b28940c7842c8d3b240c3ec869c8dfb118c20e448f920e240446485328673228c37e41b9944e0ce4516878503721d0c484890306820a4c3bd81670b6a14ca1a0c8b30852287a19cc8a30f0906e61d98a270aee28b419c8341052e0d1c483890912062b8c41e884d1092179439d87650372086c2a08191091d1dee3a185290ef51e1648389030e7d1dee513842d944a1b5421646e78742245a123c24702c1189651084df0c4906860d088b910521d5447344d98ef21bba0d2c4d90dcd032e0658cbb0336184c04684e5034a22ec63c82d28eef184c04684e50c921dea3a5c613011a139435a877a8d93361c41543cf9b0e0f3a278c6c909e11b8e3648d708d8b1b1427841e599620792361ccb1113105b60b68c868d6305b4644400b82da002a046c08d1911184e046800a8b6f16dc64244198fe210620cdc7f1033506860d084188c230e6c1da838a82d721440b5443592921d2a05ac0b5086906fe0df8a2c831f184c308818e8987018c26141eb904e289a0eec1eb03b912263a384888cef1ac451345fd93661b8a243c067090d0fde3ef83f688ff0ed436141cf876a073a1d3c5fd08fd064603486768197032c3f8819081972eec0d0819b074e2ea40654191833606443774097815e025a312c62514411dce23287770ee608ea3a5c54505ee1c544db88f08b3b15dc2f2859c86eb1d2c3f6837488bf1d1c22f45a384220c3a20ec6bf0b450cae6238449117106460c8841d185a167c1958a2a8dcf1394373477b91760692373c6e703491de60d0819a8eeb1c941e24649944a323c21d86488edf12ec4eb8784819728845dd868101951d9e0c982b889e7006c00e8019082a275c012449594560bb427943c38b021b6c24a4231878608c22f6cd631ad604fa218ce330a0610842f68430809b2884105804c8ecb257438c476384fe28e44a987b280ab01541984751916621dc3a7c2cd057102ce04180b28e7725743b781b702c908c649282308b37288c35f853f0996040c2cd472b80e6019c3b5471389a21cea386c95d031d00fe5108163042600fc069437984fe0de43d9454b85ea0e2c2a583b50c0d1b464db885486c31f6c1b0432b87661f4a0d7c5e50aee1afc0d7816508ca095c2ca854707360caa358c4df0c9d12062408aaf089d18c615f823a87130e6409783888ae710dc368860b0c61148e51084750db615ca093c8c30a46049c358470b944626dc08485470e2a252428f408381061ea237ec74712090926176822b049107360e682248a5b28942fc86d70a5916461d985908b2f1f542da449f916e207428b849e8b1f163c2cb420d841a15b237cc76f156a1c6237bc05f00b6252423184aa85af105416b467780ee19da0ecc6e503b11bc616687fa8ddf30fc224867c8dcf0b4c45d46d3831a0ada361c47d04f2097a1acc07105090136510804d06b2217a0dfc529037d1ae611d8a22875f0eac1d78a36883f20ec20f46ab945206ec2a2851e8d3f1cb44ae87868a5701e4295469d8e5a1b4a279ca2b04960d6c1cf40e185920382278c4f109e6145c6b7444188822882092c55302491a5663c82d286e71cb41b941e78fe2079a289c4bb1162144a026c04d05be217a0d6c41503590b0614482c08d1f324463c8cbb0ddd05ee0bd88988cfb311c45c4663917632ea330c3b50b6519461da83b30aee172a28fc51f1451193e51386db06ad19363ec88248c9332746594643926a24ec51c44fd9ac610bc45e447188e213f2257c21b110605921fdca21114e1b6c1fd84af08f61d443a784b7090a12540b041ad823e06b434a408381061eca31dc3b1070112460b284910966198a31cc54f118118d6516840d05ad14063ca8a2c83ab0edc0ea440b82c20da428041d5881607522cec5450b3915ce2b98a208c631ffc077462588f61f0a30fc3b5071118663b387650b25182611588d28c03105426445ef80ea01ac03b89d7027909ee13d8a228223094c2f74107820e04422fac3b507b911764a4845c8bc71afc33045b594461afc06d40978f2e025a295c05b00ba201c45187a8853b10542958a2c838f314c6288ca5194e071c33d829c8b6715ec1c045a38a8a12aa1f7c8b707de35e2001c1c700051646176838883b3393c28781d88b1f2af42c842658e9e0992029ca211162014a01ac1370069131e26380b10859161e20a83bc8b0b0e5c49840038876185c51280030ffe058a235c5d708d617322b8c46f0bae08522b5c8b10e5a183c41c8237096e1a2c1b944938922086c24981648abb12cc42688448a6b0ae445987ee86ef0ddc07145318e8606fa292c71f0e7d14661cd83b50711142e2c682368a031ba41ba4287944a0a1c25989d70ab218e4303816505ee1c8c48d40eb81d624b21f4c6f507d1093e1cd824e89fb1ef411c44f9861a0872275c7bd0c3d))))) (q (q (q (ReplayFast.packedGroup 6 0x66c62388b9143e1a3c03d87ff0c1603bc0fd42d58cd20b52227cba903ce287c2218572888b03dc0fd442381d228aa1f7c53308690f3e11b849a873f13043798673102a08a21c7c4a50fbe1aba1b2c3ff046d0d8e263816486ab127c6d342a3988e0e7a0f2ca2513ae03d2078c0f1119501ee648807a820b1c2c08241778ef206e40f28177185a16dc15143058b5a141a131c9d304c5079645481e4850b28b417f850082b7056c429406d9442022c03641e59922326414281e482ff243c0bf42fb88921132153cd57054d0b2e354865f07ea081a03ec08100fa165203dc8a900f50abe4548364854f1b8c26242a58a7e1df2151cc9119320794224828598f2110a0a4cd570e421b8c29540dd85e6196a056c2cb1cce0c12036ca2100da037406c402385e60bfc1578a28803f28a400f8a230ac6289442c401f826e008c00f8a2702ce1f64445874712ba117c451872d0f6a02b415f8a22815b228c3ec888b0436097414280ad01620d8c51184e30faa1afc29c84be8047007c5168a2905e6289c09b80230042059c55782a3145a28a45138aaf05e615ec0a442a391161d1c4ae87d911461cb43da82a3057e288a151c21b04ba0e8c1428301015a18cc51083631446088c26881ea84bb059438786b883b3189c314852082ff238434c86c88293289c42c880f144a1d0c36a82fb089d01ee64c844c803f007c5128563144500a635b8338803f04dc61681b302821bbc0468449187e079c454866d0016139465d88bb03e63a445148a2b0532391c51682f31c66289c011802102ce15ec5118c79057e0d9422684f110b2367c00f82f1072e1d1c01489eb13e22abc1c58e670bd60ed46b18625121e01ec36d847b071e07ac1e9817f094e11143f1836280f710bc4708a1f0d02358c6168ba90892158c6488a27057e32ec5dd86fd1ab217b46d38dc10a0a07642518ca5194e19ec19c402994520e5c5118a270d7e287c12e80291442135424a821305be034a014c6b7057e1afc44587d90ee6005c244833900ce129c426863106c61dc427183550955007e00f8023026e05045168a29197630b40d986ef011a112461f81e7115219b445d800b09ca07cc63c8365089a13c45118a270d7e287c010857b1a9e355c37183cf00520974510807b09aa125410982df01a501ee0a08137089228a45168a2b197630b461f81e703661bbc4548c7906ca1134046866d1176353c6ab86e3003e008c42c8d9f144e288c35f857b0042002c27281f309e20f3c014825d0dfa108c364849f1b4e37042828e910532391c71984cd1cce0762014ca2910b228ac20682f30e26399c6a78a2905e628ac63c8c2d03ce112451185631922110c206888b1d220a647238e331976151c1aa8029144e28a41798a230d7e287c1fa86350fba0a8c3a182a7054a02e433b832d14420d743b040299b3e00a41cd8611153e17ac3a38d63085e1e046b588e107de369c6e0850503b207a437e8437116213ac30b40299b3e059c03d8a2714460afc35f888b00522abc51185d700f60afc35f888b029218c43a187090e1e1b1c0b041498fb2247c26440298b2a11940a480290dea0c3a389ca2714460afc35f82570292222c6cf80290dea00fe3ec830e8053289c7338aaf1a9e28a45158a230d7e287c74882991c8e38cc264865f0e8619dc22786fd034e108c24f86c91b4e140c6e081d9056207a4014803e8d8f0fdc2f244d18562057a01fca21022e125416f803e8227252439c85e5022605920ecc4d10e26375c36381f103b1125651583b10929109e2b8813c841b289c26f8426810f004c0078131041900fe5108087007d1d563248c7b05a51c6e1dd83dc8e330fd432f46fd943e28843408ba9177632ec2248c2d1446074c2b18c908b1f17940b284650b1d117622e8a2886af02641ab44698f9a11a235ec577110d0afe35f82be8d57026415b469d831a0ae230ac00f0a520412306c44903a511066ac8422869728ac1a58a95069d025e510847b012e11022f4c8bb197512f61d8838a879f24a425e83ce8bcf024410245b38892239c22145418892110a295cdd51b7e131647086c9097b145c6b540df94420b7c06f448f8db615dc22344798db6289a0c3c1d7030d11de3ce87910f05106620c88b910521d540f3446b91660ae2226cc7914461f2c361843b1922110a216c5f908ed0ff645180b2873f22e434b81a0868f28ac1d8839e868312c42f4431f92921832184c2f501f20e6c20e8a268363212c2ee85e68153252437e409b813606c405485b5144d06c60d8890712020be4299830907622322184c3dd118606c417c8309144e14cc4a3890712020054295841d14450c260d8848f0a660d0451682f90716059c46288c306121c345134309944a197c0df86f5063e0c2451187170d550d0651682f9128e16cc0d889071212240c48087f3092e11ac1a088a303610d0630784e90e3601e404241b1889a14cc51381b107fa288a0d8c44d0a66059c516842d144a1034513809b00e2242448088c305f21dfc1ee80f9068e11e42aa85c7034e06c40c5821d068212f2226c09b015216d4513442d8136113451388c51186016c216870c889b12e4299442d944e0be407c8a2307fb151435f86f687b711142f241b9811a1ad204dc09b1442241c48188b10e7d026e34e8a2d01360a4c48389030e7e22cc2148a1e8137) (ReplayFast.packedGroup 6 0xbd406a857501e201f4459824f056a0a541498171096901f60218a2900fa289451687f9002a0354510808b0b820bcc17a83990aea03c43a28ad71bba38cc21c8db31b3e358c2178d4f191e10ec5dd8779061230b40d0808d0c9213bc27b82f109fe108435f839b0e5a399c3d883ff0d1614ec2ab85390e66164c04785e90ea6086c19481650956126c2f888f90e42391419080ec81e30e6c396865701e222cc12787f708960b8414f856e81e31cb41ff89d70ed608a43f08897056d01f60218a2902760cd406a8a21011601f4459816a80fb28940218a29027628b406e87f90b7a0354510808b066a0ed41d982f307a203c43a2832f1bba38cc21c8db30b82367c6b1842f1a9e323c21d8bbb0ef20c2461681a1011a192427784f705e213fc21086bf1c8a1cb4733825f07fe01f4194850d0bd20b44255812c82e32884045807109721c1c34580ab02e20882096c1e10be21bb416040f1944a275c39680f1025a22cc3fb844b053e1f02096c6bf0e5a28944eb839f025a0d92078c6bf144a17e429f80f501e21a4c3be436586ca1eca041c7c10bfe1464041439f8e5a28944eb85f90afa15fc349820903ca0ffc11b80b30b86187430f432f8d4a0e9c29d413b99762eec3bc812f185a0684046864911761ddc00a83910276367c178843914421a047338ddd008638cc5148a2d0ff2353c2558db30a0617c42108721063e38e43808dbb1b4e13f46ab85df1752082a18fce3314520c7c32384070582078419782058a220c8414c8e44827704ec0a08a2101160812082ce39063d035602180d5020a28a4176434d8a721a2a176ca2b07660bb41a6838a820b367c00a81048723358c21784f6869b28ac1d982ed145a0d3424b83130cbd065e0cb8a9f0b3507f66e881fc8713146c72e42e585ca143a190c6e50a1d0c7e3728e508613184c273400b8016139a182c61309c90b5600584e485a33a4428a42c99d22134a160ce91086507ee0fd8a2480470be401142bb8d7e167202bc06700ad06c642381b084ab004c2f340a9858228b202dc05b0151018603084c280d301a451142478902289a11cc42d144d05fe0bf8422841710642db4105997610e45148a2b05da14bc1c48c2d0366399c20c8d63085e353c3098a250876323c273828b09ee02341788649117612ac08240d5945a28ac0218a2905920a2442c82e9144a082c36b80d50e6d082e15e8a20835722c409a411d944a0d0408e82d4825b14fc078877c820b3a446ee8db3086103e60d5819d07cd031617885028087010c06282f314590316516804305fe03a45154043818a288402180f90e36041207cc04301f228aa082c72d12ba110c04f40d589be1aaa04fc8b104bd010e0628a21013e1afc2a286f7136e114c00a88b1008614cc396831f048e1ccc22188fb04bd010e5168a2b0766095439780151162110c12f84970cc2010a062ca2d013e022c10580c5020a04b427c82ff08860e4c03780651456035400a8342820b027c11c80c5060a04b4097808b0e5a0414359821d05a210a424188a30e361ea211cc0c501f228aa06ac8b311620aec053c0a701a9031651689490e2a15144db80c505f20bcc1c840c58472049c0624239813e28ac2bb8497008503162a286bf0dee1f544a480c48087252435f8545011e28ac1d982550e5e26dc22887150a6202f40cb804304721a0c1e7424f914611aa11cc08f017a065c0b24233909a129c21286d10fc21b4a04fc09f144a17e435f86fa82af1d1c15e409f802a289415484c5013e28942fc8a2d060a1cb417f81570daa28920abc0b502ae22cc24b842882af1ec411c825f0d1619841e340b5944a275c0f2850a813f005451584c5144a055c11986a50d0e110c04f82cd01320adc24b8a2c813f28844588a250976114c4db86d714560ecc2fc8a2d05fe027c3a2868b03760c2407c853d01a2022402b84d102ca1c7c2d7825e813f28b44db8a25144217e41cf812f049e134451088b1144a12ec36b8321013e26dc05a8258873f26dc51288b10bf21344260409f813e02242d242338886014a0abca2d02ae28ac17f80f882af022c515839f1166055c24b848282af289435f8545073e26dc26389490e2a08cc02b889f115e2b442ba821b0bfe059411b8157093624cc49c80a4873f131c35f8545129228941cf84cd084a15dc3cd808f0aea0592260c715136e25242a286bf0466015c26044d18ce62892260c9490a8a1afc18286d704b2023c26086a50a2513365128949088626dc35f85450dee08242be80d1011e015c2ba8165046e1c7c2d787aa80af01d402b439f92921c544db86bf011628942fc828905921cf4119839e898f28ac262882f092e28b2262ca250ac5122e451874709151306232855e820b062c08243ef945a0a2438c42e78e2e0cb206dc39707360b9a062c0db018a0fba25fc00b09ca31e40b644ad861a1852255cd4f1ac610bc47242e791160b9a251cba903ed127e2a08436832b27ac24f40698d7e01a403b81948847358c4878422827f35646b5813e8323329c0c88ca4871f086c1c74443860a28b2211c42f11c10e261d982ed07110fbe4db86bf0a8a16d405e83ee867f289421d8c8f1152326445f8c7908850c16182812f01ba0cfc21143058d7e15144a48304894311d40a7449f911e17f2135c4ad094209aa22fc08d0d2a198a0fdccbb1752)) (q (ReplayFast.packedGroup 6 0x4fa037c06500de029a1cfc8b311461d3a1b1c47b06c6162a05ac5f912ba15644eb872d096a115c05a8171090e1994335828f0922222444f88af1066249c43c83df061d0e56253884d10350d0e38a8227111608dc48285190f05015e2a286bf00ad0ac62eb821706550a46122805b0685097e451802900ce0ac2075c5770db6109a06dca21116211ec14883d101ba097c51487250e3e1c5424282e10e3a03ac3a0402981b600a2088ca21052211e408843919442137c1fd43658bca059407dc0fb03850d8e370865505010d562a2894911161c54016823a869b30b42d943438b2e058217dc5d70cb90ac63ec888b05e60ac2157cc91187e30b417e88e705f5076e63c81db055d03563588c7905a622ec0f387e5032e238432285f1113a1c846dd880d0e02043406a433585820a0c14f837f1c8e18f206ac63d04b60a7c06a432f8df21daa0f1c7a703c50cae23285d70b7e00b208bc8e7032d009608b8024863f119415d431d9776136461f81f708922242135c6e904d6102a016c465005900fe445803e844f26dc4458715044d0c2602d840a85af0d4420a82d70b450ac6158830e860b15c40b242fd89b230fc616844911ce2242040ce571cb20dec497808085eb358c17d864505e90b266b1890f05910bd6217889c85e3203414142d585ce0b52177c16d05a90bb635882d485cf01a435842a385461ac20cbc2af089900264528008813b0b7c04e819685c32884458809685a30f0c0a741298c1e04a2165c8a30d3d0b26217824e856b11041aa42b1919e084208ecd6302390a9614c8e450c7906de27d82a4810b021455081b6854b13d41204231936e0bf410841dd98f20b4a0e5c1dd046235640e54255801a0952034c19b00d20282151c4d90ef20a8a14fce610b410a1e72f82c88507397c2d0425d9ab21b8a12dce6705a1094e733841a849f24a427f42299252140a110c8a90cd905ae37a88e305cd04fe2fc816a80bf04fc516405b80be016a105c1f3072108060d2839083eb1f643fb404d86d601320f2c3b507b9078e3d285c683031d0c20b417d98a2314c0be8180837317542ec83da832f01240af418f846e0dca0bbc2ef081a07442d14171944a12cc334845882d7275c2ac86d5092105060c88436827f0bcc32f413b944a058437f855308ad04d62a4856c805700ac510412f824e155415486d50136063c143412d874211a2095c63706c501863ed872500c1047609f8da6823325742ac8280822304ac510410d864214441bf8e4681eb0a6438240f1872a1be2055c47303ea0d0a050c19b0ddd020e35886b48103000c24f407d8fb208ea034c10d0831014619581b8809b05fc2f84047884617c2021ca2d008628a403e8047114e1d1c00a804d05da11c439684df002e2164208888b08a61f64180825d00a204bc06e405193e227ac35f87d900a214fc35f884b108e1d8c129866f11de1df2028c8c70e121f54096404d802a0bcc4538a250bf21b5c02887470ff2222c026872d0a5a0794041404d8fb228943fc82f30e8e014436b85f9114e28ac1d985910cae01a406d85c3082a0472023ca2d00fa010c51482f301ea288404580a1022202ac44580150d7e011c03e88a3008628a417980f50e8e222c00a86bf02221cb45108aaf13d627c4026800d02ce003c00881410442257414182f508ce1ecc12d823f0faa132c29c853f02c20fdc06d404d80fa010c51482f30fb203d405080ab0e8e222c09d817100fa27c44f588a3008628a417987d901ea028408880ab0e8e005435f872d082a04d408c860f00e2212c423876304a6013407886050d360a9404040f180fa010c51482f301421aa417a816b01b5011e24480470d7e1cb445187d9082a183c15f8080808f05dc006800f002205040238221050603c20bbc2f30fb21d1c445813b02e30ef42648293043a0bd418e84ac809b0ac44ae804c82d719bc315413b90b21afc1798743031614a417a821d0002195c35482cb061e1294096c53b032d03d602187f91451028603e8111144a1f6439688a313ae15740218a2905e60054096888b0e8e028409780690105028603e88a3008628a417987d9025a005435f8111144a1cb44eb855d014217e404080f50db21b2c09d8a250bf2275c07a86cb0db21f644f58693011e0e8a09dc01703121a4404783a281031d1c445872d1146122c11b80830bfe020423685f70af61df4384861a825b010c3fc8a288223010c514811105d9023e047894503ad044603e8a250ac5037e510808b01bd043634b867c81ab0b040f0407d80fa035400a859e81e3119c12d853b082503b62b0848c80fb005403e8a2c811f080429f81110ef901f60218e6700fa288451487f90156023c5dd8c2d03421de40dc82f307de10e46ee8e331b66358c2178d4f011a0c1427784f71b3e0bc427f842119221a045d481e3041605dc64c84ab0be21c8418f8e390e0236ec6d384fd1aae0bec65d40ab825e0372047c0d513ae17e40218a290ff20bcc3968a21011601f41f782f5073602ac459824f0fee0ad42258295052601a40788171107a086c232828d011e2024405810d095902ae0218a2905e60bd403e83ef1442022c06a89d70ff21cb439f87b10c961afc2fc806909960d34078408f85260a54510808b043a088402380ab01a501f606a8851008628945168a210116170451487f905e6) (q (ReplayFast.packedGroup 6 0x231c42384250352012c51381951116007c021808f001209141ba803b06d2138c230807d05ee153c2ee85cf0a8625543378a38811f01fc003877f145501fe51380230352023c2bb8a270046228c3a387d90e2a231c42389b7111615a4212804b032a001c00f804314560bfc03f89f1030a1aec12385310c4e1f340968949068603743c485dd01f501fe51582ff000e007c03f851d067214c203fc0230fb21c544638849136e109400f8a27008625242a2807f08b9023e165803a80ff0aec232836480df083c0ea4023804615dc51340238566228c3a382890116007c5138043011e002416580ab12ba1cb414787b70f7601bc0ef89eb10f6216411f8a29048a09ac1ba840b0b8a0bdc3ea854f0f5a150c01183790782270403f83d6811f007c5138a2b05d21afc123407f814620e2037c4e110b228a401dc2450815001e51380430aee007c35f82470e8600a401d806d00120afc16f808b000e2abc4f5887500de1c240f584dd1116289c301860506d21afc2bb82bf08c214dc231807d007e086c23e89b10c52034c13381b5014a03943af8182800f1f644458a270aee1afc1238603057e077c0c484e30e12001a037c7d91116001e463807d011e095c2eb82b10c4201fc003406d8aee0afc3ec83551452222c51583b105e605dc032c23d065500ee00f82b30053289c2bb86bf048e1d0c15f803b144e15dc35f8029048d00ee3ec835504be28a2014c6050c0621641748a29061228aa00fcdb300ca28a400f8029144e1b6c0d3802585e600cc16f808b01be07bc19c83dd0e06244432f83ad058a01bc1f686a1026a038c0f6860902c606f40bc401f80761f6451380430dba1b3435f8abf003e27ac04788c70e2e10e46cf86d50db62eec3bc8cbb09b21d2c61f808311760abc2788155004a0afc0328e331452222c01481a70116037c43a87030482223404e80b71c8a01b200fc03b144e1afc15f806514520bcc3ec888b00521b743668abf0312023c46387170172391431d801f016d02e601d87d9144e010c36e86cd0d7e2afc0c4808f0872367c36a86db17761de465d84d90e9630fc04188bb055e13c40aa802500ca38cc5148029034e022c06f8703111a01b205bc3b105e60c1c11e8529065605da036c6fd04ba01b415a8d4f0e5a0d64067858480db36ec03685f100f305fc28b88e080db07c4129406580761f644458025144e010c36e86cd157e09141ba8195009606a41138715136e138c20583690c9a0c2c23088490362086c4aa89410a9e173403c82ba80770acc0144033876e00ca01acc3f069900a65d48a2700861b34012895d0e5a14242dd874711460a3c3dc87bb005200ec51481a70db611f405b806d0fb21b7443c886106be11cc445830f057e022c61f86d5097e32ec5dd84d9010622ec1058d9f1b6610e40aa8e331c8a1efc2d38c53085e358c0fb807b084617c40f8850d04b607841608283101a244c6dd889d0c8a353c13683b3006a08bc03240b7944e0094366895d0e5a14242dd874711460a3c3dc87bb005200ec51488588167353c087403b832a056c24c40298052289c01286cd0dba257428485bb0e8e228c396828f0f721eec0598a2910b100a65138025005236cc36686dd12ba14242dd874711461cb414787b90f7602cc7198a2908e61edc30b87d910f200ec4f5829c8077289c0218c3f0daa12fc65d86db1776136404188bb0416367c21c8155192231e42d587cb084617c40f881ef01161f64445829905fe1a0400b868d0cfe2ea4103841f095210dc08e8dbb12260c8412d81e105820a0c08281fd099e07a401d82cd025a161405c8813071902ce04d819505860b92014c74711461cb414787bb0f7214242d382cb12ba1b3455f82bf0d7e1df429c86e90166056c4f58188804b28ac01483b105fe103451386dd0d9a2afc36d81a705be022c06f82b30e6200943ec8a29032a012c38a89b70e9a0c2c0d889410efe0342014cdb3144e010c61f86d5097e32ec36d8bbb09b2020c45d820b1ac628ac17f8e47192200a45158a270dba1b340ca89b7044e022c0c2828905fe289c17180bd0cbe0f741d580b6805328a4719843900520a241498d9f02aa0ce461682bf055e097c0bf8529003e0bf447383a70e4e353a014ce33145228ac1328a27008628ac17f86a900520e6436a8c910db62eec26c8c790b5630fc25f8cbb010622ec10584391b3e05543ec88610e8e228c6b186811752107c361817f0be207c41de89130d6e36ec482814102390ce63e680dc80531f6443082bf0051099651483f505fe197a0c2c7150fb21d1c451804b0e9a09fc18588470362255c4a081850c86241205ec1950e8e1b743668abf057e016c4a486bf0a8a03442d485a70672099431187d504fe26bc05e4057936e015a087c2a70c8a17c444e87211b76043a1deca2b1c8e0a6418043b385e61f34393410f8e02043a1d3c2991b6617c417a81f11b76094e286891304a50e8e32885b085cb056c338400993e20022087c2eb0bf60b94087438b8e420c062868253901a043e12d810e815b094c05681e0853b0c540ad83a2821f0a0c16081e080ef289c26f86db0aee1afc327857108120e2c180813d076a01dc2474065944e1afc39687d9145a0bcc4ae86a90dce0e9c14e806507fa12a42a7853f021e0f2a1d3ca2d05fe116c373427d856a09f444e40a780ea) (ReplayFast.packedGroup 6 0x140435482db1026178407e8249033a06641ec83dd042615e410c83ae803f007c5138043187e00fc514800718f205b442c8d9f087236cc6ee8cbb00421c842f884ab117602840ee4021800e377401f8e331b6610e451488591b3e10bc6b18a27008630fc63c82ef1976007c6a7828b09ee05542108299002e0c841de825b102207841608283020a1c046dd889d0c8a289c0218bbb09b230fc65d84490946065a00fc40d000e00fc514885905e6005c0458a2700861c9c2c2839f105e008c2bb83b5052e0a4c3cd801f0df21bd4118849306c603e40d1852901ca008406c403f8872289c00b843b1b6610bc6b180071bba010c61f8cbb055201bc07a803f00de005c15482ff000e022c206804b03de037409b81310f9a140422d8813062206740d1842907d60f74459872f071a11fc0e7847b01b1012e6d9843900de21646cf8a270086005c61f8c7902da02840ee8cbb0402055445d80f5087630b4025844903b61f2a01fcc8f001600fc003808b0b8100fe6cf803f1a9e0284173828b03ba13dc45d815500ee091403840779c8e043c3e58c790b5501c645681270e1901be5138043002e1af44db8715000e022c2e0806f084a0e5414b8897057901be0038ddd1c6236cc21c808b144e010c00b82a90b82367c2178d63187e0b5465d803f1a9e0a2c27b815508420b9c050823700e201bc513407187ca1a8c723850d04b607841608283101a1c842f884ab117631e4169406f80d6252418f403f800e289c011803f0bc501b623285e2802f001c00b806d1456391403b806f1b6610e42178d63144e010c2cf8bbb0ef232ec26c874b09ee001c51288591b3e055461f8083117612ac2f88ddd0e420bac6a78c91089201f46d9842f1ac62eec3bc8cbb144e010c26c874b09ee367c0aa8c3f010622ec07a8071021d01f6719880d040a096c0f082c105060a7c72b8e590c7a24bc1bd8701000636ec44e86450f9631e42d540779b6610e42178d63144e010c0368a2b0b3e2eec3bc8cbb09b21d2c27b8007144a005c42c8d9f02aa30fc04188bb1c8a32446ee8c2d05fa0abc47384230be21c841758077052e1f6c4178d4f18f20a44087808105ea38cc0f48dbb101a133c380820503fe18f41c4829f015901de6d98439085e358c513804300da28ac2cf8bbb0ef232ec26c874b09ee001c512801710b2367c0aa8c3f010622ec15784230be2377439082eb185a239c7228c91011601dc6cf84391b6610bc6b180071bba26dc07a801f016501de719880d040a096c0f082c105060a7c31e87011b76047463c808080e32ea40fb807a80df0ecc417406d802e0bcc5128007011601b40f780dd026e1f340df86a905b614c4409824907ba0e341d781ed03f205440a58219037a070405d820280db289c021803b1922289c0218c2d03661bbc00b8007011636cc21c85c11b3e10bc6b18cbb0e9613dc0aa8c3f010622ec14c86811bba108c2f8872105d6012c71983bd0642167c12d8bbb03c20b0414181050e0236ec08e8ba90c19012e6cf84391b6610bc6b180071bba289c2f1803f1a9e043c7238127052100fe51382bf000e20bc14b8772807730b40d986ef089230fc65d81e700f5007e4308a270aee0afc2c2839f076a24143ac875b06560c3a00bc03b003e28a47188439192236cc2178d63000e37745138043187e32ec00b8d9f1752066c05080830e9622ec27b81550842008c6a78025095617c439080290642096c0f082c105062034723859f063a07dc0bd403b81d228aa014ce571cb20db449e80030d1d00967188a291ac6108c2f887210c8a22746dd8701020a043412d833503c1008e096882e803f28a47188439144a36cc2178d63000e37745138043187e32ec61685e308921afc07481b308ca28ac72382ff0dde079c041874b00f622ec27b82c90842007c003808b0b81007e6cf84230be21c84406810d04b6078416082830d461094253818103a1005e003808b0b81002614182a5053d001e00385631449001e01182f3003e1d0c3ec8017144e010c2bb888b000e288436d88a710b200940048339057e15c416b4009944e001c5108017003e1d0c0118859004a0bcc3ec805f00521d0c2c38a27114e15dc10689f113d6222c56180010e12090c1b081d9074a01c442380090952021c0768134805313743ea402594561dfc0364023944e010c0038017003e28a44db871511160654301860506d22b0c51084df0db61f640a389f10d36008c17480e91455008e025864d03b2211c004877f1456102c28f852308ea250408a8216803f001c5138a210db6137c39b4017944e001c51080430db6137c455874700520e4400b8a2b081a0bfc00f891d0d361f34088401f944e137c36d873680131df414d88650371001e5138577144e010c00f8007004600ec514807d00120e6417987d901160b7c19c83dd0e2201bc1d682c50cbe1a840fc8077004900263968747114625743d987bb0f72289c284847300120bcc19c86a9007e153c3d681c30216040c03f8a271382102413f86c1048d01fe24e807f13d6061c3b1407f8e5a1d1c451895d0f661eec513850908e6002417980dd0f9a14c43548247085600fc360827f03ae08fc4e088d680fb00ec5148007144e28ac179801f01ba1f3429886bf048d00ee51380230352001c03f803b0b061604205877f145500ee01187d90e2a)))) (q (q (ReplayFast.packedGroup 6 0x1de0f78a1e80b30a5c516404b8e92063a022c7a10f46171a01eca1f004a0bcc51386d50d7a00f40b984b3109a1fd420a89d714560ec411e84f30b4a119c025835d073a01dc45887a503c61e9c51085cb023e084c02285db0d0a09bc02c407786761cbc3d087a310420d22025c7f5082a012c05f81e2809f026446a801512921c542dc803f1442025c23b84db1062086c10488248047008c1a9404d8132287c04585888087289c35f810080630b040f04025852e28b2006c00d0bf2288a006ca2d052e00542bb86d5059a013c04c875101021fec51084bb09ae136c00689d70ab214d42f7876f0ae21cac121876b01fe111c47f85f2801b003411c8a22801b28b451582ff001a0054166804f01021fec04c82b90ea20a5c0218687004a105430086f500fe005436a879b14562884139847b018e01da012ca21097600542bb86d5009a18fc0998031004901fe2bb8030809f1b5439b8a2280870a2451640318daa1bac02185270e6900962f28a21097600940b28a2b01120efc3568a28801b003402782cd00fe0e8451687cd061a13e42b08031057209d41c2400d80fe02dc373800d145902de1498a2c816b31e4511801f187e0bba059cc791446007c61f816c815b25744eb832e815728b400b8a2280df12c403740a99b6610e444d40979292025a053c8b3114610a204bc4650519004651086db012d003e007801101c1028e0038a1e813f04e410e40138e821da40b0400d943e00340098091043d027603b8a2a812b288c50f80071459023e42483f8810328b40038a2280ff28b450f8007144500c609b8095006101f64eb8729070d01de2bb81650bca11cc1d181c280c72894031812480df211c4508240809b12ec0b78675107d012e12081451081011e2e9821480870ed430883dd07e500fe44586d2807b17fc03587c102ca0e6c30880f0805300f451540258ae203243b74023835a0d3a00fc01f143d00860d08c3f0892045a00fc043144d005e513804300421af4010843b144e010c00b8a210b3e391c5158c3f17720a8c26c8db3085e358c0038ddd1976007c6cf843900460a640ee8c79117608040aa80251a9e043c3e5803f00521f3406e4023802e289c0218a210b3e28ac010801f1b3e0bfc7238bb909b21b6c0038ddd187e32ec5148023136e353c02380290f9a036a023ce311b6610e42178d6305da0a2c27b8155084228a4616844901a900fe61f8c2d0892076a012ca270086288423d80530132001c2c280250e9d00a617f8a270086288423d800708520f74012c1cf076a1dd2010ca270086005c510859f1c8e2ee426c877908f61b6c6d9842f1ac6001c6ee8c3f1976020c3a588bb09ee00840c882bf004a367c21c81550052358c0bf868e805317c439082eb00520e6406e857b0d6e0f22014ca291c62190418040259442167c00f8a2a804310bc6b18a270086005c5dc84d90ef232ec3a584f7187e020c45d8c911442167c5158e471b66001c6ee801f1b3e10e40aa8025053231e42d580290872367c5138043002e28842cf8a2b08f636cc0038ddd19760b342c2802300420ed4719809f08421c7c1de8617007e1c82014cd4f021e0abc3e581c703f500966d98d9f085e358c5138043002e2ee426c877919761d2c27b843902aa30fc04188bb1442167c72380071bba28a471884210046353c25580250be200a41c5403f8f96011a011c9b7144e288422980430b3e28ac17f847b11621b6c00382cd0042008c05780c701320a5c15b40239162059412c871f0eb61d743a2809f03ca1072010c2ff0aee288423d86db00d60ac409683dd056e0ed404c82e0803f289c51086db000e0ba42e080990e6d005e6d9842f1ac6001c6ee8a27008630fc65d808b002e10ec2fc86d5087200fc5148e33003e323c2ba800b0042289c0218c3f002e10ec00f8c8f001615d401f8e33145210e42fc8db3085e358c0038ddd1976008c6a7828b09ee012c033807502e204fc20a80a91b3e055421083bd0e4217c425588bb05ce1922025c023144e010c00f8575002e1b542fc8007046e012c4eb895d0e5a22b4207804d01161702026c0b50e8a1a2c2aa86070ab6086c0b2879906761c3c24d829711f2055c3ab88970c5e18b440d404b885e358c5138043187e005c21d801f191e002c65d8d4f051613dc01f8e33145210e46d980071bba012c003808b0b81012e6cf815508420ef439085f1095622ec1738648804328ac72289d7102200842c68bbb1a9e012c151828b0c9213dc45d87e5049e1084286825b03c20b04141880d0e4217c425585c11b3d008e5138043003e15d401f8a291c6610e400b86d50bf2001c04586811b6610bc6b18ddd187e32ec0658585073e20bc16380230aee008427b83b5052e367c61681550f36112439b86f90366108424986ef077a13b4390845f17522eec026401f802e289c02186bd002e007c5158811177600fc5148439144e010c36a80071bba32ec010806f00ce029a037ce331b6628a442c8d9f085e358c61f84d905da353c14584f702aa10841518a2b1c8a012c286825b03c20b04141880d0e4217c425588bb18f20b4a025c95d0ab21b5419484730501008639689d705e6022c1cf8397105e0ffc2a5829709d1007e01f8a2905e6289c02180170daa17e4003808b003e05d415f854d0cce07bc06e857b026e04c43e681c3037e) (ReplayFast.packedGroup 6 0x24461f8c2d03661bbc17686f11a9e0a2c04188bb0d8a05542108a29092a16e40128449144e15dc0028029192200345148495016e367c50f80530b7200943788d4f0d02024461681b30dde11245138577187e37740028cbb0152011c51386db11620042023cbbb11ce01ec15a8ba903a500a602387210be20a9c03d88e7177622c40144047801a0022019ca250daa00cc5138a250daa156a019ca2b0762092c1ad84f30696047c0e185e5109a12cc3fa40298db6004200ec0270122003451482f3144e15dc0028a210db6007432f8495004a011c4588010803b014c0068a29004e02445138a210db600cc6cf8c3f185a06cc37782ed197611240468bb911ce088445d81f3143e36cc17985770032006c7198ddd003a10042178a25191e17440778ba906d6074c278825d02aa238421085f10e42002405482b51a9e04641cb8235005100f604c8a5d01d900ce50f82890b822164214809903262892013c02708fa003451482f30122289c2bb8a1f00a6001c23d84730f3e1e4c510808b0de216e416f87fb017a1fdc167803d0bee289438b87090066034c0a183330736288c150830e804f11f40068a2905e602445138577143e014c002847b0f4e1e7c3d187931442022c37885b905be1fec05e87f7004e0b3c01e85f7108621045128717082a057c24a803301a60f9c39d814314461d0c058832d0d7e219a01fc073144e1b6c01f8025002100fe1798a2700be088c02e82090c7d00c62bb86bf022500563bf833901a900462b884ae801b02440298005144e287c00882cd002a28ac17f8577015623341258a210072162436b8099056e1af400683d5013a015c51140158156024450f801100a6001451388cd024e00c2008c03f002a1dfc0488053002a25240028a2b0022288a01fc017144500c64ae8a2111621b6c23d83c30e8212141704011800e049c4ae8715144e287c4db82450062289c0088a1e80631094018808b0b720b7c3fd8139017a032421e821d0d16024c043833c8063257451088b108f612140314011804a1f7c10485b9014e155451084db002100560188a27002a28ac09380ca8063005c5114015944e15dc00a80070e2a014c50f82ff0072022c2dc82df1446016405e806d057e08ea00aca270122014c50f82a90daa0bfc00a895d0ab2049c4eb83c5013600c41d885b904c201640f180ac8063005c5114015807e02441548015081a0bfc51386d5000a0ec412582610692047c0cf840303c601140e88030807f005c5114031909a0cea00ac091187e289c00d800701421ac46cf801906de014c6ee8401000a32ec00a8e3100e21d5472388bb012e00fc35e803118f601b402b8164806330b461f81e71a9e0bb414586c51b660554210850d0892065c15385f10e4220341418030812f32ec6a78091187e0bb414586c5000e367c0298ddd080210bc6b184ab0fca08a42108db30a1a17c4390880d050600c2038c95d115a04ba01fc77f0551005604882a906b60bfc51386d500a6001450f80cd0762092c2bb84f30cb2005402c80710696047c20180450d4d005615482ff0aee16e42c48099002a252438a85b9007e013c510809708ee088c26d88310412162a066c017144501c619b80708123007c51140538146288a01cca231976007c61f8bb909b2020c45d87790e96005c5108a2700a62ea426f8ddd013228942068c91000e367c50f8439116203344ae879d0f421e443bf8c2d01120afc30885eb1b661124278832b02aa02441398039068e03bc0e9825d00f217c439082eb01b626dc11983170a8a1db2066ca21144e014c26f84d709b60264512840d0059024650f874f017a1fdc1a085fe805b289c36d801f08f6171c08f87971162005c003802d003e0f0c48682090ad500b6342872f04e602f43fb8341046e1fa4345877f0bd603341cd802d10d2163a029ca21144e1b6c048895d01b20f0c511805308a61a2a048ca21144a288c4588a2108f6289c36d80af002e0ec40dd801f081a001c048877f02ce0afc195873703d60f4c11b816504361d0c3a287250e121f6c24d88430172236c11d815902a61abc44a88930c4e0292048c017076206ec2068a270efe12f415f832b0e6e08dc0b2821b0e861c7c387849b050a0f9c08d86df062628a2029c2e10e3e236a003ca1f00a6001c511405380a602dc00b8a2280a70a2450f800f144e2884511801f002e235423d86db013202442148053072622cc13b8a2508aa098442c84b7145203fc122895d0d16242a07fca270db628ac298873681fb02a4004ce33145204141028009018d03ee00b80a31199031615380c481f3288436d847b078622c4208801280c71e5c025806281eb1e5c1b981ab096208da078c2df0aca2882076c04d0ecd032625280c881ab39145158a291c620dfc06a40e5944e1b6c3a081ea802f005c51640e185fe0bcc0748a2a819f081406740138026288206ec5f108421c8406dce33145228ac723829901a9026e2a7872d12460dc404d867081b3007c51140d19c8a034206ac50d01a30bc406340cf8506031a065c2911445032621f8a1e8077007c01d4017802e287a018c031050d031e018825a817f04840918128817b222c34e4063803e0b4202ec05d00c501f603e8a2c817707d451640b9842228b2055c0ab143d00ce1078032816f0acc50f4089803e0aba03fc27d0239)) (q (ReplayFast.packedGroup 6 0x289c2bd80210b7228842fa81370a520f842a4816901ea0f0c3454003800e0534001400580160c1c0df4003800e00bc01b821d02ce32ec63c80b3185a06cc00d8021187e112433e82d311760694003857b0a8e288c51386bf0efa17542ec8257057e008c0148e330016216421c8d9f005e37746d98005143e0094149856100662a9c4da89b1007a01d4001813f192216ac3e584f102aa108400c80750dea0084003857b11660b7c01f8a2080331d3c6a782a70be21c8401a8075003100d65dd8035086e0ad407e403d843605942b787230e1e02f430c83df093622cc1314037803600842a38a23144e008c50f84290b7222cc51080370fb603e201bca270db6002c42c82f30d52001c2bd86bf0efa175412b82bf00660d4420483568067086c430830f02ca2b2c44a8893017a186439188b3093613a44e983668053002c42c82f3000e289c19389b70cbe00943e68425057e01b402d8435071e14ca011c0e91445006636d80188043007c511401b8146288a003c0071456288c1a28016800f001c17980e914450066008806f116a0292003c007002e288a003c0070872367c6d9800b000a32ec5138a1f07060d141c083bb075a0edc61f8019013202046ee87cf0046006c51183810032001c1dd8a2709b61b6c04c83b50aee09dc04282fb043602ec05e823b036e1c2412880e4803728845dd80df00420b7c2dc88cd0ff613641518a2318f2353c16782d3034a22ec27880c50035008e63c8a2307020eec61f8383197603a41cc80a1185a11240f3819680330e041dd800b143e00645dd80df09b20084011800b000a32ec5138a2318f207143e585ab19221b542fc8736804731e41c083bb187e00645dd82a309b2288416f8a1f0116002c06f83b7075a0d141c180070872367c6d980051976289c16981a5117613c40aa8a23014603ec6ee85b90ff61f3c6a782cf0035008651082df143e022c005818b1446028c2dc885d0ff5006e15385f10e420bac06a84050ca6038c073802702c60124083821c8033288c1c183810776289c36d8019187e0d1472283d1000e10e46cf8db31976287c0518ddd01d215dc1cb83991a9e30b419582bf0d7e112439b80430366086c33e860301061d2c45d86c502aa00845dc8089054e17c439082eb0046180c35f80b90c52105413383610035008e01185451c6600ac4068329019d008e195821b04ce166423185d50bb203941048361061e27044e983de8043180c35f82bf01160b7c05e80bb061e08ec314870904ce006e231814e80331d0c39b8a22802b12ec458879b0a4a009403e400b8016288a006ca2b145238cc1df84211a9e052406d400b801a289400a89d714560bfc51383b104c200646cf8439003630fc6d98c8f1976287c051843b0aea3774005802108520094026801d0e9e02f46a7828b0efe30b419584490366079c18786ef136e117c19f8e330d8a0a9c06280dc804310e400c8d9f1b6632ec00d8c3f001a0b7c5dc82a309b21d5445d87790eee289421d8c8f002a275c51582ff082a00840128c790b561f2c2788155144e15d436a8a2108a62aac45983a90fb604ec334881707d2028c6ee85f90762098450f85eb0efe00d439b84370132097413488e10be21c84175804f01b5008600d800d1166289c2ba8a25002a275c51582ff0762098420a86d50bd61dfc1cd832b04360cec3978685023e011200ac019001a289c511801505fe0ec43bf8261144a17e436a8737047a0cac01088b305be288425d805d09b608240794021944a17e436a8737013215d405d80bd0041005651180a3144e15d451285f90032006c00686d5143e28ac2ac885101e22884214808b004a02f42bb8023144e003421c80191b3e36cc05a8cbb144602cc32488bb03e6028c50f8a2b10a228844668d4f0d8a05546ee8a25087631e4647801b177613642d587cb054e17c439082eb0bf203c400a842880470084070839b144a17e4308854b10d204aa010ca250bf20cac0b8886a803b0ec417f823c803300345138a250daa287c14480b7144212ec42b83a9003211bc00e8289143e275c03e8a2b05fe0ec404a86790b820aac1838561006e0c0a00ec05d041203cc2fc8a228037007c5114019944e1b5450f83b9007a1702006c017144500160028017144500160068a2905e602440298005144e15dc00e86f507ea288c01482bf00321b6c01583050045006665d800d1452007463c80b307ea024461f8a270036287c014806905a622ec0d28a23057e30b46cf86f500a636cc1798577003222347198ddd080228845dd808b0de216e416f80211a9e009405e84f1054e031418785f108420cac390823d06420ec4068402b944e288c35f8a1f0962129c430827b004a08242dc8857075100a60068a2905e6014c50f8339085209dc1ee402781a60ab406b4023945612541d8824b06b628942fc8022803b003451482f300a6007451180270052288419c805f144a21440068a2905e600745118a270bf20e64029801b003228ac1d8824b06b60c6c3448023045604dc098802a8053287c04f85b8804f28a41cc83230212015200ec00d14520bcc0488a270aee014c50f8005004e00742dc80250066009c0068a290122289c2bb849500521b542ad4029801a28a424a8091004e289c01485d30b9100a60068e3300a6377450f8db30802007405b8d9f1976) (q (ReplayFast.packedGroup 5 0xcac11e86110ace0edc2478a2101160b7c0718279004d004610d830f0d5e225c44988950ff6288436d80eb1382274c14d877d042a189c00c400380120a2401280010042001c2bd800b144e287c51182bf0d7e004c00180090512000400d8021144e288c15f80130436003c51482f3004a001c2bd8a1f112e224c44a87fb14421b6c01186db0d7e0afc03a8861002226c445a86cf05360d5c314877c804704f420a89c113a60f9c14d874300320852001c30f0476000c55389b513621c3c38480df0ade1b6c0378011116a0a6c3be82150a721282001c00f1452004c1be8001003600845138a23057e0bcc7198009051210e46cf8025187e30b40d984490cfa000c6ee8db319760c3c11d8aa70e2e1c3c0b5856f018204fc0b98d4f00a21d2c1ce88bb1c8a1b140aa84210a1a031c141880d0e4217c401d82a6803306dc39b4013944e000451186bf001e28a4179800905120094001801b0042001c2bd8a1f00ce01ac19585d704ae06bc1cd8945129e08f430887170662159c1db848f1442022c3fd82df031a0b3c0208377062a009c23e8216801f002414480250002006c50f801300120a2401280010042001c2bd8a270db615c40078a22802728843fd8013136e288a009c715031a289c04780c30062288a007c453084a004a004c00100360084003857b0016289c50f84290b7222cc51086db0ae2002442c800f0b82095451480990726197c37a8a23057e016c2a28737129207ac20480bf0a3d00260008a1f003616e451080070af6008451386db0ae22ee421482d905ba22cc2248c2d187e37740058cbb1b3e008c179805f07da0fc45118c790dea0afc229802b02ca2ea439187ef1922113c00984391b6606cc33e86b111ce088445d82ed03e6065c278815504ba01e42f8872105d6159c00481c901ee0062011c0e91445006605481cb00fd004e02d85330869000600d8021000e15ec5138a1f0f9a04dc2dc8a210db6000417c839302d225741e1868b00c21d0448540018036008450f80070f9a16e45dc84d908520b6416e8c3f001632ec32f8c79000201dc1f6817d0026065c2b38ba90889004e50f801b000e1f342dc800b0002216401080190cbe004c1928e330632395c6ee84391b6632ec5dc84d9187e0a8c63c82d31176367c1178d4f054e17c439081a509e2055421083210efe0342009c01b143e001c3e684290032089413883dc8003006c50f80070f9a16e451180190002289c51086db085222cc51482450026289c00d8021000e15ec5118a1f0f9a16e451480190002288412287410bea1b6c21488b308ea18e4057804a802711ec0094019800e287c00d800b0f9a) (ReplayFast.packedGroup 4 0x28b4000801714450006003857b143e000451582ff0006009451180a30b7200e450f8003004a002c0008a2b081a0bfc51180a30b72288421488b3045a1d0c1f48a27033e12ec34283a90e5e082439f86bf0a720f8a001ca230016000451582ff1b66001c2bd8cbb144e007c0518c3f1bba000c32f82890f9a007463c80b31b3e30b415f832b087211240d986ef034a0b4c45d80050016000451582ff0006197c51380070f9a0afc2bd801d0656086c149840d07ce062c14a815d02ce287c2b080a3112e02f43fd88b31442114c01c802d0f420cea002c30f136e079c0cb84f102aa0032001c0a3000228ac5138a1f000602dc2e082e91442026436d87368007001437a800114560ec417f80070af6000c187806500021dfc51540058dea000451583b10016103417f8007144e0afc3e68137037e00141268717068e07342a889491451000e0008a2b0efe289c37a8861000228ac1d882ff000e15ec15f823d0656059451386bf143e028c44b87fb14421b6c0018743079a0d5c3694003800228ac50f80a3112e1fec51082ff000e15ec00a80388003001c2bd8a27143e006c01080010012009414480030dea288c15f86bf10c200440008021001e28a40018a2714461bd40048289004a21841f683f105e6001c2bd8a1f00d6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4040000a0a0000000a0001000000004000800084004000410000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4040000a0a0000000a0001000000004000800084004000410000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4040000a0a0000000a0001000000004000800084004000410000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 58, 74, 86, 91, 107, 122, 156, 173, 175, 205, 207, 213, 215, 234, 242] 0x4040000a0a0000000a0001000000004000800084004000410000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j5.mp hpred)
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
    exact (j14.mp hpred)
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
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j15.mp hpred)
