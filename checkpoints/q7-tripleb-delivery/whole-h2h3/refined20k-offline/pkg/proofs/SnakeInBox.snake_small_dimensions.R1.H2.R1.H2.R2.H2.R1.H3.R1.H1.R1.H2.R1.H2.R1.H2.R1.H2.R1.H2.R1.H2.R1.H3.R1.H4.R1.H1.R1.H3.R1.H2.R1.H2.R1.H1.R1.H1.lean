import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1616bb296)) (leaf 0x1e22c4578a9)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12222408809))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1f23646b859)) (.fork (leaf 0x1ea1d432835) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc758723e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1722844c889) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x188f0a2ac)) (leaf 0x1f22e45b899)) (.fork (leaf 0xc217c2d81f) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x10f18d) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c2344668c9)) (.fork (leaf 0xfe1bc35867) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1706d929e)) (leaf 0x16a2cc52835)) (.fork (leaf 0x1b616c2984b) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1021fc3b85f) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1b63346588b)) (.fork (leaf 0x1d61b43584b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023c4748b1)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1171bd)) (.fork (leaf 0xda1a432863) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16626c49883) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b235462895)) (.fork (leaf 0x1e61ec39863) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xc214426849) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1da2b44682d) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 50 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 61 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 54 7 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(bitC h 29 1 5 (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x14d86a)) (leaf 0x16e2d459893)) (.fork (leaf 0xf617c2e85b) (leaf 0xbe16c0f81b))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1b634c6589b)) (.fork (leaf 0x1021e42c839) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ce35c638c3)) (.fork (leaf 0xd219c32849) (leaf 0xced96242))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x10e1ed)) (.fork (leaf 0x14227c4d81f) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xd619c32863) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x14224447889) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021c436869) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1d22c454889) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x153876)) (leaf 0x1ee2dc59837)) (.fork (leaf 0xc21742d84d) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1ce394718a3)) (.fork (leaf 0x15226444809) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1da3346584d)) (.fork (leaf 0xda1ac3284d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1c629c51883) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1161bf)) (.fork (leaf 0xd219422825) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1be35c63897)) (.fork (leaf 0xf21d439835) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x101153) (leaf 0x5b036)) (.fork (leaf 0x1de2bc5382f) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(filled h 26 (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1646c1298)) (leaf 0x1622b454831)) (.fork (leaf 0xf21642a849) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1be3746d85b)) (.fork (leaf 0xfe1dc33837) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ce1dc37867) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x2b7)) (leaf 0x1101b9)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ca31452865)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1288a0))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x15229c52889) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x176ee62a2)) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1141df)) (.fork (leaf 0x14622c41803) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x10f1cb)) (.fork (leaf 0x1d61ac3184b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1e638c69873)) (.fork (leaf 0x14227c4c821) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1ca19431845) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1d239c728a9)) (.fork (leaf 0x1aa2d44a815) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12c828))) (.fork (.fork (leaf 0xb615429813) (leaf 0x5)) (.fork (leaf 0x1622bc5388f) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 51 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(start h 3 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 56 6 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x14e8ec)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x1b61742d81b) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf61cc3585b) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1d232462889)) (.fork (leaf 0xf21a432849) (leaf 0xd259d338))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1fe3bc738af)) (.fork (leaf 0x13e26c4781f) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xe619431823) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1a22c448889) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e635c69853)) (.fork (leaf 0x1e61d439833) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xc214427849) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1622b44682d) (leaf 0x14f69752c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x15587a)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xfa1742d81d) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1d639c718a3)) (.fork (leaf 0x19626c45883) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1da3344684d)) (.fork (leaf 0xfa1b43282d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ca1d432825) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1d638c6586b)) (.fork (leaf 0x110197) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21d432855) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x2402803004003004)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(pinD h 60 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1626bd296)) (leaf 0x1622bc48831)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1b235464859)) (.fork (leaf 0xfe1dc39867) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x19a31461845)) (.fork (leaf 0x1ce1bc34867) (leaf 0x120810))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1da3ac728cd)) (.fork (leaf 0x17627c4d893) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x18c7112ae)) (leaf 0x1722d454839)) (.fork (leaf 0x1be17c2d84f) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea3b472865)) (.fork (leaf 0x15e27c4788b) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c234466851)) (.fork (leaf 0xde1ac2782f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1181f5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1736df2a0)) (leaf 0x17a2e45a835)) (.fork (leaf 0xf616c2581b) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x2022043c871) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d61ec3786b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1822fc5789f)) (.fork (leaf 0x1ca1b432863) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1aa2644a893) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1ea3746a855)) (.fork (leaf 0x1e61cc31853) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x2023fc60881)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1488e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 50 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(inc h 62 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(bitC h 57 1 5 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 55 6 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x168eca592)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xf61742d84b) (leaf 0xda19416825))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfa1ec3585b) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1b232463889)) (.fork (leaf 0xf21a433849) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1822f45d8b5)) (.fork (leaf 0xe61ac32863) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ee39c71867)) (.fork (leaf 0x16224446889) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1b635c69893)) (.fork (leaf 0xf61dc3a873) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x17a2c45688d) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x154878)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xba16c2a81d) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1e6394718c3)) (.fork (leaf 0x13623445883) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1da3346284d)) (.fork (leaf 0xda1ac2682d) (leaf 0x12689c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x2023045f8a1)) (.fork (leaf 0xda19422825) (leaf 0x11e80c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xea1cc32855) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xb215429815) (leaf 0x6a054)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(prev h 52 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(pinD h 59 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1656c3298)) (leaf 0x1622b448831)) (.fork (leaf 0x1b21642a819) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1be36c6985b)) (.fork (leaf 0x1021e43b839) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x10e1c5)) (.fork (leaf 0x1ce19c23827) (leaf 0x121892))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x2bf)) (leaf 0x17e2ec5989b)) (.fork (leaf 0x1021842f851) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x11018f) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ae35469853)) (.fork (leaf 0x10a16f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1622a452889) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x152874)) (leaf 0x1ea2d452835)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x18628c41803) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x19a32c6288d)) (.fork (leaf 0xe21b435865) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xba14426845) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1822844f821) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xda1a432825) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13e2644b893) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x4e01c)) (.fork (leaf 0x1622bc4782f) (leaf 0x1596ab292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(inc h 51 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(start h 7 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x14f86e)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xf617c2d81b) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1c23746a8cd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d21a432829) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023c4778b1)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0xe619c31843) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ee39c53867)) (.fork (leaf 0x16625449883) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xee1cc31853) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x2023f47a8bd)) (.fork (leaf 0x17a2b45282d) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x185703604)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xfa1742a81d) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1e63ac718c3)) (.fork (leaf 0x19a2b44688b) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe21bc35867) (leaf 0x12781e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1f23d4728d5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x19631c61883)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11f80e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1b22644b889) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c23646b859)) (.fork (leaf 0xfa1d432835) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x11620c05803)) (.fork (leaf 0x1622bc56891) (leaf 0x14b866)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(prev h 60 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x161ebc296)) (leaf 0x1822c457891)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x15222414809))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1c23646a899)) (.fork (leaf 0xf21dc39837) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1aa334628c3)) (.fork (leaf 0xde1a433847) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1b22e44c889) (leaf 0x13e8cc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1578fe)) (leaf 0x1822e45a899)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1d2394628a5)) (.fork (leaf 0x15e2444788b) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1a233464851)) (.fork (leaf 0xde1ac3382f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1ea3545a875)) (.fork (leaf 0x16e2bc538a3) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1508f0)) (leaf 0x17a2e45a895)) (.fork (leaf 0x1b61ec2d853) (leaf 0xba15426845))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1021fc3783f) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1d63346584b)) (.fork (leaf 0x1d61bc35863) (leaf 0x124818))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1822fc5d8af)) (.fork (leaf 0xda19431845) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1a62cc49883) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1ea3646a895)) (.fork (leaf 0x1e61ec39833) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xc214426811) (leaf 0x2023fc778bf)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1546a128e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 50 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1686c9590)) (leaf 0x1762d4598a3)) (.fork (leaf 0xba16c2981b) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfa1ec3986b) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x19231c62889)) (.fork (leaf 0x1d21a433865) (leaf 0x122814))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1e23bc758af)) (.fork (leaf 0x17e2844f897) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xce19431843) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1de39c718c7)) (.fork (leaf 0x1a224447889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021c428831) (leaf 0x129822))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17def42a6)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xba16c2a84d) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1d6394718c3)) (.fork (leaf 0x1922a444809) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1da344668c5)) (.fork (leaf 0xfa1b43584d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1f23d4798d5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x2023045f8bd)) (.fork (leaf 0xea1b432845) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1de3b47586b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xfa1d439855) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xb215429845) (leaf 0x6604c)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(prev h 52 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 58 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x164ec2298)) (leaf 0x1822c456831)) (.fork (leaf 0xf21642a819) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1021e43b869) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1aa33462845)) (.fork (leaf 0x1ce1dc33847) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x2bb)) (leaf 0x17e2f45d89b)) (.fork (leaf 0x10aa13) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1d239c718c7)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1722a453889) (leaf 0x1458da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1776e72a2)) (leaf 0x17a2d44a835)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x2023846f8d9)) (.fork (leaf 0x14624c41803) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1a23346588d)) (.fork (leaf 0x1d61ec3582b) (leaf 0x12589a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1e634c59873)) (.fork (leaf 0x1c22844f891) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x17e2ec5783f)) (.fork (leaf 0xea1b434865) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e23a473869)) (.fork (leaf 0x10f195) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xe615429843) (leaf 0x7)) (.fork (leaf 0x1de2fc588af) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 51 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(start h 5 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 56 7 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x16c6d129c)) (leaf 0x1e62dc598a3)) (.fork (leaf 0xbe16c2981b) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x104a07) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1d234464889)) (.fork (leaf 0x1d21e434865) (leaf 0x123816))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023c4778e9)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x17a2ec5683d)) (.fork (leaf 0xd619c31843) (leaf 0x11a804))) (.fork (.fork (leaf 0x102139) (leaf 0x1de39c63867)) (.fork (leaf 0x12e25449883) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e636c69893)) (.fork (leaf 0xf61dc39833) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x110a1f)) (.fork (leaf 0x17a2b45288d) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x184f022aa)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xba1542681d) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1e639c718c3)) (.fork (leaf 0x15a2444688b) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1da1b43284d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x19631461883)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc4581300))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1422644b889) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21d42a835) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622bc568a9) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 53 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(inc h 60 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x14c868)) (leaf 0x1822c4568a9)) (.fork (leaf 0xc21642a819) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1b23544c859)) (.fork (leaf 0xee1cc33837) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ce1dc34867) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x102145) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x17627c4d88b) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x2b3)) (leaf 0x1722d44c839)) (.fork (leaf 0xfe17c2781f) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ea39462865)) (.fork (leaf 0x15e27c4780f) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e234466851)) (.fork (leaf 0xfe1bc3384f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x151872)) (leaf 0x1ea2e45a835)) (.fork (leaf 0x1b616c2581b) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1be35c4f85f)) (.fork (leaf 0x20220430841) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0x1d61bc3582b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1822844f899) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xea19431825) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1aa25449815) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e61cc29833) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb615429843) (leaf 0x2023c460881)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(start h 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1696cb594)) (leaf 0x1762dc598a3)) (.fork (leaf 0xf61742d81b) (leaf 0xea1941a825))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfe1ec3985b) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1a232462889)) (.fork (leaf 0xe21a432829) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1de3ac7386f)) (.fork (leaf 0x13e26c4b81f) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xd619431823) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ce38c63867)) (.fork (leaf 0x16228448889) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e635c698c3)) (.fork (leaf 0xea1cc29833) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023e47a8b9)) (.fork (leaf 0x17a2c45682d) (leaf 0x14ee9628c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1816fb2a8)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xba16c2681d) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1e63ac738e3)) (.fork (leaf 0x13623c45883) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1da3746684d)) (.fork (leaf 0xe21b43282d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x2023045e8b1)) (.fork (leaf 0x1ca1b432825) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1ea1d439865) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x2102202402803004)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(prev h 52 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 45 [46, 61, 13] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 59 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x165ec4298)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x105159) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1be36c6585b)) (.fork (leaf 0x1021e434859) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ce324638c3)) (.fork (leaf 0xe21a433865) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x104147) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x14227c4d897) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1021842c821) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1de3a4738a7)) (.fork (leaf 0x11518f) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1021c437869) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1d22a452889) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17a6ed2a4)) (leaf 0x1722dc59897)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x20238440861))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1e639c728e3)) (.fork (leaf 0x15224444809) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ba3346588d)) (.fork (leaf 0xe21b43582d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16629451883) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xea1a432845) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1d239c64869)) (.fork (leaf 0x16e27c4c897) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1be3646b897)) (.fork (leaf 0xf21d439865) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x5602c)) (.fork (leaf 0x17e2bc5382f) (leaf 0x159eac556)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 51 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(bitC h 43 0 2 (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 57 6 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x16f6d729e)) (leaf 0x16a2cc52895)) (.fork (leaf 0x1b617c2d81b) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1ba3546685d)) (.fork (leaf 0x1021fc3d86f) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023c4768b1)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x10f1bd)) (.fork (leaf 0xe61ac31843) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16625c49883) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ba3646a855)) (.fork (leaf 0x1e61dc39853) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x2023f4768bd)) (.fork (leaf 0x17a2b44682d) (leaf 0x15269d28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1568fc)) (leaf 0x1822e45b839)) (.fork (leaf 0xfa1742681d) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1da39471865)) (.fork (leaf 0x19a2b44680d) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21bc3384f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1a632c61883)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc658523e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1722644a889) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b235c64859)) (.fork (leaf 0xea1942a835) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x14620c11803)) (.fork (leaf 0x1622bc56831) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 54 5 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(bitC h 29 1 1 (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1616bb574)) (leaf 0x1622bc54831)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1322240c809))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1b235c4c859)) (.fork (leaf 0xf21dc39867) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1aa324628c3)) (.fork (leaf 0xee1bc34867) (leaf 0xc758730c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1b22844c889) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x15787e)) (leaf 0x1722dc4c839)) (.fork (leaf 0xc217c2781f) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ea3a472865)) (.fork (leaf 0x13e2444788b) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e2344668c9)) (.fork (leaf 0xde1ac3384f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x147e88288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x150870)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0xf616c2981b) (leaf 0x20230440841))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021fc3785f) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1d63346588b)) (.fork (leaf 0x1d61b43582b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xd219431845) (leaf 0x11b806))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1a626c49883) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1b235462855)) (.fork (leaf 0x1e61ec39853) (leaf 0x12b826))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x153ea028e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 50 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1686c929a)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1b617c2e85b) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1b634c6585b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ce35c63847)) (.fork (leaf 0xd219c32829) (leaf 0xcf597242))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1e23bc758e7)) (.fork (leaf 0x14227c4b88f) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xe619c32863) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1d239c638a7)) (.fork (leaf 0x16224447889) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1e635469893)) (.fork (leaf 0x1021c436851) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1d22e454889) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1538f6)) (leaf 0x16e29c4b837)) (.fork (leaf 0xc21742d81d) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19226444809) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x19a32c4684d)) (.fork (leaf 0xda1ac3282d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x118a2f)) (.fork (leaf 0x1ca1a432845) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1de3b4758cb)) (.fork (leaf 0x16e27c4b893) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xfa1d439865) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x5d03a)) (.fork (leaf 0x1de2fc5782f) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 52 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1646c1580)) (leaf 0x1822c456891)) (.fork (leaf 0x1b21642a849) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ba36c6589b)) (.fork (leaf 0x106a0b) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ce1bc33847) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x2b9)) (leaf 0x17e2f45d8b3)) (.fork (leaf 0x10915f) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ae354698c3)) (.fork (leaf 0x1de1bc2782f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1622a453889) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x176ee65ca)) (leaf 0x17a2d452835)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x116a2b)) (.fork (leaf 0x18622c41803) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1a2334658c5)) (.fork (leaf 0x1d61ac3182b) (leaf 0x12581a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1e638c59873)) (.fork (leaf 0x1822844f891) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1ca19431825) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1d239c72869)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x85)) (.fork (leaf 0x17e2c45788f) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 51 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(start h 4 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(prev h 56 6 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x16bed029c)) (leaf 0x1762dc59833)) (.fork (leaf 0xf617c2d853) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x102a03) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b234464889)) (.fork (leaf 0xf21a432829) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x114a27)) (.fork (leaf 0x1be27c4d81f) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xe61ac33863) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1de39c638a7)) (.fork (leaf 0x340580a012223846010) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e636c698c3)) (.fork (leaf 0xf61dc39863) (leaf 0x12a824))) (.fork (.fork (leaf 0xe214427849) (leaf 0x10ea1b)) (.fork (leaf 0x1da2c45682d) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1558fa)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1d639c71863)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xda1942682d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x18e31461883)) (.fork (leaf 0x1ca19422825) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x13225c4a889) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf21d432835) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xea15429815) (leaf 0x640a813024043084)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 53 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1626bd578)) (leaf 0x1e22c457831)) (.fork (leaf 0xc21642a849) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1dc39837) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ca354628c3)) (.fork (leaf 0xee1a433847) (leaf 0x120890))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1b627c4d893) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x18ff1862e)) (leaf 0x1f22e45a899)) (.fork (leaf 0x1be17c2d81f) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1da39462865)) (.fork (leaf 0x13e23c4580f) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e234466891)) (.fork (leaf 0x1de1bc3584f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x173ee02a0)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x20220438841) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d636c6584b)) (.fork (leaf 0x1d61bc3584b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xea19431845) (leaf 0xb956b236))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1ea35462855)) (.fork (leaf 0x1e61cc31833) (leaf 0xf15db256))) (.fork (.fork (leaf 0x107151) (leaf 0x2023e460881)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x155ea4290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 50 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(prev h 63 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 55 7 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1696cb29a)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1b61742d84b) (leaf 0x15a29416825))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1d232463889)) (.fork (leaf 0xe21a432849) (leaf 0xd159b244))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1de3ac738af)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1822f45d8ad)) (.fork (leaf 0xd619431843) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1a224446889) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1b635c69853)) (.fork (leaf 0x1e61ec3a873) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1548f8)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xfa1742d84d) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1e6394718a3)) (.fork (leaf 0x19623445883) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x19a3144684d)) (.fork (leaf 0xe21b43284d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x2023045e8b9)) (.fork (leaf 0x1ca1b432845) (leaf 0x11e88c))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1ae27c4b817) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xea1cc32835) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x79072)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15d6b3564)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(inc h 52 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 59 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1656c3584)) (leaf 0x1e22c456831)) (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1be36c6589b)) (.fork (leaf 0x1021e43a869) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x10f1c5)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xcd593242))) (.fork (.fork (leaf 0x101147) (leaf 0x1da394668ad)) (.fork (leaf 0x10f19b) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x63e)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1021842c851) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1de3a4738c7)) (.fork (leaf 0x11318f) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021c43786d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1722a452889) (leaf 0x14be9051e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1528f4)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1d639c728e3)) (.fork (leaf 0x13224444809) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x19a32c6284d)) (.fork (leaf 0xe21b43584d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xda14426845) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1c22844f821) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1ca1b434865) (leaf 0x11d80a))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1f23a473869)) (.fork (leaf 0x16e2644b893) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x4f01e)) (.fork (leaf 0x17e2bc5388f) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 51 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(finish h)⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(pinD h 57 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x14f8ee)) (leaf 0x1e62ec59893)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021fc3d877) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b6334658c3)) (.fork (leaf 0xde1b43582b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023c4768e9)) (.fork (leaf 0x1be27c4781f) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x10e1bd)) (.fork (leaf 0xe619c31823) (leaf 0xb5563234))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ce31c53867)) (.fork (leaf 0x13625c49883) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ba3646a895)) (.fork (leaf 0xee1cc29833) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2023f4768dd)) (.fork (leaf 0x1da2b45282d) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x15687c)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1ba1742a81d) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1e63ac718a3)) (.fork (leaf 0x19a2b44888d) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe21bc3584f) (leaf 0x12789e))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c631c61883)) (.fork (leaf 0x390360680ca18822024) (leaf 0x11f88e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1422644a889) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfa1d42a835) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x12620c09803)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1606b9296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(bitC h 29 1 0 (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x161ebc576)) (leaf 0x1822c457831)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x19222424809))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1f23646a8c9)) (.fork (leaf 0xf21dc33837) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ca334628c3)) (.fork (leaf 0xde1a433827) (leaf 0xc8589310))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x18bf102ae)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xbe16c2781f) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x15e27c4888f) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c234466891)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x3e83f07c0f51e43905a074)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x148689510)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x172ede2a0)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0x1b616c2981b) (leaf 0xda19426845))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1d636c658c3)) (.fork (leaf 0xf61bc3582b) (leaf 0x124898))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ee3d479873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1822fc5d89f)) (.fork (leaf 0xda19431825) (leaf 0xb8569236))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1ea3646a855)) (.fork (leaf 0xe618c29833) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xe214426811) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x148860)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 50 6 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 62 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 55 5 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x168eca29a)) (leaf 0x1762d459893)) (.fork (leaf 0x1b61742d853) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1b632c4d85b)) (.fork (leaf 0xfa1ec3985b) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1a232463889)) (.fork (leaf 0xe21a433849) (leaf 0x122894))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1e23bc738af)) (.fork (leaf 0x1be2844f88f) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xce19431823) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ee39c718a7)) (.fork (leaf 0x14224446889) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1298a2))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17e6f52a6)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xfa1742d855) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1d6394718a3)) (.fork (leaf 0x11e23445883) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1da374688cd)) (.fork (leaf 0xfa1b43582d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x2023045f8b1)) (.fork (leaf 0x1ca1d436865) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xfa1d439835) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x6704e)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15ceb2294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 52 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 58 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x164ec2582)) (leaf 0x1e22c456891)) (.fork (leaf 0x1b21e42c855) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1021e43b859) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x1ce1dc33827) (leaf 0x121812))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x2bd)) (leaf 0x17a2ec5989b)) (.fork (leaf 0x1021842f859) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1d239c718a7)) (.fork (leaf 0x10d18f) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ae35469893)) (.fork (leaf 0x108a0f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d22a453889) (leaf 0x14b68f28a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1776e75cc)) (leaf 0x1ea2f45a835)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x2023846e8d9)) (.fork (leaf 0x18624c41803) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1da334658c5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14227c48821) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xda1a432845) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x115195) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe615429813) (leaf 0x87)) (.fork (leaf 0x17e2c45782f) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 51 5 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(start h 6 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(prev h 56 7 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x16ced229c)) (leaf 0x1e62dc59893)) (.fork (leaf 0x1b617c2d853) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1021f43d86d) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1d236464889)) (.fork (leaf 0x1d21a432849) (leaf 0x123896))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023c4778d1)) (.fork (leaf 0x13e25c4781f) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xd619c31823) (leaf 0xb4561234))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1de39c53867)) (.fork (leaf 0x13625449883) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1e61ec3b873) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1da2f4568a5) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1857032aa)) (leaf 0x1722dc5a899)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1e639c718a3)) (.fork (leaf 0x19a2444688b) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfa1b42682d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c631461883)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1722644b889) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1d432855) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822c4578ad) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 53 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(inc h 60 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x14c8e8)) (leaf 0x1e22c4568a9)) (.fork (leaf 0x1b21842c855) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1be3746d89b)) (.fork (leaf 0x1ee1dc39837) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ce1a433847) (leaf 0xca58d240))) (.fork (.fork (leaf 0x103145) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1b627c4d88b) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x2b5)) (leaf 0x3703e0600b91682a04c038)) (.fork (leaf 0x1be17c2781f) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea39452865)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1a233448851)) (.fork (leaf 0xde19c2782f) (leaf 0x128820))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1518f2)) (leaf 0x17a2d452895)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3bc3f8700df1b43384f05e)) (.fork (leaf 0x12622c41803) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x10d1cb)) (.fork (leaf 0x1d61ec35863) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1c22844f899) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xca18c22825) (leaf 0xba56d236))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1d239c728c9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x20238460881)) (.fork (leaf 0x17e2c4578a7) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(start h 2 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x14e86c)) (leaf 0x1762dc59893)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfe1ec3585b) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b232462889)) (.fork (leaf 0x1d21c434865) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1be27c4d88f) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xe619431843) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1a228448889) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61d439853) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023e4748b9)) (.fork (leaf 0x1da2c45688d) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x181efc2a8)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1ba1742d84d) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1d639c718c3)) (.fork (leaf 0x19623c45883) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba3344684d)) (.fork (leaf 0xfa1b43284d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x2023045c8b1)) (.fork (leaf 0x1ca1d432845) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1de3ac6586b)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1c23646b8d5)) (.fork (leaf 0xea1cc2a835) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x610a212422843084)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 59 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x165ec4586)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xbe1742d853) (leaf 0xba16c0e81b))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1021e434839) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ce35c648c7)) (.fork (leaf 0xf21a433865) (leaf 0xce595242))) (.fork (.fork (leaf 0x107147) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1be2844f89b) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1de3a473867)) (.fork (leaf 0x12223c46889) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b635469893)) (.fork (leaf 0x1021c437851) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1722c454889) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17aeee2a4)) (leaf 0x1722dc59837)) (.fork (leaf 0xc21742d855) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ce394718c3)) (.fork (leaf 0x19224444809) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ba3346584d)) (.fork (leaf 0xfa1b435865) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16629c51883) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xea1a432825) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1d239c54869)) (.fork (leaf 0x1ae27c4c897) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1ee3646b897)) (.fork (leaf 0xf21d439855) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x5702e)) (.fork (leaf 0x15e29c4782f) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 51 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 57 7 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x16fed829e)) (leaf 0x1ea2d4598a5)) (.fork (leaf 0xb614c2581b) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1021fc3b86f) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1d636c668cb)) (.fork (leaf 0x1d61ec3686b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023c4748d1)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1161bd)) (.fork (leaf 0xe61ac31823) (leaf 0xb6565234))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1a625c49883) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xf61cc31833) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1da2f45682d) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1887092ac)) (leaf 0x1722dc54839)) (.fork (leaf 0xc217c2d84f) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea39471865)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe21bc2782f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1c632c61883)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1b22644a889) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f23646b899)) (.fork (leaf 0x1ea1d432855) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x18620c21803)) (.fork (leaf 0x1822c4578a9) (leaf 0x160eba572)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 54 6 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(bitC h 29 1 4 (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 61 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa5e73282971ccd0d064518be285d30ba45f4433f8bd6175a19ecbe70676312c1ce433b87422f9a19cc20b0c450cde2438be6813f027c5f043358ba62faa199cbdd0cf61fe43e5433193c6072c4f4432f83e220ac3b58762865b2dcc5ac432b97be1e1c3f3432983e21dac3b143279242278a192c9eb192227a2191cb97132a278a190c1ed17bd0c7e53a8a7703bd0c665cb8bea860f18342e74305947e29145fb43018c1e2f8217dc9f105f50bfe1ec83db03b90ba617489d305f727d40f142f98f0e29dc3b142f397be1fc464087ea85df046c08e81e085db2e145b985d685d7264c4cb81de85d32fa44e781cf13a50b961e883cd03b90b8e1eb83d503b90b86845909a84af095c76342df84ae3b1216ec2571d850b2e12b8ec08583095c75f410b8216377215dc10b1bb50ade0858dd8856b042c6eb42b382163752109c2131b9d0ac61098dcc855b084c6e542a984263722153c2131b8d086610c8db0854708646d7429f843236b214ec2191b550a6e10c8da8853309046a7429584823532149c2411a950a1e1208d4884fb050c696423b8476347213dc23b1a3508f611e8d0e84a708f4686423199fe094c1188cf084ef094c676427597ae1bba139cbd30da509c65ea831884df2f7c2c5826d8f021fba133c7f50ee21f22131c90f159e24e2130c1e70d96267c363425d9db2248c76d42579d76000475e423f930e262c5fb423983d22f7a11bc10d005a044a119cb2b17be015c5f3422994f229ec0ef41b5836a1f2a10ccda503e2369a109cdc31b8a05de3c68bdf02ee2f82108cdb3185636d2085cdd103fa374a080c1011af5002e0058d8b1af6084400582350482362c0858d3f1a9e35840058d8d1ad235ca108cd5318463552085cd7b1a6a306c69b400b84ae042c1208d51046a350c11f8d330476348c10c8213045208cc11b82110016426484b8cb28017002c66042118422333a11bc23719b108ce1198ce6845308a467b42138426341a10cc2391a29042e1208235028608ec11e8d651ace354c6aa8d4f1a7e350469a8d2f1a3a343c0858231043233bc6788ceb19be051466e410b99fe33e408542579ad235da129c25319b6079466e42538432337a120cd4503f2351a11ac143047e34c20a1c24104a608d411882191a02340c67d8cef19e233ac66f814319b9094e11e8d10848308ec68f423f847e08f411c8d12847f08ec690423d9a12000c685423b9a2e079c68c4239842608d468242138452084c67a4229846608a46724233846e08cc66b4237846e08e484b9095196108e60058cbe846f08446664235842608c467942138452084c6714229846608a466a4233846608d484a9093195d08d60058cbc8467084466542318426086467042138452084c6694229845208c48499091195908c60058cba8453084466442198426334410c8229211e42346544229801632da10cc2111989084e10982192122423c6554219801632e2109ccc704232f54661400b97a232d2004c00918da002a107c00918d6002a105c00918d2002a103c00918ce002a100c00918ba002a003c0091886002a002c005180e001a0fec005180a001a0fcc0051806001a001c0051802001a000c00117fe000a0f8c00117fa000a0f3c00117f6000a0f2c00117f2000a0f1cbd717a62fca0f0cbd517a22fc20efcbd317ae2fba0eecbd117aa2fb20edcbc30015076659a800a83af295400541d5926e001a0e9c935000d07464998006839f24bc00341cb9252001a0e4c927000d071e4928006838b23f400141b391ee000a0d7c7a1000d06b63ce800683571e6400341a78f2e001a0d2c793000d068e37f8006831f1be4003418d8de6001a0c5c6c5000506263618002830f1b0400141858d7a000a0c1c6bb0005060635b800282ff1ad4001417d8d62001a0bdc6af000d05e6356800682db1aac003416b8d4e001a0b1c6a5000d054634f8006829319c400141478cda000a0a2c6690005050e33380028283001c3328004827f001c3318004827b001c33080048277001c32f80048273001c32e8004826f001c32d8004826b000c32c80008267000c32b80008263000c32a8000825b000c32980008257000c32880008253000c3278000824f0024324800a8213191400441078c7e0022082c63d0011040e30f800881bf186c00440dd8b4a002206bc5a1001103562ce8008817b166c00440bb8936002205cc333000902de1988004816b0cbc00240b3865a0012058c32b000902be1948004815b0c9c00240ab864a0012054c3230009029e1908004814b0bbc00040a385da0002050c2e90001025e1718008812b0b740044083831e001203ec18d000901ee0c4800480f3061c002407782fe001203ac17d000901ce09e800080df04ec000406d817a0012035c0bb000901a605c800480cf02dc0024065816a0012031c0b300090186057800480bf02b4002405d8156001202dc0770001011e0378004808701b4002403f80d6001201ec067000900ee0328004806f018c002403580c20012016c05f000900ae02e8004805300b4000402780560002012c0290001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xbe60f882f884c31c4c41382608b47161c00484850c5e191a2d0cbeb0bae316c2e9437b86f60452197ca77065d167e44f8be2817f07e405f459d8fd62f7a2cdc5d717d516662e78bea8b2f17645f545958fde2f7a2c5c7cb17b90ffe1ff8be88b0b0004480420b84162ec22c0c20f0c7103de07b8bd88afb22745f1457983f21c1a2bbc9d517d115d64e88be884eb027c13a42f180020bc22b9c9d317d115be00186b28ad7080452c456992fa2f922b2c97b17c915860f8814a87fb0ff45f4440188022fa2201c40317d1101e2038be8893f080424f455b83fa1e922a9c1e700fd03c60788bd881f703ec5ec40f381e62f6207ac0f517b103e607c8bd8805f0794017419183fa06420f5c1eb17bd07060e08bdc837706ec5ee4071800601c20dbc1b717b906f60de8bdc837f06fc5ee455183e21d8a140c28117c10a0e1418be085cf001c1734285850a2f821cdc39b17cd151e3e38bdc8a831f245ee452f92e62f92295c7c317b914a64ba8be48a4f083c5df452592f22f921d1c3a317cd0e661cc8be68a332d7c5f5451780122f1a28acb5717d5144e4518be28a232d845f5450d96ba2faa285cb5917d514262e88bea8a0f079c3634505913e2f8a14fc89b17c50a4e0048646847b2f7458887c6808301045f2867d17b9031e14f80c71b3236446c78bd90245031e1498bd91ad235b411e8d53018e3552281cf7f078a3e020dcc1b917b914061a4835103b913d606880cf03b913c640c82fa89df2f7c0ce816f047113b670987fd1c2913ae25681dc89cf2f64062812101e909b65ef87f504d913965ef82f3034a1fe40f144e39656138657d8c9315e5124e2498cfc86bb0d7482f44df86ba4172149c2931b0909fe13f8d2883d307a469c44db96462bea269cbe9122628f44e744d18fd22f7a266c97717c9132e1248c2d049913265f4847317ca244c4eb44c7a0722cb481d44c39efe27dc7c044bd901208740f1800503c112e675082191d3d127673a8e591ca1116e2288c1f08b5126e468889a89331c4444d4497915a227224ac58b17cd0e7e17f85da860f05cc5f042db93e627bc5fb4295932a26641838bea84fb16240cb85568483250c11ac67912e908665f182db11aa2f7a109cbdf16560caa0bdc16107d905ae5f2816b02f625ca108c41313ee2fa20a1c39f17cd042e0f286728203267c4cd81de81ff3cb41df8f2e8017084424a810b042608ec6e08219052a09f40058143046a09046d08d8f1b46354c6b480ff1aa6363c69280d317b103fe6968d410202354c6c78d3501fd04066a78d3d1a9a358c6b981011b0d09f613e8d5d1ad235c214acd69052a35cc6c4800b1b4512566ef8de8842337f46fd84951bd608446f64495847636f415882bb0547377c6f3423b854612541498d8904760a546ba44959b3e0a4c6c18d7b1b3a36446128d8e852708ec6b48d70847b08c46ac423b846209f46af42318526125424b823b047a124c118449784fe34aa24ac1e91a75124e67c805919f5124675680071d5d122e77380051dd112265f38ef5069e3bda241cfb909163eea240d02f07d640c21aec35d20b617b482c435d86ba2faa23ed07b041e41f214cd0830012421214ac27d1ac60a640f482351a7d09f614a847d04fe09f223ec1e91a7909fe6928bd90126349a0f6c27f17c107a669a809f1a6d01de5ef81e900ee07b223cc1f903c111de48889d688eb1e043f6446f947611b651c8bf688d74034297900e88cf0cac0ef446597be1fac0d2817d03c511865f4845f1932275222fc9cd17d106965ef83e7034a1faa221cbeb16ae32645af443f8baa2faa21ecbeb172e29b45ab443594ca299c0ef44318f8a2f72216c053073110ae10f822103b910965b78a5d16c1056614581590499107e110807e883b158c25584f68837148429181e0882f12fc25e81dc882b2f9c1cf83a3182110464c2898f03c510365f48913145e26745b7840488172fa44e98c8f13a910164e78be887f70a340f043f9812203ca1fbc2c511390fd68068ad3201d0fce5048a0d03c50fbe5f481e30d920bec4ea43ed848e305412543eb96262f921f4c15b06850f9e3f38bde80b301645f343e597d2105c2f8830907f90a8673282a11ccd0f8e40b881317ed0f565ef8be706de16241b2839903d202a403b81e087972f8c41c889c806300c45ec43c99276077a1aed05920b60d745ba8be8878f1fbc63887ec878b280c4fe81e2878724f453c8af4878324242fe83fe83df30bc0f743af94e229bc0ef439d873a2f9a1d6ce191c5d0eae73282911ccd0ea65cb89ad12420e9e4f68c7513cd0e864eb8be8872f12a419f43938a6a2fd21c5c76d0ec50e1e3c38abc84df16241374385a086081c8224383a01a403c56e8adf03c50dfe0f1890d13ad0df6523832486f73064088437988aa315c22843779ea23d9a1bacfc704023f221b6d06506d90dce2f585d286e312a42e8436f97ce16241ce435b86b641ba1b6c35b20d90d9e1b38be8865f1e1c197436b89460da20d5cbdd0f8a06ac3e1436997d6183419f436788063124202436597be162419043638fee1fec5fb4361a01a1494807435f97ba1f4c3e2435da0b217fc82d435ba0d2082c8354359907620e40ef4357935e0d5a0c4c18903bd0d5e4d681de83e707cc5ef4271924609c21a2c7c317b90d0e27d8c4909f90cfe5f58223067d)) (q (ReplayFast.packedGroup 6 0xd341a381dc8d63026c05f46af809607aa356cec906123b2a23dcfa908f63eaa28fcec90c8a3b2a28ec51f0a391aae4f6818f13c51aa64898a928d4f1d942a846a58aa2077a2a9cf771f19020604085528d47015432f4317862e0bc2350c0d517e91a7e23484528d3b31ec218469b9fe2401480c4699890e116a34bc21103c11a5631e85df06b617b4151836d0575147628e8bf48d272c445958af68d23115c62884528d1f390c72c4525899a323429245078d96141a346c67903bd05f633d84cd02fa10c2345cb1115ed19de33b810a82db14a40b6856886ff2fa417482fb0d9e0dfa13ec56304f91a0e37285068d0315ec2ab467f82ee2af233ec5a717b219cc017467597d22e0c26946738192032c0ee4671850230bc14141c18216077a0ddcbdd037630a40e0466f8cd60d62336c19903b90f061e08be88cd719e408544a5894e12940ee42d580660b52334c15302e305c42b0466794be29840ef4665920e1612331c1dd0856052a275cacf15a2078a0f7cbdf03de0c82255cb0b15fd0fe625584ea85ab2f6415e83f8859b0b3416a8bf48cc3231c455859e8cbf00cc0658195005d1976117822d03b9196e5f585eb044e142232ccbd9057a0214079465785fa0bc232ac219053d194e0b785608ca307dc0fd81e08c9f02441ff464d97ba0af40a981b88c971c24283447b88f628f45f4435386a60d540ee464994d229ac0ef4647946e2f92322c91517c9190e5f48a2f080919065ec80fb182e03d231fc08d01ed18d680882de8c673fa480145d79fd23ff215bcfdb1f5e0ada2eacf851f31174e7ad8f748ba33d6c7b745cf9e663d222e3cf091e3912267848f2284f709ec2444491892212222dfce6b1cfd16ee7358e84897b12f472a45b99c7e39522dbce3f1cb5125e24b8e2e85370a6c70545b59be2382a2d9c29b1c0916c66f88e048973122c80985d71ff5122e24185d71ffd120e241848b0baa3f72241c4831fd5122e16082b70ba63ec2160c2c10ba23e6a160c2c10b9e3e1a160c29d0b8e3dc214ec29d0b7e3d7214ec25d0b763d2a12ec25d09723cd212ec25d09163c7a12ec25d04f60a741608ed084bb0974785427b8b6209ec2dc8e968b6316b42db8e808b5b16a42da8e6c8b5312f42d98e56897b12f42d88e40897b125c2d68e30892f0acc2d48e1a85670a6c1598e0685370a9c14d8df289032f8c0cb849717b911f6401821509790e2e5f188d10e1a226a1c2c1f114d620e41c5431d976a1bc2186c6350639094e319830c846308c46bf82530902365a153c231054e11f46c0435d870a0d722f2c5e506b917c61c285f08c7b17942f8463ba016407a31cd009203d18de805901c8c4b402480e46239fc63fda310cfe31fe9187e7d282dc8c3b3dec7c9461b9efa3e4230ccf7b1f21185e7a88f688c2b3d4c7b346139e523cfa308cf2b1e81183e15a8f1484af3a2c12b46099d1a095a303ce611ced180e7318e788bff38dc72545fb9c723932005c00b1c4d17de0058e24846317dc1188d5a8bef355c6b74299a0e60a6215dd07105310ac68399076854741c483b40c7818e383a13bc0c71c19002e063800b1c2108ee13b8df4818f17dc15182bb0562031c11d8dbe8bef09dc6fc45f584ee37da14cd07505310d6e833835a86bb415c1ae45f1a0aa0d7226fd05309bd17b682884de870b40b41c245e5a0560e12249d0290925177e813849285bf409416f45d9a0460b7a2ebcfe7090717547ec42dd9f6e0b72165cfb505950dd67d9837509063f021bac3751f9d17562e985d51f5a120c7de45d586ea3f2a2e9cf970ba33e0c2e7cf6d0b8f3d642dfcf470b773cc425ccf1b0917097478342b59dae0ad2156ced505590aa676982a889133b3c14e425d858212242458ecd04ba3b72245c48b1dd512262448ef884af3a7412b42879d360a1a13fce9904fd124674a827a858316e416084911d2612e4751449189223ac22dcce7d0b6f39a42dace530b6738f42d8ce2d0b5b385c2d4ce0305670a6c6f742a79b2a094a14dc4810b520acc1538db71b260a6a2d4cddf1bc112066be847d9aae35aa0f4cceb03d10b8667481e885330b8414c847d21010a6614c908885c30b84240847d20fd120614c9086870b0e148208481206d0e161c2904a8927124c81f84812069124e1c2904885bf0b7c81e848120650b7e1c2904685bb0b742418fc485bb0dd47e942cb8596120c7e142cb86ea3f4215bc2b709063efa15bc3751f990ad615a82b704ba3b9215bc48b1de50ad62448f00855b0ab415a825d1dc50ad62458ef0855b122477f42a985520ab412e8ee0855b122c77742a989123bf214ec29d0552097476f42a989163bb214ec4891df5095e12b829d09723aaa14ec4911d710a1e16f828709723aa2143c4911d6d09fe16e827f09723a9a13fc4911d6909ee165827b09723a9213dc4911d6509de13b82b7018e36ec15642779bbe3792129c253056a0aa414e8db884a7377c6f141e9850e07a413f827b04a609dc24945a780822f62247c48f17cd0cde49f8945066e114220fc1e7013a107a0a5c1f1033a05bc0a544c988d213222d2c46917d22dbc264447597be1fd423a407f83ce021403f449997c6234424c40c183ce030404e807e858f12645f1420f841e0b1c31c452383e20e2a1f4c52307d110962128bea801300245e3426784ce2f72131c00504c5) (q (ReplayFast.packedGroup 6 0x265c37283248fb708a428a46578cae07723ecc99517d51f5e3b785508fab29b45f54435825a264c49084348fa32e0429347cf895e12c40ee445d890e11723e5c5a70a5103360668bd88f93044c60781148c3f187c31047c7927e2f923e2c0c3032a1bea3e1c3b9077a2fd23e0c2b30e9a0eb40ff8dfe8f6f1edc2618be8822f044c608811680bb017403082488f7f3e243dec7491f3a0dd2338c67117c101a6033806d0491018e031806904911bae3fc86ea8f77082417344f19c26385407984f08d63008400f801907f61ac23dbcf7f08323e021decf2d077a3cba21ac435121616121dccf2f1e5a0ee45f343bd877a2f9a2eac5d5056d1ed6797895517c90f264a083c88f671c5438983ae8f6329c457940f981f22f62283c2eb0a0d0d3e1a78be68f5f02d40f047ad88360196122806504951eae72c8e6e8f5317f4048824e854f2f646b482a68d37191434d41c3807207ec0e142a18452251c2c2400991ba002214bc2a1052e2fd2358c2ef0d610fee14583fa85ab2f642348bd901960b523d3cb25165e0b6a3d2cbeb0c1a088c2d047a3934a26a40ef46ed8abe1bb21c9cb970849086e806900f08d60e4a0e2c31f0389085e10b821b17e91dd629b81e115ba1dd23d0cf8d20323e8480282cb0f3f19147f8440d812210323cec7150e26077a3cdcbe906061e4a3ccc0910126190a3cbc10d183a043a0b8c19d02e11e0e5f187150f051e563fe82f28f272fa42038c1708011e4605981e08f071e0c5f1478f80ae0dba3c6cac719022b023b1cbdf0ec61e2e5f38bdf009e16241ce804706c91e26026837a8127024c5ec4785873a0cec24a892315791e0e456857c8eff20a45b98b628ef724145f24779809a04523bac00303c51db649085848ed329a4332428197c20a1460c82808ecf054c3b2c2bd04891d8e02b83d48ec3055c27b4665927619923afcb2b0ebb24fc37c475b858a09122b4ca5d038b2e5c5b140f597b222b44588bdd007203d202fc11100be04320c4c149038a06220e8c46907a61a420b6c56902da07440f147598ab21a0210ace131c2a085410e81e080f3091403c82488eaf047c0908bf482cf053c0b3856086e32fac2f483708ddf01a40318242854f0a9c09146e98bd61bba324c2e50d3d025e2f783fe812b025c04a83208b6719243324497898e1ba20f4c6d91bfe2f640f48d690b662f7c1d68705092d08ee36c8e0117be2f746f681ff0476382470e4695898e1a522f2c4c70bc9122e23d87170d5a147c36c848a8c3f11ec30f42b78e2e11ec15b4635898e18d22ecc4c70bb1120e36c871708f61ab428f848320050dd623d83748beb1b642fa44918a3e1242154c51f055116b636c86ad0b5a3a12156c51f0559183e28f860e84ef1b6413b47558db208ea14dc6ad0db20a6a063c6d9018d0a76356851f0db20a747b7427b8d5a147c36c827a897b1b6435684bc8b531b6435685a884bb1ab436c851f04ba3d223a9c6ad0db216ca3a7c6ad0db216b473f474d8db21ab424b42b38db21ab415942a78db21ab415342318db21ab411845ff801617fa2fdc00b0bf518f6263863c86bb131c1ae45f1898e17c2249c4c70925177e26385de8c471c5c31146218e2e1882165c47b05950b7623d8fa705b91d2638b8fde8c8b1c5c7f043098c8a0c245f4474782e615821c5cbe3071623440ef8709053d06e60dc803d037d126e24d8be28e8b2fa40ef8741120a10123a1c3ab1ce503e607c8c0901ed15d62ba8c8d0ae51d064d089a303bd1cfe06281128e7b2f742c58c7d08611ce673282af1ccd1cd65f480910bfa0ff2398cbe908d20d9a394c6ad0db20acc1d6849709da3802393c09101261012392cbd901ea305407c472381160a3412646e38bfa1b8a390cbe30a0a144c38683588e3f3c6479e871d9e423c0c786470f8e2e11ec7f28f191e1e3c8479e8f4f1ec63ddc7c68fa105963f847f8870f1fda3f7c1ba8f9d1f123dcc7af8f4d0e373ce478185c68e1f131c80386e70c7617c42ef870b86b617b41b6870e8bef02445ec400b8db217dc38d8dff0e321c2c005471b84ee002a38cc1ff1bd51c5e7ea8a731fad1ab60f48bd88a3f147c3568be888f72f6423d8be48e1f41e414c470b8476031a383c5830aad1c162768dec8e072f7401985630e03057c0dc4049809200c401741239b22048c6c746ff828a077a37ec70b0e1e077a0e7c0530df5071e0e781c713d91bee019802e8d932c2436446f996222bfa37bc31505e11bd605c841903c1176e2ee85da8de71d3c3a68bf68de301f40f043b5876a0782377c60d0bb502665ee87f50ee2099c637858a8103026404046ed8ab22fd2375c7f503c51ba6803863b0d2a1b9e80c901b06c23fe480046e381221afa370ce13041a3852170c4ed1c0216c2118cd69046107a6170804103d11b767868f2081e7384c4088e14807703dc01d80f283ff384c0ff8e148db70bec1d38325123e1b7c0f146d99b6a05846d946d785f616920d7cbdf0f022b140d785948da72f743b888110a811b464fa86df13d11b367f6900086172fa43228bd106151b2658883eb0d762f72363c0ed09950a9604582a509951b1615182ba8d87384c4048e148d83290c5fb46bf82be091235ec5eb0bb51ad653c86b48ad71c8c2b543f39efe0fcc7c046bb82be13f235ccb1115e91ade1d081a308091ad648285848d67) (ReplayFast.packedGroup 6 0x2fd230ac601170613da28fc60116de13da153c87f054d0f4e1e988b90c29125e45c8496898f22c443f87c0850f0f4c43f88b1050d095e1e988b904ad12e645c83d30e1d07a643f88b103d1122e458887f0e5111ee458887f07a6188c24542df87a622c443f8623098e1b6438b847b0a3e1ab425c82de89070f4c458887f0c46120a2e7c3d30b9d16b643f88b10b59185e1e9861686ef0f4c1bb429b90fe0a6a14ec3d310fe22c4311829c84f722c443f827a897b21fc45884bc8b5321fc45885a884bb21fc1e988b104b91d4e43f87528e9f21fc458874e8e9b21fc458874c846321fc11843ad91620eb22ffc8b10bfd002e458800b1c6e39321adc8b906b50db645c836c91c30f4c7a648df916238d246ec8b11c65236e1e98f4e884b29b45cb8511084a180427b4045808a00ba2cbcbeb0b2e30fc28448d98f022b4443748d582aa1582467c15f0bd613da092c2cf024a1fb2466c1650ac1232e27a84508d430bfc28440df89f61a8427b80df09f5232645883d310fe3c6412e470b917217c438548c78756393a461cb6f01222fa2460ca6d09c516ee2dd827e917f2c245318af4917b02e404181e0917701ac02187ae829b05342b0485d82be217245cd0611742418a1e9cf4307a63d0c4cc8f4487a72fa41e98f448bf722c471a85fa893b397c24e478f8f1e2f9a45bcbeb14da1462157cb1115f50aae15782ab03c122d60aa8652916338a41128e2a8e872f847288e5d0e85229e5f585e9079e1422112c22517c1229627f8c2d09f5228e1fd84ca914300fc0f0489f8f3e4012336c19b0cd9074e2df8490839307240e9878c913b38ec1d58e430f55226e2f5824a9123057c44841d5895217ac35d41cb839607543c64891857a1c8a447c487018a1152444c487018a1162159c87f1af6048c15947a383be1e8c2c2488787ba1142441c15702952206153887f9aa603346aa48559c8a396442a487d8cfa3c921b8c5e909520dc461f859690f71d5c1bd46bb8ac61aea22bc469018a115a0c2c18b030a279a43cc93d1286077a43bc825104e077a43acbe908aa114451e89b1074121ce5f48a2f074121c61ac8be290df2b0c6488ac490db06740cf82fe90d711fc231845490d3066c0cc82fe90cf2fac25987a4806b2f7401c8035036d19065ec811d0c81202613f8e6f1d051a5636781e2880f055427b42b580a62f9a033c3ff00ce101a13fc62304fd0a1e31182b484af188c3018e5f04ae39cc3078e870c260a1c1bb867d0c323c9430f8f3b0c4a3d3c40486948923188c24848658c460a1a304c6230c11218e311825684bb188c12e486197d22dcc202459d91a2167224bcff90582401424b863b1fda1a547f283f5203101460688051005d19065ec80390c811a6e1348259099518567868f2710be18447a786151ec618647bb861f1f1a18943f1869b0d29217e793871e865b2fac4ce832c83472fac4d3851482db068c4e089bb02d921762fe824490b70fac53e8a7309ed216670988191c2921561d58e6e8bcf179c2c0485393ea06344f44821a02a405c1fa8fe50bad0ed6806900f15be208207fcf2d1e5e03fc1da484d96de15a22c5c58b18de1502425c8ab11662fda424c84302f5211e3fb87fb060921162c1851a8d63022c3584843851e0a245fa4841802e004417f483d8136045a41bcbe7074630440a1483591522314289483396062c9457f48319e5a1044797482f97ce163c02b83988f8f0fac3e38af4905b2fac4d88514905718042f4851881cf121c029802f01ce0442311ce91058a3a3a063c623018e208c70440c7818e3882411ce131c2a380461c8dfe9043403425b900e8b27164c5f3469f8c620f3c34f481f8c022dbc201481d81220af4122881b9876090a24ac4950b062b1240bc0b107fd20564a08676902724fc52d8b2b16122bfa408c19b039d0e5e1cb8bea901b1c2438681de817f2f9c02b84870731023e531835916c501a64f18c9513c9018e0f083fb011e0176031806900ba02fa016c02d007e07aa405ce1d09da201a404cf6320323ddc8028f8d0fc61e7a403cded0b6a2f7470e8e1f03fe37fc2d848058aea2f92080c90502021612193c9ad064d200e2618f8890032f743fa87730a811ffe523848f08a91fce2d3802e8fe308cc11c47ef85f6078c48f89ec8f5b39941558e668c07180c72e8e508f0b28bc4ce8a288c8b1c2438682288c4303342be43759e5a3cbc4c68be485bb0b741ba42a985ba188213fc27f055109de13b8e208c47031c71143758c8a188a160c6451fe50ade1ba8f851f3d0ad615b851f0d5a1b6416042ad855a147c15a8f168e930ab4789467d855a3c421bac3750e910b2e7d182ca836b169c0da45939656164c5ef42c5858a2f6219ec33d0f09141e008867c87ab1e2c1ea44d98262141a26ac4d509b21eb22d9c1330b651f165958a6d0df110d609984348c9f2fa42fe864e80132cbc00441cf8186073a35ac93d0d690f0648283c08c97209c365864a8cd3064c33446618cc22f8a120c24117c912d61a484b48eeb01443e2476993661da225bc5390ee905c625b81708aeb15d45f445258a4a2f92139c09304e516d62fa85b48c7f18fc5ec47ed8136044a3f5c949128e077a3f4cb970a211f9e5b9850c80df01bc27b47e597d6105c28446f7882e0bc225ac4b50ded1f8e7d082ca8fc329cc53685088fbf)))) (q (q (ReplayFast.packedGroup 6 0x177c26f41bd837e30240de423b8476237249cc80711b924de79c88e08bc7086428945818e261faa26fc35d0bb20d6c26f82b106da0a622b8c4ff185213e2164c5710bc611c41648580926b12c43e786b30cbd24ce1d784e0926307f407f49299612296c57d4479925212421c1d00d201e0e0c29c853708f110d60c98434925f0b4c086492d8a6e13fa428c84f10a215ca495c2c1200924a641085be896f2b7c25b49279bda2f745ef8e0103fe242a492c15f0ae217e427b491d97c20eac737491b8b26298c27049199d0e219244dc15f11351ebe02387ae922f387446e491595ee328457949118946233a23ec47d1c29243e79b88e0921716c41d64909844e08ac0ee490390b6138a480c67d07a709fc1e948fd808214a2476c54b201d23a61238c270491095e73d8256916b0eb4722485f89c2216e42d8af690430eb42dc43759e5a3cbc1ba898917ed20561f58af690171764401c4df06d91ce639c80fe8f773c3c79047958b72074a3b0c7bd1e1a3e2479087379ee61b1679b88e11ebd1a8638d88e08d3f2dbc41046959ee61efa340ce8304fd19361d68e451cb1179e1fd824e86e729cc53683728bc32d9428842bf857e179a2e9c7cf0d7916761f588ce8a9714dc29c81e08a8b244c5b786b68a0f01bc2c18be680df01bc2c48be685a30b440884435845a22d2212c7bb0a8d0e4636f8324841f1d5c08b410986f61e5c084875680df01bc5ef84250a8a14f45f28813119e083a1c4c68510290a5e30086150a12055417f420f884a083c1118be0841f01bc5f2893f17be2f8c5ee87c5102628bc2c986f90f662f9c2c3853d0a9a15142a4854b0d020a5c2128bd917c224fc5148be7091e2f74588820e86bf089414f42cf8cf20d7c335420f8bba03142f5829d059e142427b8053084e0584283837b068a083c3ab42cf8bd61a8414ec5eb0ec10a5e5f1806f0e22291c5f28287945e24fc514406f884a2f84111806e84f72e045bd8bf684bb0e44178406f97be1a54037825d17ce152c5ec8be5084a1a7c2a2853d0a9a15242c9888f090e073c22882ff03e2233c52d88d902db2c245c1867509921b2c43c816c84bb152c5ec8be5084a151429e854d0a920af4467891317ce1a042c3886b111e121c0e7847308e2114417f884302a60fb412686010e4d01be15385f5018e17ec46f8bdf1bfe382440588dd1c92180c73d886317b2048c21a8d7b03d2391424e8e8710ca0ab4212854b0d2a1a7c7aa8be31ad2151429e854d0a922f746f584ed17ca0b3c10c8e5110aa12f4741827f0e9201bc47b904f0bba0a5c5f3406f97ce3dac26182a70bea031c2fd88df17be37fc704880b11ba3924301886317b2048c6bd81e91c8a12747438865055a394442a8e8304fe1d242768d69075638ec13d8f0f1e4e184442f88db0c2e18642a5869f1eaa3d8c7bb8f8d1f2a1f8c16e85450a7a15342a486810b0e21ac44784870b3a11c4228838900a6210c7818f2d05fe3c6438d825d053a0a1c4708f610ba6200c15b8fef0582401c31d86c5209e23b42de85af109a01bc14242cf97b210d4212869517c6178447b8bdd0a96151429e854d0a92166c1678be68bc3164c5ee8bd9086a10942a586950a8a14f42a6854917ce2f7c340858710d6223c2ce847100b20bcc1f387fd02ee23f214bc4c31ed63e547fc86810b0e21ac447848708e21d5c14b8f0306f616fc78683890922217c7938f2d1e321c6c46d86110b8e238430b8f630b9e3d7c30c8f770ba6174440188e8859f2f7c340858710d6223c243847110861d5c5fa837b059e0ae402c879505cd1676340858710d6223c243847106f6210c075875701ca1784124443597b210942a5869517c62f7c2a2853d0a9a15242c988d117ca2f9c340858710d6223c243847108a210d45ef88d10b2609b439b859d07ce1ff40bb88fc886b2f740e782ff03e2193421a8a6f11fd19365ee82bd1086054c32680ed049923fe40684fa91fb210c14086050eae2fd416782b905cd1cde34387370e76239a45cc1df0c971b94325469597b2031221ac3cf086a0bfa27dc8d10936321c282443597be23f40f886870d1210d40aa86150ac213ec0bb88b910de0bec56e86950ae923f61f3817702aa158221ac8d917060bec2ba86cb10f210d40ef48fb8db61b4409d84e49193232478148f988e2160247bca6d172e1dfa2cdc6050bc2166a476c83b107223b247ac5c70b9d23ce482876c91e31a1c36d437d826e0bec36f837c919b27d42ba442597d623345ee85450a7a057c21248ef85de0dea466cbeb14da164c5f1843d107620e45f28b1110f22bfa1b8cbeb079e0dc2194c7870651145e4698516829f053c466480f97c620a42be43e387c6203c0f146c59ff23fbc36c90010d8923b643c87c491d7123c523845a89cb09b45ef81e30d0e1392474c7bd1f1a17547f787e30db2400416e82c1200a18ec362d01b0d89239e17d832491cb247c1d348e3971a2fda45cc78115be21ba255ca5b095522c6112857c90ff186430f484d932a213238dcf191e1e3c8438d41659496145a0a6c165029920864898404855739941558e668f83054c2b0472983f2078a38bc15f0a3d176e4ca89210d69011630285da806300c4022470f95aa2b6c5fb46c5892617c42f6835b06da1b1236ccff920022082356c5ed06d917765f585dd0c0a166a311c5dd0bc6) (q (ReplayFast.packedGroup 6 0xa9607f82a50f851a7e15e87008bf317e447c42b185620a6233ac93f15ed199e388894c8b33089441485988ccb18045b98596817b2f7405e84a90ac6233a32fcb830c471b3c46646179f120b2a22ec0c508b9183e3a48f248c13016417945fb926220c2283c22f01810aee333866503bd02f628380bc85470a8c15d45ed846216c21b4cf3b07a502f606980bd17ca164c2708a7312360da45f040bd8a9202f22cdce3b1c8616dc48e40bd817a2f8c47b80d3020a2f82273c489126e3c642e34105894617ac3d240bd81a6166c2518bdd0bd615c40af8911017a189c0828bd9057a2f8411183ed09aa210c01c846309cd12e67b584b88b372f942cd80d28b7f07f417745b39c7616a40e988c70e9d166e2c984e114e6246c5f085eb0f4915ce092851c8a8b28bc43984fb98e615da23ec47d1c25039e065834d01cd040649d813502010a86096813305410ab630482ac89b3218c15644978c12183a248c8630c1d0ac61ad82b085470d6c151445791b6185a21ac8db1ec90f4e46d8f6284ef09dc46f40c7818e237a1cace8910c90e3e70f88dc86f30de443a438191fe2f8a1b6c94517d50bc634f8be885a313ec5f142c98a8a2fa2153c59b17d50a5e5f3848f00ae0e72142c12d0b6509fe258843484bb189c16441b582c206d210dc9a10d69045e4a88be080db01b445e410790aa2f82025c039023a07ec025807081a7034c5ee859317ca250c14b815f0bd6217a06fc5bf0921034e5f38be10b262f8c5f280d3052e2f645ee82f10e12041c5f38be10b262f8c5f280d305a2033414b8bd917ba079c38484870702138453980df0afe304c2c8825d06f6189c08f81210eae188c1c6857081bf164c5f28bdd17c62f6414b80d3019a0b445f08be70e1237b47fc8d69054e201c46e83811fca3c0c3aa80c70bf6237c7248603024635ec2638e45093a18243078487021223dc8278f191f2a130c8108bdf1bfe045c2c98be517ba2f8c5ec829701a603341688be117ce079c3848ded1ff235a4153880711ba0e042708a731fca3c0c3aa80c70bf6237c7248603024635ec2638e45093a182430788f7209e3c647ca84c3020a189c62d8e7b1d0e219433e8f250c22037c42a8e5081bf3a0c13f871f11b6185c06f888917ce121c084902108d2118c7aa8f630c36187c10d8f6b1eed086e7c687e30f3e401431d863d06b60a141b685ed0bbe086c80c41178d223d5472888551d12219433e8f250c2239ec1bb8e8304fe1c7c46d8f630c36187c24b84910b7e1b0c1c18f6b022d041e24382bd044613845398a5b14da233c49280bd0bd6226c2d0828f020e097c12a8236871b14c429982ee81bf121c2c9834f071e1acc57b837b02aa0fac08f812101bd086e10d812511d90e062c98a5b09c10c06234867485e30ebc27042e3875e252a168c93f0f661c5438987b112950a5e5f58a6d09c106161e78456815b02b417740d58eae0b445fa40d397ce03542bf8591182625bc5368beb14b629c45398be517b22f742c98be1086a034c4b78a6d14e62f7452d8beb17c62f9406a8bd917ce304c14b859314e20ad41f588ce81a70af449288cf02be17ac11183eb0b42092c12282b50602181412a825f1086024c042846308fe1acc11b865f129a1a0c0f681dd08b20bc418b80d3070206144fb849e852f209c0628296856b21e457b4297825225b206ac0d517ba25bc5398a5b14da2fac2f588cf017a057c4928bd9057a2f7c5f38be50b26240c1a7893f17c2088c44d85a1051e0a240838bf508c6223c5f38c5b111108de3ab873e822f39443a188551d0e3a0c4328900821304743c440d592de29b45f58a5b14e229cc5f28bdd0b26035443c8af707d6233a06acbe312de29b48278beb14b63f945398be717b23fe42618ded0eaa031c46f85fb17ba079c094882709b2192c04f8d7b17c239440628231100e237472487430c0618241c6811717ba2f645f18be517ce25bc5398a5b14da079c413864b0252136404f8be1071a121c3658593145e24fc5148a3f148a2bdc4ee83eb161a2c0c06a88b1053e22a410c8bf70f2e2dec02982e30ae903565f582c9018a177445385730c020a5c15a857101aa042208bcf950d223c0c7aa860f090e03140918d7b20423dac73d829f1d0e07a410c886510aa045c11b867d1d06046c47683d2871b121c0628beb020a189c62d829f04321e5c1c6811700a60e5408f812105e20774116815501be02f43ab86230c0a0cd2342c5ef103919de342867684bb304c49a84350d66197c0f681dd04ba116a38dc0850181125e7ca871b11c23d7c7bc8f8d0fc6125c3de8f891ed63dca4b7c59309c22f924b6c4d90c96027c5f08487125d1a461e784690d21095e3e182568e1f1c3c807496b97d6088c0f6894e92d317ac284431186220bc24b1c2ef0221107e044841e92c306544afc19303b91d3e3a7849092b7316c44749559e4a3cea476c8ed2019254e56a900e850b41e414c41ed87b6254a030c1ed00c20a1228bcb9d0a2d254e17f87cf08692546728885491933dac7b947ad86b221322d6c5ad04fd1ce646485cf0f5a1ce24a7c5eb0f9e14224a6ca47050d1f7e16d87de8d7f17ac35f438d871a0e3c086494b90f223cc0ef49498f9e233a171cbeb0bd2165c17184f6928f0eb42db437d827a0df22dfc4bd075616fa171c15505c525165b5851089bf) (ReplayFast.packedGroup 6 0x7d60ae84f709f214cc37640e7924a1e3a028c3f70646014445680e7095218c4191805109022894389878310da17ac5f085970cca0712073c4a90c6209f42c4855707d62f94517893f02fa121c02b857d0a26289450f82190f2e027c47382670da60c82028c4a90c6209f41fb80c5090e015c2c485eb0ce22f94441805104462f82028cbe105a60dec26e879705fe014407385a701c61a6c122823903ea05843fe823c910718c41fb8589095219c42ab855f0eb2031424380571106088c5f048838d7a2f841bd80450c161d5a338c3f70bd6121c31880570952067c0ce886d08ba178c5f04297852e02a405f45e3818a0b4c1bd82230f2e0394075891b073d0fde480832397b218c448185e3064622b443143238646162425486311206155c5f2855f07d61d6413e85eb07ee233448e83dd07b22f840b8865511fe220c14f849b0cc2080c2de8b9705fe19cc46b85a300aa0124435802f00ba210c2d3802102f619c42a3893b07a9178e129888f018a121c02b84a901862f82074c0570bc60442061c37b0446220c07480c305fd24ee04f848f07c52476318825286470c8c45688628647240c066870d0c6224742f587090b1212a42ab8be507d6250417181f117c20bfc111817100aa012443182c5084a017449d872d0645250631882529277123c498c39d124b02a41cc43238f960c8a28dc3130a3524762f584a90c620f744ca859717c1240e31889029237097c124491584be0cd2488c9230731059e10c8166920721b41298bd88187030c01749019322199c5f248ff8bd612a421285968cc70bfc33143e38da227a419889f313de0f8c16d48f986ee1862141cbe104461814147828291cb0fec1db884291c3065c32881f48eef20440ee42039166080a229c67308a5150645687770a8105f60be8be489df0b4c27748b98c16123414948758dd610c21efc2c507bd1f9e3fc85468fbb182c2d147cb924602fa39bc0450dd919a617d88e503c5196e0b0814a8bc324143b644258b120d2c43685570abe1d641ec85eb04fa1374111833f054e182c17f867300aa00bc43585a710860b3437683e102f6038c21240a38696028a196cbeb10520cb2293c7eb095513ee5f5882916e6219202ec3fb00ba0782185cbe516222fac536830b172e1782135c25b04d6092a274cb970885137610f888287e307742158882825f0fec0978842846b08140f04203947608d2057c711148e02ba051c0a317b102be1e487848147028c5f080af17d626541f88b9709d20b4c02b85890c5218bc0628487074a0dec084887502d20fec0ae84fb0be61374101875689f72fac4ca8171044a10f2274cbeb10521f9a101c20303210fc65f28b1107e111b63de87371f110fc60578beb132a2e5c23680af17d60fc441d883906122d945a4830a88db29b4288430b97ca2fac4ca894b061621e43868aff0cc22c8c594846e87e302bc5f5899508790f7e40d875a87272fac4ca83928147028c5ec430b97ca2fac4ca8b11048210f42ed8358846b2dac29340a381461624057830917ca28bc588823517d624fc1858839107608a43d18923017d0c2e5f589950879028e5f080af17d626542c4846d00ae0b4c1298487074a1e5c05183f1061602741ef423597ca250411a446d97ca2c440578beb09d22e5c1848beb107220ec5f28879132a29b4171851115fe0db4386824116ca2c8c594866108d913a60578beb132a10f21f0cbf510860ae412443df87c20f7a19bc0eb00f10c3e1b09014861b0dfc17d84fa84e30bac45c422b833e13a2057c34b0c6202ba0b3c1770fba08e2076c5510a46058427e40af97ca09c451780ed07e2028c5f280570612162424383a516220c2c0b380af073103b65ec84a917ca09c451785eb01da142432d822b00ae0c242c48487018a0c340508398861b2f940ee83371622067c3e5805084e303b45ec858900ae121c1d28253030a028c185830f061a09c40828be084e309c41cc416789662f645f2886d088e109c49f85290b4e014439282ff05de089c0b3431b844e19a2170c2e10e32245a03fc22b00fd0aee38a87130575094e1a58698815f09c4129831a814f029c057814280bb022c02e48df825e01c246ec92302850f8612983e091b722b443b857c919b088c5f048cb814e02bc20a47ab9c861eac34042e18b6a245c170838e917b0c7c3b648a780ee258a43ac3a512c520f60ae83ed010613f21d2c0a7015e0e923bec11b107905c614581708d4f1df43534837814e02bc41b47f392a64032076c0ed17b1198e24388ca89d306740ee40ed81da2f920b8c15d07d903b65f080ed145e18c41a583090b1212a40b883db07b221b42238557162213a449f86630fe614a20b8c5eb044603b4318834b132a162458887e1127e199c3e28aff04660b4c24380c50e3602fc27787ed02e11fce02a87f282e302840ee819f07a903b62c488750b9218c41a5886d0aae13a42d785cd07b20f3c4ca88f7111e02fc053830b04a60c6c138817105fe014407780ed048921d6318834b08b6121a439c829115a218a432c50d194e142a3f6c11b0fd9218e2be8c790a25217e737839490b7250c499485594e62bca403c06503c11c06440870085672f646b482b28f133cec22b406f80de034a39fc913119d1c062da89168b3b24545798af714e61672361c85b15e51ad607f81f91061))) (q (ReplayFast.packedGroup 6 0x188c5f4465f8cbe2fa228bcb310a2d20464c988f28e17265447b450b97d6146464e850a8db31c2c5f1450796c22faa1ebc3d70a0d13761a786d884072c7410144ad895a1372351c48f12210d361a686a28e37218c5f146d384421c6a1a8c351102104160828bea8c97265c3254101825a0402150c9b305411a5e34b8f7e85c31b4c17047e98fd22faa470c01d0032085246ec3eb0ae9236e32881bc8a8b18045b888c30ecd06fe2a28be8837313f40dc81be906b20d45f148cd86b20712165c2cb1f123e2c2618f570ba1231e37582f2910729743f4487191b62f8a0e3c1c703c521b646d8be290cb2de45be8bf69033164c57d43a390322fa219dcbe70676304c1d1485d90ca2faa40dcb9713d920662f78223102f2fa404883ff080601e4058805c8ffb17f417e85988fbb1e1c2d38a811589157e243855e8f2b0d2c376478f8c621dde254827c8ecb077c43c880d0cd51d7640c84308e9f0c0c2b8474182be17f440d885c8d2f3e043db86968de3065c5ee41b983721bc2398cbe706961d02036c731007601b23a0c589017d1cf6243805700bd01b603682428e6f205c201408797d211a404383fe8e1f2fa42f783cf07fd199e4c886668497088c421824a8e171414643829e8e072f7415e815f06da30cc0db45758aea2bda0b3c1670def30cc0f546ed88d222220acc225105205645f042e185c224e2370c6f703b9141e04385068db3248c1cc46d3922e13b449c46c79bfe2f7c5ee8deb09da242a1c3ca7116560e1a352c9f914022fda34fc9070ed9103e2078bf48bb32cac536875c80eb2f841fd81e107da01d414042f990720be226fc51f0d010c3e40184df0c660c3c2ec469b858a17dc122467185a61df2332c00717cd196e0ee85f985fa13da24ccb4d09310ec61d888428be714043bb45e382d223822f0c563080d177604380f88ad32dc44d385688b672f7c0cb8589064516b646288d305b516a62c985830b122af43c38bde8b4f1e1c352459982be107226fcff91fde400436c901b09bd01460288bea89df2f7c2c4805709dd15d66528af485c317d45ef8e011c120b82228c0cd08a115ae51e8be48abf077427a805300bd147e44085f51c12245c08b45118bbe1c2a274c63108851286234845c831f06340c78574890b39443a744818e1e4032239c09d125d06f60de8bdc88df0214133410f813e043a212c3030ca10fde6bd81230ea50fc6250841b0d7509661fc83f084a32f9c1cd8c53067508d62398bd8842b384c70a821517ba13b45ef86e10469043612c825102190f8e112882911d10eb65f589a70879068e5f58b9703450db634f8bdc867f2f7415e8702864707ec02781ee86170f3c41642e39ad22f646bd81230b65082671d8be11ca20eac3ca419d910217d470489170b620eb42cd8e3b0b5216b446385ba821719ec39e40078696001a028c60d0669001e0038beb00a2265427d405197b20144003848700ae16240628beb132a08245f040a38be60ce2028cbe5000e2fac5cb800717d6028c539844300a216244ca851116d62d944ca883b10722c442ed88790cc22bfc3378b23165201642378bf705b6290c1d3832506462372051cbe5000e2fac5cb82e300a20c2c0038beb107620e44ca85890cc2028c536819d10f22c441b685110cf22bfc0858b650a3e1c5c5918b2900b205842a382db08de2fdc1d38a4311ba0f8c191c9890ad50c2e0038beb132a10f2171c00717d62e5c1718051000e2fac3308995107620e41f582030b1229b40ce88790616144433c8aff021614944df8b6516462ca402c83a717ee262446e42e3800e2fac5368442858705c402e42978abe18a416185f884cf057c3b240ef81de1b1a028cbd90b12001c0288beb019a015c5f08995090e08265f58b9705a610f453682250a2208243008170833b20e43a082e280a32f940038beb00a21c3441c87410e120b8a028c7090e1a001c022cbeb063e13a2003cbd900a208942c4819d008a015c003882917c20b4c2548631018a121c3ac85570bba0dec2af87dd0ead08f631882528413044407382ee8187055c1f64007800e17ac0228057033a014411284a90b1218c406284870eb2155c2af8be5145e24fc5f082d302e21df4084837b1322078408f8121052e28a438a82090b4217743058bf4800f011402b819d0952001c31880c5090e223c0618be0808b2404022819d00a2089425485890c620f6c1ec827d0aae0fac5f2823d115a20944138be10642079433c81dd0cb614aa11ec58909520674318855717ca157c1f58759008a0f641ed83dd00a208942f58be109ba077433981e510d60824212833f0bba305430583e0841320e441d8b5310e221e42f04045920201441338be1095208f44138825115a067411285890c6209f43ac855708b601141f5855f08fe2fd45f2887906421c3433c866b08620164344820903dd0c8617582e284cf2f94003826700a1001e2f5819d00a2089425485890c621d642ab850908b60fac2af8b4d16aa20e441d8b5308fe12145f28be110f2080c022873715fe0f840038b231652024c04882db0ae906760ce8be4847b2f84315860b0b3106764368051033a20a411284a90c6217ac284419d80a208f413384a90bd6121c02b819d033e18c422e85e317c1099e2f58225095218c42848839107602ba11ec63110da094a028c05117b1) (q (ReplayFast.packedGroup 6 0x3d7c2618f770c363dcc7c6861f1f121f8c3de879f1fda401c31d830f0baa174439c8e5081d304ac53680e910761dd45f240e994da17e45cb85cb14da03a41a786b917c903a6594859314da196c09589cd139e015c5cb80cd01d222845f240e9890e1f2c5f280a90b861ae423489b310f206245f4818316c61c2c5b289e313ce0cdc0eb884b01d11dd643c86b88caf12c414e45f989c22f922e5c6011056049c5f441a18d722f92095c9cf00ae29b4060812b026207c441c89330b262cac4e88af507d6068453689d115ea0fac499859303e204d4098812b139e03043d686b30b9623cc5f245cb97ba274c05f41a197d225fc2f485cb0ad206840f886b2834317e40f88775034117e65ee88f317c9172e0f886b314da2bd41f581f1026204ac2e588bf17c9172e5f489d517ba1b8c3ba89d30b96173432b41a183ba1f3c2fc81610aa22f840bb82d3034127564798be493a71dd40ee80a1129127464998593107207c44e689cf00ae29b406080cd069e26cc5f2893f12fe121c5f480a90b861c2c0938601066e0dec5f0433785de039419b4933826204ac4998be4939f29b45ef84e317c927364e68be48b8711642e18454939b1c3438489cd03be0c8443c8be9117a0f3c23483090c9d27363888a6d01822e5c0f88be509c2138c2c98bdf17ce1ccc396897f0d662fa43e58068818300540068909010a2f841ed80c09393015c23949c7802a0034484846e938b0d3c3768be68cb72c1426d4425953a2a4a203cbdd02aa064c2038425037907de5ee85e903ee06543e7865a938720f40f049c181060fb2187cfe51fda1b9c2ef835d061e0ac24dec1f705dd120e241847b202d26ee42781b8881f04d441c840f16c520461a7850117ca07c440881de909f02cc27b46bd84461af23adc1610126213c3ad46af97be0b4c35749b985d60e9a4dbc91317c922f609a8357117926d65ee86eb115a02640f1867b066610c40b083eb09ed26c60ae83fb0f5117765ec86730bb9257e2f58bdd119e057c17e890900ca09140dc808912bd00de01b804306f524de4d88bea8b1b24dc78c85c6852712342c68292936726cc2e285cd069e2f6422d8486936724fc5f24003878a000c37a49a980ae0d923e0c4bf0f812696066829e8e3f0d3c511845885230a445f046f79e321c7a11cc6f70471264e2b1899293431844781867c8e3f1d24792871e933f04740268118933b0ecc1d8499b812203f608e803901f902a605f80a9073920be5f38487105d1cc65f387310696121c02b80a906dd26665ef8dff09da25da4cbc74312311a7e49e869e913b17d46ff8e0905c2227473d8680887f10fc6328334932712a439f498f80320084031498d80b20e724a8cb2b15fd19963fa866505e51e8e49087a283d335ec5ec812303d112ee4a88f7e863712ec18d445388d2114a308c6111e323c924c2c6b30671260e02b858907312606243897907b217ca2d8c8810b61185630a857692ff0f3c4b74615861218524bec6270c5a2fd24bdc057090e1e5a34cc34f127e1a645f3497986a6116a4bbce09122d25d65398b2b15fd25ce1118be092e317f40b8496f8d661bb23f7cba10fde1fd4179440d812610324b6ca6d09c5049e5cb899516c5028e093884301450e865f489910741247e72e8e72918721e445f40f390b203ca0cece0117be2f746f6819c8723180446183fe84c7164c2c48afa83970bec1c881e28393247c0e581c904c5240e4818bea92d31f040a9826a905f2f9c18a882e8a4f2cac293431182c2054c29542f585ea0c4246cc8d917bd258e2c3860b052516462c8829292af2f9c78c80ff0c2525565f38f1901fe25524a9cbeb1072068a46bcbeb10760eb22ddc93f161215d225ec4bd075616ea0b2cb9d11ae2ca40b243e987d22faa3f8c5930fe125463528f80833b07fc0ce433b9656236205ac0b50675253e5958af291432c444504683935e1a0a4a6c31f1205252e17b8310928b26544cc88e88653209453883288b2b2fac53687e886c72f7c46883630b291d1e0ab8746877f01341df839c925b17a42a5892d0686056c0f0492d860624b24a0c9b10c62094c5ec41a183d6068411c493b82ae005c48485eb00c904ee09d813717ba1bac218867b17c924be5ef86870ff20bca0e8c99503a22fa22bcc6cf0af11d8e3b18be6924b29bc40848a1927e15d203ec07d11411ca611183ec81e703cc3948214923b29b45958afa871b0e343ab43e994c60fa2281c50300061a5a48dc31f0345142e20381dc80630d5401843e996e2142a070c3e901c1244603283f0921712fc17f490785fa107228cc6010b561462028cbeb0bd2128c0284903972e1fa46448514920318c447fc34b06711d3e11288290dc503860f0841b0e9d036606c80e107fd23de5d0839717c11cfe184873e91e708a435c4531800e2f7219cc3cf09410a3e147853106711b8e15e86e283ef2f740ad81f70379131e5f583570879122e24584c717b923a64b48bea90eb0eac5f047dd83be1a240e0440f82561f7213bc2771c26031c3aa8ded1bd630dc70a43e593860c241fe83e5081d05b60b68be88e9b255c486895910e9169e09585a6861b0c345f446e984461ba228fc74d0a3d137e3a684de82fb05f45ee48e7929e2faa45ec133117921ce4c8894c86470c8c5ef469f94be1a7a34dc8ad0d35218e4398be28c47) (ReplayFast.packedGroup 6 0x4540518be081072f9c0018f031af608c42fa80c7001602a431884a9069603343488be9037a0304184823d10822f9448985af061e2f744cc8e490c061b1c722849d092e2f7c2768deb1bfe3f9448684c30b9a3d544a08f9502463c647b58b97020202a431884a917ce000c1a580cd0d222fa40de8bdf01820c2411e884117ca244c2d7830f17ba223c238890d120a17342de848712822e5c04f819d016e058427c80e70dd626d45f38487069605840bd84f909ee020c08180d70a7602b402c82f30432168c11b40b7830603040548be7095208f442085af061e2f74318834b019a1a445f481bd17be2f942e68487172e0be40ef81e502920514331807309f213dc1f5853b016e0d1429286eb058a22b41df81f9031e13542a58b4b0f1906760c180c101522f9c2548309000608f44208be50c6203343488be9122616bc1878bdd069606f45ef890d120a17344a08b9716562c440ce80a90c6212a45f38003069603343488be9037a2f7c5f28913047a16bc243894106122e5c0b084f901ce02a45f38003047a16bc1848be50c6203343488be9122612a40b084f709f20d2c0de8bdf1656060c04f80c110820c3c5ee890d120a173424389b502f614f43e28083015a05243a68059112a119a0cec2f9016e077c37581e5031e198c5f08b4b02ae15843a3867e8203279c5f089f713ea26d471d859b02e20eac358839501fe39ec4ab83b50cfa1a041bb89551e1a18641e98f210c3e3ddc4878f8d1ebe1f8c7b9879f1f1218dc3de8fed200e1b9c6b482e30b8e173c2e885d50c664054249835d0546200c31a847b1ca1028e5f386310696223c238886b047a16f425480bb0146040414e8559108504565f48b730c4626d2080cbe7047a16bc05181570e5102ee16b85a281472f9c11e85cd0b5e05c4318834b111e11c443588410b7a121c33180bb00a6161c2bd837b04a20e343ab88bb0145039e0fc818f17c22d2c084854b08361e3205bc2f90dfe151a001c0a9172e03343898715063e2f9400180b701ce248419387690202027c5f485e917ce2f7c02b83090952121c08a87970242047c08e811b05b207d439881e081cf2f9c05480b717be18c4060879d03e2067205bcb97134e000c5f287130e2a0c7c18480a90952076405b87130e2a02a4060863117ce269c073898517d1076640d89210f3a0d642d385cb02c22a4427b85630ebe2f72073c77b137e233205bc7130e2a0c7c0548be70c6207c43ce8921020223fc5f4400397ca1c4c38a831f134e0c2405484a917ce030405b89db00062044280834917d207c42f482bb061e039c3af8bdc81cf02a45f384ef17c1000e05b8a1b141e123c5f287130e2a0c7c18480a909522f9c31880c1019a039c05b89db00062f9c5f287130e2a0c7c4d38309015212a406081d903e21e7415d810117d217a4187875f17b907663898715063e02a45f380c10be61d7c5ee40e797be1e3c02b8589037a0dbc0738bdd17d22c442f4827d000221043ce83590f261a9c0ec427d97be162402b822b114e0b4c5f041d994060f14208867b099906b6111817080071c4c38a831f134e0c2405484a917ce2e5c0008841096a1e741ac878d0b4e07142e58a85035a05844df84f917d21e4c29c800281772f9c1cc805304f902de50d848f17ca1c4c38a831f134e0c2405484a917ce03045cb80cd016e123c5f287130e2a0c7c4d380a901822e5c00089210ed204044f38be7013e02ec5f384a906122fa42f4830f0ebe2f7205dcbdf00ae1e5c1698be0816f1e741ac81f1038a172c2808a8d0176248c2038bdf0b4e1e1c5f08161021213e427b856317ba0cbc39483fb0a6e02dc20a40bb951a2f9c0f885010b96123c4d38309095218c44f385a9013e121404f8a8d17ce07c428085cb091e0c2425486310542210425a80bb17ce16a42e5848f037a2d945b58bdf0b32169c3c3878d17ba058455e81d9108e13e41828539118a182405640bb8f260e1c5ef805706de1f243cb88bb0176047c1a942a184560a845ef44858aae0fac4a88aff17be08cc3e480e70f2e048408f835305dd105624a8414880f260c5f3435385b207d2187c5e10be50a86336875f17b902b608a80ad073109f60ee88410dc1073645988ab05b61a945f48469079e17dc1b34185969a2d2c3008bdd0ac612a4318818517d21dfc426871703aa02cc0e681d7833221a44bc41cd97ba0af40af856309520cfc0dc893b05fe25e20dec27d0a6106761a984a9130a09f42988be883132c245f2412b812217bc07440a981522f9a08bc2d9091a1642074c2270ecd02a60958a6d019a02a407480a916122f92074caf5069e06242c0848717ca170c43c823508d2060417840a994da04ac2fc80e9139e030408b8a6d139a04ac2fc8593139e015c5cb80cd069e26cc2c0848717ca02a42e1887908d220ec5f485cb0e160cdc1bd8be0822f2bd42f581170f3a000449082a100ae2f741f585eb06120d3449a850a822f27347818be5139e015c0748bdd018224d47ca83eb165640847b580cd033a2fa43858d69022d067602b8bdd126a25fc348819302aa101c2e288d5037a073439e41179af608c42fa80c7127239244938e45093a002c3018497024638045ee81ff1bda045c1ca89a1069a0fac7f28f191c76067415e86c9119e3c3437b8e7b0166121422b895f09ce171c5f48f55086a))))) (q (q (q (ReplayFast.packedGroup 6 0xd6433c8be1044a2f9c5ef800717d21a6c03a81610b66013c2a3820d03dd01d65f08829044a0b142fb889700f219bc03a8062814f2f8c2cf83110f3a0b943ca8bd880eb0164053406d80862f8c5f3803117be001c5f48b9714da18c441681a317b21e52018cb9700862f8c29f854f0aaa1524536863116561f1449e894306b2131c274882d0a3207c419782f90f0e01d40768be902c213dc17e806d17ce08644688be1090e033c0ee855f082200c42a5850f10dd01b64d2834117b20b142fb846900d90f7e5f38bdf0e7a1d8a188c31102950c2e234864e83af245c38c823080872f9c0218486839b19440f082050201010e0e68b9700862fa45368b1115ea250c1a783c303ae2f64234845906160d645f141cd97b20312087cbe90c9e17f417e83df02ae19ca021cb1114da2bd44a183c317c60d6457d84db123a2f7c5cb84430a3217145f08a6d12862f8c1ac8b29172e110c05d857d17b20734162829f04321c2c4ca834f17ce2c4421a823300862f9c498848680870b0c243839d09ba010c1d3810f13cd10fe5f48bd90bee11a439b44358b26162457d442d8bfa207220fcb1b0d510eee2a08bdc87630ec41dd83fa883b24644d043b18762239220ac3530e8510465f38501085a0772148c2910ab5103e7278820846308c448b838f104617b2203c19d1c120e3c4cc8ded0bd910166f58ded03fe26621f0cbdd1bd613b438041d98bfe07620f4c34906a6180c3a181e887a73cf41e943c59e7a10d21dfcf3d08ad0ece3a48610872b1d2479343918cfa18421c3ce710d0109de13b8e46870b09dc724400b84ee002a063c0c71c8d0d4e0638e488693031c0054345891616da19ec48b0b710c9e2458e44862b22042da430f910217d2118c2310b6905b6234816c838b04f40e242f78a3e12f2178c0150bb90bb64a68bea85c7246c5f542e1901a1f7209ac1350b4d02de59580b685b324fc4e242bb8ac61f1a150c9a917bd0a760cc87c08537220c5f5428f803e263a13ecb6f072108de10f874683a3269c0e8411589461ba2083c11517c5033e0678106825b04b445e40d1887e2faa018c0d10061084e49e8924830b39ec44085f5018e060c17081848413209c412887883eb2c442ba41f385da0dfa0e2c6eb0ee21f320c2c1850389076630181d8838b13640e2891883d3246426c41d9932e13620ebcb11127e2bd20e2ce490e8506be5f08e510756181a0cec2310be906365f08e510756247a0c4c315028506160058e490c05060e6bd81230535060613b8e3b0016391c30141678c0217ac28341498c16210a0a3c0070de100de01b81e0828b064c0b781f2822b22b4407410787a2107a080c58b17b9030624389c88177000c5ec40b78466164c5ef81eb18661fc2056cbdf043205dc0b340a984fe1aca001cbe7015218c406080cd0952000c386871118f21a441a58be910d606f45ef80ad10520d645f08001052e02dc2f584a902be020c15e85870af6092a05bcbdd125e02ea056c0a90c6212a45f380030e220d2c066869117d206f45ef81d10e121c3418f8c79172e02b42c98583016e176c5f240b7835e2034195872f11e102b600180a90c6212a45f38711069603343488be9037a2f7c5f081d10e121c340608b97015a02a431884a917ce000c388834b019a1a445f481bd17be0744384870d063e31e45cb892f0176203435386db0e5e084a056cbdd0ac62cac05680830aae075c05b848f0da102ee63c8b9707520bec332872b0e5e0c9a041c5630cda155a001c0a90c622f9c1a584a900062f7c0de833917d101d63c3838480072e5c054863117ce000c060834b00ea03345f08083134e287c50b833917d227d4051c8530aed020e0fc8137027a2f9c3188691047a2504447886b090e2fa42de85af0b9a2f9411a8471021227d405d82c9061a15dc0b88093031a07844f38923014620dc058857b051e0f8203acbe1010601d45f38f031af608c42fa80c7001602a431884a9019a1a445f481bd1bfe38241708e490c061d0c24b84c3111e08d45f2823d0b9a16bc7aa848712823e54728800302463c640608f6b172e06046b481e905e210144308461020e3f940c28e3b02e213c44fb839507561ac44d0867d113a39ec1da85fb12aa0ddc10483d30c321a842e38f770c3e3d7c2e78f8d1ee617443f18f890baa1e7c15b8fef0c6618dc80386e7202a124c1ae82a3100618d42eb847b1ff202b46f5407594da03345cb80c101522f84041810117ce18c43488be917ca000c2ed8631095203343488be9037a121c084888f046a08f42e688410b5e16f44a081df03ca05240a2814703ba14a42b283eb03122b940c182190fda1dfc08a807483070f9c2328177000a0fec140411582ae0a7405984fc82032f9c11e85bd017618c444784710b9a21042d7848710d604c409a81f11072169c3c389810cc62f74029832f06f60cf442483b3066d039e19c8f548107020c5ee87150e260c7c3af8be481071c54389831f134e2f8400180a917ce03045cb8b2b015a02dc2f981f1010502de2b1831f095200040ef83590b4e1e1c20781c50b9605845628907083a13f45f482f7096e2dcc00c83fb0e5102b62b184a90c621c1c33688410dd1020e3ce87eb0ed9000e05484a917ce18c406080cd0612000c348823d12820d2c5f485af10822f94489890d037a0c3c5ef80831246) (q (ReplayFast.packedGroup 6 0x864030414b829618c40b1414b829612a40b1414b829611cc5f3414b97ba052c0038be68297058c5f48be1038602442038469079e17a41ff82fd09e6052c1b38be688f3011c35744738802058a08bc62d0c16045a0e1cbeb079e070a233cfe5092e0e4443e837710fe3f9407f88ed06ad119626f8f0c835f002c0d7446183460e0a06ec0dd03a5082638d82090ae9116626784c511b5115e2d8834087d3008c01080fe834704dc09c81a2827f04fc0a081a28377006400d80fe81b7036c0dd416397d620a41f4415182c605442974443910a15e21d0ca2f074110fe17f8114806f2f9c24382d3015200da21cc58d1ebd10d61eb896e886720a45f543419ca20d045f04421869a07b2209c27f08e60772203c8290ad110162f181e088030d2c318877683b7076c47143fd89ea03040ee43f7817215c21f2cf5706d10f8e48783c486cf19cc34840a9818202a205acbe7069602d201bc593016e24c41ce8169006d01ae035836687bf183c1cd40ab9e1a02aa1a0c8b506810f5645a894687a7104c10a43cb82ea163c0314395869601da055c39501550d5e312836906ad0dc653087d686bf2f740ee866d067d017e4ca8b62804f009c5f2403780be00da0cfcbe11ca20eac23c40298c620dc2013c555062a009c0148bd906722f9a013cbe1033e2f7c5f1835f11a22fa40cd8bdd03ca0c545f38027004a00a45ec854d0ebe084c3d9886d090e0dec49885eb044605c4177435f97c62fa43338be303362f745ec8be9033e2f7c0f2831517ce009c01280290a9a1d7c10987b310da121c1af8505007a24c416283c18bd60b0a1cdc71d07a50d961d587aa86af3ddc3d085108683396419ec3ab10110cbe4c8837e850b0a145f0410b97ba2c6c40086eb0216078a18acbe503362f740cf8bdf0bb22faa188c92f0cd10c2e5f1871105a1025e048809685f3008400f8019058a22b402e8bd8854307ec0278070838717a42cb4197857a057c2b1819703850a165ec81231ad235ec73d8bdd09da37ac06f8e5084b32f7437581e30cf6151a123c30b17d108e65ee88ad0131086e11a84548297003c32e814a841b3c3c24441b18ac6233a0d1c83117c903fe07f8be68343032432441438b5616bc22d40a780ea26646f6403589da17b441040039cf620a45f083ab1c76394441d883917b235a45f28879006a390c72c88090006074c05388210286230470040f382ce11ba053ce7b10522f841d58e511c762f646b48be5107620e443c80351c863964404800303a603cc41d883910f220a471d8e510d7213b43228bdf1af607fc09180a681e72f740ff88c117bd029e6f5833c806b0c3c03a8405061e01d448b8ded0306191435c4003907620e45f28879117e00d407980230d2e20a471d830f018e06342ff81af1cf624641568f0307223f945ec80a71f2a08948108f0d072a122427383bf078a186c30f8a6d00061ae48268bdd0dc63d5425c40f390522f6401a8be1044a03cc0f0897102e22fa430085eb132a16520a1c3f70b62191435c8dec81e700d45f08829107620e45f2887917b2089404588a314da0252076cdff080d0376079882081570f4c78c8f20806b2f945ec8be7107620e443c8897113203344148be1044a00f439086450786025435c84e107d62f742c9803902be1b8c0db803517d2011c10d8923028631441cd403d890e0422015c03d005607aa053cbd910721e744148225014e20e441d87eb0e2a08a435c8be4814f2f743718be50bb62fa204ac2bd0d722f72044cbdf11a2139200bcbe7002e0054359882e80ef0d3c0d04075862a245c1c788230b6101b632888df03c1018e11c8bde807f19ec3ae403180862f8c5f3803117be001c5f4806d043203b42fe8043006201b410c803f0a7e153c2aa854918aa18a43178075014e018c0218631006201b45f1807517ce2f7c0038be9172e29b462a85f711262f6441681a308d211640878be080c706c410c8be317ce2f7c0038be918f21c6c1e58be1107621e40318be717be001c5f4809117b1018e0448c57079a0f4412c822517be2f9c0f2805506b224c403b839d025a0ea403180dd012a0f92044cbe30e3620ec1e58879044a2f9c5ef800717d202ac044824700aa24c41fd408997c61c6c41d83cb10f208945f38bdf000e2fa40558653048e0a341ea828b00b202220d8c3df018a2f62076cbe717c6155462a882910c622b431080b5890e0f7a055cb1102c206c42958bd90cf211a41ac83c10259029e10c8be7054102265f48be30e360f2c41d88790eca000409689ad12420a141d481dd0612229404486f5080101d65f38486807f2f7c5f3855518aa013c3c583650872108401f803d0e4901b60218be317ce00c45ef80070a9e15542a48b1118aa01b441c883b10f22f8403a80a701da02ac02781ef008e0e74219842107fd02ae0218c550aaa2f8c018806d10522f8407680a7162215242a7853f107620e443c8075044a2f7c1068be317ce001c5f48c55058a17dc03c8bd900c611a421f83fd086602ac05a420d97c6167c0668be1105220e41128be7000e2fa4588873107f60f8c12381610a562f6433c804108d20d641ab872507fa1a7c03589c281db2f8c5f38bdf000e2fa40488bd8814f010c5f1803117ce2f7c00385fd17d101d65f18be1107208945f38bdf000e2fa4184812d06b2079433c80a70bfa) (ReplayFast.packedGroup 6 0x14b44be8508811b2fa4181814a80d72fa4046806b01f1041e19a801510521e0c08389a70e2602ec1764357833a10521a4c71912ed0d1e0ef82b0868b3dcc0d186c4866b2fa419a802917c10cd600a88a117c90c9e10290190546177c0ef43018c720b7c17ac3611ff10b367f682cc856f3e2415b42f19c120e3a175c5d7202d0b06160863685cf0b0480342df8f3e18da166c79f200d0a767bc8f8e85333ddc30e428b9eee3e3a12bc5ff0c0d08de1a486028017002c301422fa09a18f2104d04d0d590816827863c83eb413c2f841dfa09e1ab20ebc2df04ee1d5470485b1071e390c24e891910fa0da47bb8f8d0fc61e7c8028e5910123c34790890f1ebe3dcc7c487bd1fda400480d84931006002c301849707220ddc30c861f0c720d7414c835b20f107163f78bde821f307c08741a18f46077a0c8c01b1361060e10f8968807f088401f4013802606820a0c141038905160a28bde82df0e845f44097812e2fa20b1c3cb17bd04d64ce83b0826304c409a402980522faa064c06906890216113829c80ef129c11b406980ea0c9a00ac01517d620a45cb88b700d2215c38d406997c200545f58829018a0b4c3858b9714da10f45f4882d08d22f9c06084870f2a22244b7871f00ee05bc57980b717b9005600a8be4807f056c2f582bd010a0a2c12740159ed6081473d8163007e2f843188be72042316c0eb8ff90e16413c2618f9501b63f940fa8ded03061d5420a891903d23c644d08191007e081431881f51bda1d540c18e7b02c607a420a891917c22f744d08f191ed6408462d81d71ff21c2c2618f9501b63f940fc806901923c0c43e820900d2005401f8163040a18c45f08be703ea2f74234825684133d541bb86190c3e08241f481bb01fe056c15e8085039908261178bdd209e0da47bb8f8d0fc61e7c802863b0a22406480688ed007217ac15e815f010a01fc381824f098224520c8c1911eaa0ddc30c861f059a03241178081041221f478142cd81b63f947ca8163098600fc102863103ea37b43aa81831cf607a420a891917c22f9c5ee834d134206447aa83770c32187c78c82eb04fe408462d81d71ff21c2c82787cf03ba252c781887d0412006415e815f01160732104cfe5076a17ec1ab4191807e081431881f517c22f9c5ee827f18b610d2034c1f9007e081431881f51bda1d540c18e7b02c607a420a891917c22f9c5ee834d13423c647b582eb01b609fc3168c5b0c4e075c7fc870b09863e547f287cf03ba252c3288069007e2f84102863117ce07d45ee827f18b610d2034cf5506ee186430f8f0310fa01a41dc83bd037603fc0b4815b12e617ac15e83fb066a064430287c3059a0b9c1c640698dbe07e40fa8bdd1ed64084385904f02ca130c06d8fe506d23ddc7c687e30f3e401431d85112032403480787f311da2b6c01c89730bd61c0c19a83eb09ae2e84104831700d222a445786c085d7081473d803f0c6207d46f687550306058c20a891906920d4c3018be117ce2f741a680db04fe408462d81d71ff21c2c827816509863e547f2834f068e10a422486b30aea3c0c32e8081161a2c0c2488f1905ea39ec3aa834906a6180c248834d0cba02042618f9501b63f944fa86cf0dbe105448c839110fa095c7aa83770c32187c1758f2d1e5e26244b3896508be2dec17842f5876a17ec309887d0f12186430f86250a224064802879f0fc63e347bb83691eaa10d2178c27b0de6110a175c3691eee3e343f1879f200a18ec288901911da00e432c42578dbe27d41a6827f05e21d442bc888d07ed08165f0820517ba2f9c210825717c208145ee8be7084209fc35986d284af116c243420597ca058c5f38007007e07d658882f483af058c385810517c1060e6f6807481ab22bc58687d0807f2f945f082d3018a2f9c01e8057090e0444060803f015210841a689351112104c07280eb12960bbc0ad81cc807f35ec0ce83491ad2060c0eb83530c062f9c02b80c517c20b4c243811112f63dac781877d007a058c385904f0246130c7ca80db17ba37ac4568b11000e0c9c810849d06e20d3c78c803f09c20c047aa81f518b6222473d80e501d6246411185eb020a0dcc7fc825f01aa119a0fac16317c22f9c062803d05a61df402b848702222f744568371007e001c58883011eaa13845398f19069e40846bd819d0306075c0918deb064e0d4c08f80db11da3dac78181170e16413c1a484c31f2a3f9444784710756088c08282a71ff2095a0e6c2230bd6179a0dbc1f5102a06da01fc943069e2f745888057090e0b4c2c98b2b12620c0417781fd02d207ac01f81cd040a1dac21882eb12ba2564186437197ce058c5ee800703e903560ae824e8097015c806900f08d623b429a80d5076e012a0b1cbe517c22f9c5f483cf02c60dc45ee827f08690ffe181845887ef0af40af89090f510dc64568b1117c2218c014820886030f3c16c823d0ae9058e5f38be9079e031416c86ed047a2f8405481f517b9052e1fb879a81b7052c06d8be707fe2f945c18a5b1612084c489893f128621dc0b181310ede0dc4212885a82c7058c18043ff97ca058c06d8be9079e0b6217ac8ad0411036e0a58be514b62c2457a40d981920d345f483cf08d209fc2f487cf0ce61acc17a82fd01b2019c1ff865101b50c061a78be5128621e417586cb06020d9e4ad888880c3))) (q (ReplayFast.packedGroup 6 0x3d4458436d97c600545ef8be500de25b20e1c1c317d10b1e15e815f012219040e641c397c600545ef8be500de0aac0e18be3002a2f7c037896d17c90aae53984e282632f8c46882c680df0aac5f4899117ca28bc0378be3002a2f7c1a3893f01aa084c36c879d0f66209441981310a2620d416d885085db0b5c4b142ab80de2f8c36c80bb005107ce5ee863103e62c441b941418f760bb2037cbe317ce0e84318834b071e2fa438584a9020a01bc43485eb0b2d01be5f1801517be2f940a08be9145e035449f85631322155c0378309037e16b458188fd06d905065f4821317c624fc456832916221e742be88710cee19ac33c87d302821f3441f82aa87432f945f18015059e2f7a1cdcf1907bd0e3e4808be6870b3c0c47a42ed9e060bb2167cbe317ba22b449f8b110ebe1ecc53782cf10e10cb638e832c86e318ac2c388b8806b37fc01a8bde83eb07d4366837085270b5c149437186e20e121c6c6171ed63dca040c8f901010e1e312889f040a0dac1c2c1df05610e0e1068f0285173f941d988f905150df61728be886232f7c468831085cb0b94250403597ba37ac01a436188ae1b721a2c99106f90d0e49f869285570aac5f4428b8c3e3f941ef836080273d54055828b0686004a145cf5501561b747aa8be90aa60a2c1a283f286e72f7433d87f90d3a0cba1adc56302be26ec35d4357823a046c070432f865e2f7217bcdff05ee085418188ce84c3029c6ff8bdf0ea60984382864c865f19ec3f342ab945e0cba09fcbdf165609b206ec3e9027e0aac06e42eba02a0bac1fa8fe4801709dc005433d870a002a0f5c81903d50b2e1ea833d081e0e1a155c3e903760aaa035c7e3125601aa0ebc55303ae130c1ab42b7856e075c7b982ca864f1f8c19342cd9f2a21f41b485530fc60b743b082cd020a3fe21a3ca450a2d0a8e16082050546077c1b5892b020a3fe2040c5530101071e35581c6864f0b7416640818c3e1f8c0404301878e2f7a17ac34311f202ac7bf8f810f6e0f4c1a042cd868e0b32106c20d08710b367f282cc8183130c193403d81820c041ad803d06e6405417a82ea8103227c16f808086ef2fa417482fb0c290d8636e85530fc608bc44f87bf06023dcc10286c5054606ec0ef838306d50b361668301040a0d84158422f9fca0dda040c22f06d602021bbc2cd06020814151836183be0dac01e83611ff21b32136c47518e209b21a4c639007a0d22035c2dd00d50d5e7ab86c486930d5c1a482b086e70d241ab82a286e340541b8406b8c7201aa009c61f0fc6004a1a3c92b0c72081415881df07ea0daa009c89f05be07d41b58346801b0034009403f861e00fc053403da03600f21b8d01b092507d680c81f486d7406401e435d9fde40021adcfed0c650d5e810880a840b4084102422fa04208ba1a4d0210bc90a663c4829886870ddc14c43358f121862196c3bf0c310c9e1df861a80d301a424e430d916a1272176c58d07890b9e2c68f60856f243c7b042b5858a15f2022c04517d50646011819082b7056c5f541958b0606520b4c16917d5047e08f8bea85672e5c47b429d907a2f62004ca4b00110a565f58b9714ba2dbc4ca850684c301a472c41ff935a1a7a0f9cbe90946183414a81f283ef250c57a41d791920a720d1c8690e0d06562c9858911b1064e12d8560830b26fc2c24169907626bc28a415b8c6212a42cb414b8ada13dc27e80b30a5a0782022c3590089048620d851b03c1032671d8deb0192202443a411f932a1fa208bc15f122104561d784e2820f0dac5f540f986d20e6c1f481bb0556202206dcb03164a19d206cc869037103067f782e6816f0f3c08a40a7861e029a054c3850e8500265ca8008811b2fac4d38a6d1205021e37e887281030824158406ba0420c9a02dcd6908ca3c82025cfed0906075a01fc34900e900f681085de806f174415b4015802a00fc01e8037007e2f9c003840117b900f65f58a6d065900de01f8015006e199c5f2403797ce00dc062867117c100de00a803f132213ec5f080db002a00fc0358be71ed6015c13f82d30e1607fc6bd9021098626447f2825d084203140548117007a03041a6848712f600dc025893517ca39ec1fe809f145e228449f894b04c237b43d882b503c2016c1188f0303fa3d5478c80171ad20acc7fc818506ae24644d083770c320d0478683df1e42154c1548625040a0ac40ef85df2032227c30b8f731ebe243c79781a312ca0c32035cbdd002a22845f24067818a00f201fc067007e005405b84b1095e041c5ee8be908d20f3c339806a80cf00545f480b7007e041c5ee8be7079e019c00a810717ba00fc5f480b7095e25845f083d680cf019c5f485e9069a021c3e7406787fe2f7201fc10717ba00545f3803f080202da01fc067007e2fa400a810717ba2f9c05b83cf17c211a406c806a80cf041c5f08015016e2f7401f8be9079e065413f8be90bd211a403382fd0cba19cc0408960807f036c00a80b7020e2f745f08be90bd22f9449f83cf011a15d41f5803f03c200540838bdd17ca24fc2ba83eb00721c0a01fcbdd04fe2fa40ad803f03ed02de5f588290759016e169805717ba121c062803d06f607840b480b701f22f740c9857515e60fac536805a81f323744de405b97d60f3c06284870bd2015c5ee897b0222047c09082ef02b607dc1a1805b0a66) (q (ReplayFast.packedGroup 6 0x4b4490830901c61cd410889ec82b302c45f18715030e28945f5831f0fd105361ac8bea823b014421940b1823a2f8c38a82e3016218c4159411d8e262f8a061c21f0185044e18489cb0c9d03de08e8778806f2fa47aa84c3006d03d6318890103862fa2058cbe30f6601045ee8be717c628943898715016224045f4800717be1d7c5f240e3830a27b2058c7db17d501065f18040813f20e424d404197b202245f580e3011202c43008041013e2f645f58051057a2f8411180f517b20d445f340f585fe242c0c185a081c72fa44808be6813f02245f584a901122fac05886010c62165c5f0404181622f64300808917d618c40628041013e066c434807f082e165c5f040b197b202245f58051057a18c405880e3095206c418480f507b203dc35f879917c903de02880df044e17cc5f340f597d617ac2cb8be081c72f945ec89b701122fac02880b100822f9c480818f0c86199c0bf82730daa0c7413a40bd851a022c121408997c22f9c5cb808901c60a5405880bc81e715cc20d40bd875a0a6c05e40e397c2038c0448be50b9216bc2e683db07b221a45ec8051057a18c405882bf145e03cc2d785cd17b2014415e840d02be0912079c0db0ac6057c4c980830d7e22440dc893f0b261c9c5888b4b15fd038e5ec86310112031415f8be1022611745f3408997b22fa4044890117cd02265ec80c5057a2fa4234809101fa2f8405880f301ee038c04440f397d22f6415e80910e822f82044cbd9057a03cc3fe808903c1038e4148b7110b902c65ec89a717d601444d5899105522f82044c2d508560642020cbe1008202241d6404181ea1114217808917d62f6406282bd029a02c404480f5085e10ec5f2804117b22fac20680e30c0202f45f340e397d62f640488be9145e10340798093107620e44d380c503ea2f7c3a287150712038c17440b181fa05640f080f30162073a071c5bf0e4901065ec8beb10520af441d8839044a269c0628041007205e40498091081a038c5f480f3015e28bc161837b0c0201643cc87450e2a2fac41c883b0792269c0e081b30fd105e65ec8beb10520314112814d02be00e415e8159048a078430081cf01e5053615e80f681eb2f840448beb134e0afc5ec8b9717ce0d441d6822501ea0a6c05e40f5872605041be40bd97b220a415e883b10720894079874f05862fa403380af17c902260448631056502265f3826703ea2f640288be101120f6c1ec886904460af45ef80670be6054c25f814d0e4607845f2881301b5022613383cf17d22f640288631084e0adc1ed83d9086e26ac5f08223057a0afc0fa8bdf0e22234452386d113c60cc4491808904ce26ac1e781f507b60f6421b842717b218c415f8be717be234405e868702f217cc04281771656134205ecbe9148e27a44f1892317be234402882b7057a0bec0d28be10446016412883990b0e04d444d40898e962f9c2f982ed00b2054c1288399026a164c0448be50e52093405e860101e9099e5ec805117c218c415f80c505520b3c089845d17cd044e4c88bd900a2088c15e863103ea2f7c323842317ca12a435e85eb1136099c4c9825504be0394393849902250b3e5ec86d3044618c45f3835111cd0aa606282bd17d20aa4234899a857f0d2c5f342b78ace0afa154cbe908d20e8a0facbe117b207d45f3858900ce0314398805705a619c420241f597b20054388815f085a2f944398be8839f07d45f5401f8032007c010805c81e70aa40798bd9039e2f9a154c0db044218042fe8be91322165214dca6d02cd08862b1815f109e1aea079cbd914e612a41fc8beb04422e5c4d3890301e5073e1a58027039d028e17d80a303c50a460ee86b31295090e26582430c020894286427d8aea215436440b1903e02c413e40978162025a105c9a717d507d64d3829a83d324c417740dd9c7603720edcab90a45075e43c868d05c107564f78a430649069e5ef87730fea107c0d3830081bb1b1406e8382838712a41a581bd17c5069659581a4837f23445f1419d89d61bac0f187810521056e5ef87f902a20bca0a0cbeb0a8a0a6a00ac01517b1046e5f482fd048d03de045811b01ed03d6184879881c317f41f840df8bd6271a03dc07b1381036e0ea80b30361005600a8be281ab12a447440ab8bd6056a037c89f03e901465f080ab17c600545ef8be500de0aac0288991145e035449f80db09c60d0c2ba87b317ba0fac36c85ad0e7e06fa055cbe3002a2f7c5f2806f01560aac7f280511322130c51780d5061635ec076819d024624fc06d8dff1cf617a45f38f1912da138c1a183470aea1ecc5ee8ded07d60a1c36c80c500ce28fc72880a903d2086446285ad03b6120448c877d04f60c147b589a101c224b46b48ff904160bdc445860f065a11f42fd80df0f7605040eb82a90c4a081415881df06d6227c1c282b681572f9403785ba80a30db40e18f5717d22f8c00a8bdf00de0c2c6bd80ed033a048c5f2893f01b637fc73d8445089e11a41558be700ce03d436c8e51015207a410c88c511a624643be88ed059e0d0c40985751bda0fac58685ed1e06014425d83911ff23dac17a8d691fca3d5c5f48be3002a0bdc0558be908d22f8c00a8dff1cf6037c10a809106061c3a055c0ab041a154c7b982a90c2e0e1a07acbe3002a2f7c0378be50e261c5408a40518bd22f8c028835701c2) (ReplayFast.packedGroup 6 0xac04c8bd900062fa40488223057a1afa015cbdd005a0b1440b810f0075000e5f380af17be00ac01e804f005a2f740b18219000500f601580af17be05d45f3858f0c1a02641118bd9094617ac0b8812100c2000a016cbe500122f8c58883c30e362d4c0fb835880572f9c0578bdf0c1a02641118bd9058a00ac2d585c1005a00ac3168627058a02640578bdf17ce2f940048bd9009e00f45f3858f04460d3418d80df113602243598135031100f60218bdc805b05d42c782c302e20084090402b858a3c0c73d80991c7602bc700800b092209dc5ef817517ce163c4ca8f1917ca00245f18bd901622f746f58b11078600fc2d8874312320e4443e80c911c206ec16586dd07c6030401e8a6316de07dc1ac808f03b6203446186550d0600b40158093016900f604c8e3b1e323c0c004805f1cf63e547f280b70c3e3d547b586c50986154c1c68f730f7e00f42ea85d111ea067a064c0af01622f745ef817517ce163c306809904462f8c5ec84a30bd605c417c8120816b03ec60f80f081632f9c5ef8bd9069a0c6c21f40af97ca00244b6400380122f8c28980030b3d027e1ae82eb069102660048be5002a25b45ef40979ed6130c34a409597ba00e4381408981be0c6c0ee405f97ca00245368bd91142138c5ee8bdf00be00e415d870280bf00244508a6d09c6017c1118be080bf00bc5ee815f00122f645ef8a6d127e02542f586bf00ca10342ba8bdd01be17ac1f5870300661f3c4a486c9053a1e4202ecb6f14c6017a01ac097080500260048be080232f740cc8050801302645ee808917c600240038be6801302645ee803500122c6c5f2400980120d2c5f3400997be2f9c0048b9701322f745f18011006a02245b7899500ba2f6452e8631090e223c11e814317ca08d426985cd03920b2404986eb02160eec162875b09960cbc0ce409997ce00d40448bd900222dbc4ca805d17c618c41a58487111e08f41a8814317ca134c2e682ff01261c2c3b3401197ce0042044cbe917ce00465ec8900801f003c008835508a5017601a808900822f8c5ee8be7000e2f7c02e884d1072149a044cbe717b22fa4480405d97ce2f8c5ec8035025204cc3d68be9120101465ec8bdd057a0d6a01acbe5006a01045ee80510bb22f7a028cbd901ea2f9a025c3db0da500d65ec803501ea2f9a01acbd9018a18c4025803517cd012e5f4869117cd00d626180511c7637fc5ef8f950bd62f640d68f6b0756088c09184a91fca00245f180bb1cf63fe4318823d06960ce47818f5501122d345b28b6b056a126c14f8e511af6019c46988c501da01741ba868f01b620245ee8deb006a13b40e98d69041a3dcc3df8f19009502265ef80510bd6088c2548bd917c601dc5a9883b10722cac43c86f912a22f741f582bd01b6057c44880d880ef29b4093405197b22f8c3188be706960ce43858be8805f01445ec400997c62f645f3834b0b0618342598631067203142438be9037a2f7c0048051044617ac35e8171013e019c05782ff00a600da004cbe70c622f64129884100121734044855917b20d2c4478471046a2f94062886b17c612cc19c8be9037a2f7c30682930132150c03b88430cc6014c077802e815f05cc061828d024100de0f4837a80132f645f3834b0c620ce45f48be301122f745f2820309662c444478471046a094c2e684870286031443581bd17be07443068293013202bc16288ab016200245ee88ab17d2080c11a8bdf16de298c26985a5006e0b243ad87a7034e0962004c0c917be00245f189f313de1e9c16d8363040e05dc05a40c981922d345a3849b0e661cb44f440c986f22014184809309fe0924144851c81632f9c3188bd906960ce45f184b317d206f45ef808904a617345f2888f046a02642c18bdd162221042438143018a07440588b6f12262e5c0ff8241011d02d64218280815f2f9c3188bd906960ce45f184b317d206f45ef808904a617345f2888f046a02642c18bdd162221042438143018a074409d80b517c62f9c1a584b30c622f6419c8be9037a2f7c0df80af0a0902d605888010dad02c64478471018a21ac243860d0526019c07984fd09fe055c331805306f60e9419b409997ba2f8c456809903e502265f18bd9069612cc31880890ac6068c12940af81762f8a04fcbe317b20004098809f107602bc5f240a38506083a034c2a710f500065f080010e222f8a01bcbe913e211da000c0cd143e2894058822517c604740008be50bd606b47b584a90c6239ec0208deb0eaa35ec1188353024635a40348919046e0ab406483b3112e22645138a1717ba2f9c78c890101ea019c2438be91eaa2f7c6ff8697073623e4142855307063dcc30b82dd016a3c0c5f48f6b0c622f74010800507d223b447a80bb056600dc08282c11ff201bc7f28b1b122605f440080a2816b0fec17781e1018605ec1bd81f90666016402981c5073d00060588be30e2a03340208bdd17d60d640718bdf0002001c5f3400197be0b4c0008be9019e08ac05a40e381c6019c5f340e380822f8c0588beb0e2a061c51380e308d22fa41148be717ca2f74588800712a22f7a071cbe30e2a02c45f58359023a225c0c38225144a289c50f80cd00822f7407183fb172e04b418f892102ce05c41f682ef0e4a06d43fc87f5038d038e5f1871501622fac1ac8a25144e287c0ac8b49168a)))) (q (q (ReplayFast.packedGroup 6 0x89401e80b7022e1f643008594807b03045ec801517ba034c11287d90b2a00f4300846e807b03045ec801517ca2f8c5ee80d300ba089401e887917c222443ec85950aea0c8430080b903ca1292069c0c10fb210f2060cbdd002a2f6415e815f17d201842fe8469016e038437780e30c7d02e65ec83eb0d92025420d40b7832e2f62051c09701a9027619a829909860f9204ccbe11ca20d92030c06117ba2fa404c8be5162215d45ec82d881332f8c5f2806117ba2fa41e7809903e2027204ccbe9079e01845ee8b1101b60f44078809903ba07940a6843c813b1f5418c81690ee902665ec8be9079a046a046c6b50a0611b203fcbd907d61c0a030cbe100c22fa41e78be500fe00545ef8be7005e17a45ec82d9018a0f5c4bf815516561b0c18182c680ff01845f483cf17b204ac06f811b05aa0772030c06117b22fa404882bd00fe057c234811b048e0c0c5f0842b0f520fec07e80c480ff0b545f4406197c624dc5f48bd9018210f201acbe9012217bc1e784690069001e003893f17c900ee73d8808800f2f94046807f00c22fa44c88be7001e00bc1438041091e2f74588800717be25d44398099024e03140258631044615342bd85eb0076027c14b83d900d2014c04781dc8133232c49880531656049c0628631044612ac2f5803b013e0a5c17f81570186195c27c825504be035c051408f82ae064c061408d80c22fa40078991011a164c0568be51142034c2f580b304f902360308be900fe26440468be5001e232c2ce868b17b90236046848f050e2f92046c931046501fe0078be717ca0234220844d0d66027403f408d86960d3c007822311422f742f5827f17be253c220844b0fc1018600785ef012211a403080b901660f3c204406197ca2f9c0078121127e003c01785ef0446018453986c90ae9018635c86e317b9010e5f3800f005e088c2f5803702e20b140f08505043203143be403784460f02007c7d511ae010c3f5800f0082253c5ef808d17b20eb4112820b17c2165430080c102be2f945f483ed013221cc579848f0b26031411982d3021a018a007cbdd011a2f640048be90faa235c02187eb17ce0e541058be10b2a18041d6822502e22f9458888a1016e00c457f8bdf0b2612b41728bdf17d211a40218be703ca032c18a8055034205340f7830902261cd421b836f006e1ebc20c8060801b18c45ec800d0c622f641e785ef001e023a015cbd9002a00aa0a1c631038504ee5f2816d17b104ce517821a81130054044413186fe2f92096c4a9055504a61368bde8097012c5ec412785ae0dc2090c90117b104761b98be48087010c4a9410f8c462f92083c65f17c904161118003054d0236017808c81f708e45f240f584ba2f62079c74303b21072071cbd90189034631280d106d6038c15840f187ba24da077ce0117be00540c040e79c022f7c00a8e3b04ed038e104800303bd00ee001803a801300245f540db87862faa034c00300d101be001806e8157000c05540d980060a2a009c003002501ae001806a81ab000c19340d180060812067c003045d033600182cc819325b45f540c78006041a014c003005100c60188bea81831d3c5f540bb8006034205bc5d917d502d600188e681631c5c5f540af800625aa056c0030209029e0018866813f000c1cb40998f0a2faa047c0030fc901e600187a480ef000c2d0406187522faa02fc9a317d5017641d8bea808729dc5f5403d90722faa01dc0d517d500b61878415031a029c06380151c75002e36f81d480132654004800317ca2f9c0038bdf0f8a24f44a18359087900260018a6d172e26540b4851510721dd45f2400397c202645f38be500122f640018067001600ac4b68bde801700245f28bdd001625b45ef400b97ca002458880990bd62f641118171000603145f3848700ae002c01b834f0ae9002e5f28b1114da098a001c09917ce2f940048bd912da2f7c0018bdd001600ae1a682bd044617ac16180df04fe07b43e78290801700245ec800317ba00e400e8099057a2f944b68bdf04462f9c00586270c5a025444d856d026a04bc150400b800600245f2896d14da02645f38bdd17be07ec0278bd9069a0af4111809501be226c0f689350d7a0fac12a825b03d5000e0048be517c625b45ef80bb14da02645f38bd9162200b4021865b072a1ae41578661078607dc40c88b316520d6414f8655000637ac3dc834d0016013c0fd8323015a05140d4855105fe1a1443c88eb0fbe2fa2005c00917ca2f8c4b68bdf17ce2f640018deb069a00b45368043172e2c441e181f706b20abc59482c50cb60264111802b17d2017403b860116ca037c0af889b112209740f6884b0ba61f3c0a582010291000e5f38009000629b45f2805f17c6010c7b58f03013238ec4b68e0101763c6401688b30cb60abc594866109760eac5cb8b1110320e545ef8ff91f2a00ec2d88e7b0016124413b818d12320e4443e8e51007e1a3c404832d0dba2f6447081bb033e0f8c47a855305ce1f8c7b982dd0f7e24ac04f85d50ba2039a01dc02b17d2265416d83a70f9500ae5f3800917b229b45f2805f17c6010c5cb82af165200b445982c5017619841ca865b0132088c23483cf0bde024434d8691001a0a3c1d188eb00f2032c0f0899505b627b418181570f9e0c5c33940038132088c5ec800317d211a41e785ef0122) (q (ReplayFast.packedGroup 6 0x234c4c3823f131621944f984c88067006c5f3834b090e00ac1ec83db17ce2f7c52d8b2b067606541898931082201641838475010a2f72015cbd917ce001c11e401f925e072a00dcbd9006a050c5f3401997be23441a288c6800f2f640008be3000e2f8200bc0530f2d0056219889117c1004e5f2800380c2084c5f080150006005c00c80ad1ff2004c7008bdd003e3c645888be71142006a00ac01317be005400b85eb04462f640d6800300322f74588857517ce00ac78c8e7b17be005471d80e70e862464079803310fa3c0a019cf6b013900ae5ee87b501fe1ad417c81aa803f37ac2d8401b9cf6004c0738bdf002a38ec6f587551c020bc43a189190132183c728868f17ba15d41a78f9517b2012c1b3401997b2004c5ef80150bd606b411181e7057a057c07a889111362f9c015834d003e007402780390f9e18b403b813504d6095403680630afe092a00bc00300c2017c02e843c8007004c5ef80151c7603bc0738bd9000615d45848b111fca005c5ee823b00323fe415e815f0e863c0c24b801b17c239441d5842d0d1e3d5442f89a100663e5401d839b00262f7c00a806117b23dac26187d90632020405e88ec807f2f9c0ee86b30732028405280b1023d00ce030800f0e2a011200dc013000615d45888bdf002a2f6458480190bd62f740af807f00660fac06f89490f9e1b2405982bd00f625ca001cbe717b2004c5ef8047069a0154065803f0006316c42d8593002a17ac5f080ad035a3fe449f8e7b01ce2f7c00a818d123203bc15689a1044601842618f6b1bd61d5478c8be71f2a0d3c71d8e0117b2121c16c836705a63c0c4988f5510fa0cdc47c81190136085407f897706d216c404c8553033e006c06a404b80c2130c7b58e7b17b211a47818f550dba03e406e8088808f00fc001885b10f22f8449f834f0c5a189c0098bdf002a088c2c981f117ce2f6402b80c5090e02fc02582d312620e740ee8135014a019408c809b0bd606b403b81e104f211e201fc943008a0182001c94300c201145f38bd900262f7c0018bdd069a21e40f882ff00d5000e030800900063fe40638be0800724fc5f38bd900262f7c43c81f100c2002403582ff069a37ac1e78f5509863dac73d8f191f2a03bc0738e0117c206340018919055a268447c803f0b62011c781406b97b21a6200ccbd907d62c4404a400380c2130c7b5801317be005471d8e7b01ce38045ec8be7003e37ac3aa885912ee03cc47c87431232076409c8f19018e3fe42f581ad1f2a02641ef85530fc60b74781806109863c641ef85530fc62f9c36e8019011a0fd400182a2808f004c0738bdf002a38ec3a1891901de124403084c31ed6394404c83df0dba03642a980dd07ea025c035402d85fe02d200fc01501be0d34057401b8706025a009cbe500262cac49440199fca018426189a111f2187c78c8be70dba0e6c06c855302721f8c04680ce80272f8c5f380a317b201e45f284e314de29c473d80711bfe06bc78184911f2a3f9478c8be100c202b47fc8f6b0986004c00c801b0376019c4ab88d10702203424d85051c7600b413b8ded016e063403a88f91232021a009c0a317c201e42f58be717b22f940968f6b015a3fe473d80711bfe06bc78184911f2a3f9478c8b2b002601840518be100f22f9c5ec84c31ed602b47fc83ab1cf601c46ff81af1e0612447ca8fe51e32048c728834f06ce11a47aa804700f22f642348f5508e201840518be10bd62f8c5f38be5025a088c03b84c31ed6181430580ad1ff2138c5378a711cf601c46ff81af1e0612447ca8fe51e3223441c0880d0936141471d81ad058a09dc00f82a5031a255c48c88f9005a03346f680750131011e6bd80ed015224644d0887d11f2187c6b48261101203e436e85530fc6035444f809701a2118436240138aea1a4c13e83eb17ba37b402388cf057a057c6bd80b3039a03b42f68091011602a40f0821511da24640fe83411342004a043c099019901e65f38bd9018a121c5f28be317ce2f845ec84e301720424060407197ce2f8c03880c909c62f92038c0d311a2035c78c80151c7639445f083ab04ae028c111806117b229cc52d8a7114de3f9440685eb035a01dc03c8e7b0a0a182c7fc82c5003e2f940438f951e0612444ab802d17ba03d403840d781ae29bc538838b0191035e2718be481a7138c5f24071913600ac09a8bdd003a013c04a81fb007215b40978070805b2f845ec80a30bd606b411182c5003e03fc0b2806109863dac71d88b31156075c0c586e5005a075448c848110fa027430f80d1113e1f8c2a9836907c63d5436e86e307c20262064cbe117b2032402b8be105a6028c00a85eb14e6088c5ec834f01a62f840338bd881a70304062848712f601dc088825f00c9032603380a317c200ac5f2869317b903065ec87b30079028e0648be480f701ec403407d857a057c127406597b20d9c07580e50995011e5f180a317ba03d409685eb02be23445ec82bd00c22cac4a78a6f04fa1b0c3d880b30716089444d806500ee01ec08181e1174200e45f081b70c16085c10e807d008e118c23f82f30602127c3448aab13ee26e205ccbe30cce018205bcbdd1eaa2f640af842d17c1028e5f282d117c61c2438681148113154c051403d800e010a00bcbdd17b200f45f3834d0112005a01ec0c117ba00545ec82bd01a6) (ReplayFast.packedGroup 5 0x2aa00bc017003a2f8c1a5801b17d218c40de8bdf11a22cac5f08bd9044617ac04f80ab128a0f6c1ec808f056619cc1af87ff025223ea00bc63106961d645f0800517b2307c2318471002e006c5f48be506962f8c31881bd003a2f8400380aa802f088c08285eb013e02ac305814907b62fd4061802d0572012401b400797be2f8c00381f10652005c5ee400797c6192c1098bdf11a22f8413881d70d122f745ef84a9165621a41ec83db17b20f9c0bb80070be500761a58be1000a18c45f18bd900ce031400f804310d608f41b384710eb2007200fc48717b203141a5863100021144435836708e21d6400ec63117c20414093848717b2031400f8067000a007200fc22317c100765fa8069024a014c0f0814f05fd006e0148be0800b2f9c2f5802b09520884002401797be2f8c46884a90c620d2c5ec83cf07b60f6443482ff17d2020c33981e50df6192c2c9805906560c82003c22d11a900165f0801b17ba007c0028bdf000e2cac23a400780563f940038f951ed60074011869702423d5473d801b1bfe2f746f5875513320cf47818491015224641c888f90c3e0fa400b81211eaa001c7818bdd17ca006c6f58f6b1f2a008c046875513322f7c2768dff1cf63c641b04017802e1f8c2a983691e3221f200bc02b1fca007401088ed05be2f64003823d07b2121c00f80050952006c5ef8be300de2cac7fc83130c1a1484422807702ee0994134865d07ce234400b401f806a2f62002cbdd00b200cc00d8bdf17c6234402c8631000e2f641a58005018a121c39d88871262164c094801e80673c6400d8dff17ba37ac3aa8999067a0d4c5ef84ed000e2f647b5834b003a008401588ed1fca3e54011869707d239ec6bd8123090e04842f68f0312623d5418684910b0624644ab8ff910fa23e41b4861f0aa618943f1806f012e016c362402b8c622f645f3834b17ca00ac07883cf07b60f645f48913018a121c099803313ea041c35b840b0c02024c01c801b17be2f9c1a5802b0c622f641e780f1006600145f28be9090e031409989130d6e180409e813707de2c245ee8a5b165609045f08321014e1e1c541886e807303a42f9403397b218c45f3834b00560f6c1ec801b079e2fa4062800710d60d9c0788005006601142bd858703c62f64238863117ca121c1a580c50266244c5f18b0902a200e45f085f303e204ec01d4045800a006c0158be5079e2fa43188be7090e0d2c5ec80c5026600cc0f1800706ce11c443580f117c624c402c805305fe242c0f88b09007221a42ab813b0aba2f84093803b857a054c2f5824a80732f94489816b17be2f7408586eb0cf6056c45988ab0ade))) (q (ReplayFast.packedGroup 4 0x645ef8b11023900160058be1000a18c45ec8729013e0fec12a825f018a121c4cf401b81562f82006c00717c221a4055400b80362f9400b834b17c2088c0068be9000e01cc0b0801917be00143188be317b212a415980ab128a05740af83d905fe2f7407d8673004a22b408083330ff61fdc00e86690db6043c0058a4b04f5007624388ee8037005c1a58be1044600345f4800700e600143188bd909520acc2f580ab128a057c1ec82ff17ba19cc012848708aa007400b801917be2f8c468892f027e006a00ec33706f5006e5f4834b000e0bec36d83a70a9a1a8a00cc34b000e2f845f1814717d2088c006401797c200a45f4800717c6051c00b86010032009c5f08223003601dc48580ba803701045ee8bdf17c623444978a4713222e8409f86da80332f845f18bd90002019c01e401797ca001c5f18be9028e2f84017822300822f741a580050c622f642f5809f052e02ac30583db088e10dc00b8309121a244c013802d0186195c09a825f07f614ec07b898d0031005e0178be117c6001c0208be9028e2f7c0558437088e0f6c318809f0c162f6414b85eb056628bc4c8822317ba0d2c002816f0d6e27c43758027005a030c09a825f07f603dc4688019062209bc4c6400789522f9c00e834b00362fa45f0863117c606f400b8be5000e) (q (ReplayFast.packedGroup 3 0x2f6400284870032002400d800d003e002c5ee82250c020d442b1815f057a000c23783f90d76088400881b900f615340268020802b00745ec400f97c22f645ee8091067e0144215828d00f900065f18bd9001e0004009400380060052010c003007d003e001800e8013000c004401f80061f5200ec0030281006e001843c8033000c14a4017800600c2006c0030b29002e001870b17d5001e0018936800b1f64001c00517c6000c5f2400597ce17ac002801b079e2fa400b834b17b215ac1b34005803a003400b801917be2f8c00280fb0952006c1e78be901e2002c003813118e6150c1bb401d801a2f740028be5002e) (ReplayFast.packedGroup 2 0x17ce2f8c0008003002500065f48061000a2f64000834b08d2223c2aa854f0f2a0f342fe800f002e2f92002c00117b20d2c234888f0f2a001c1e683d1001208940028bdd002e2f92004c00117b21e54003801a800b2f6400a85f28007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400088000804000004004001000000000000020084010000420000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400088000804000004004001000000000000020084010000420000080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400088000804000004004001000000000000020084010000420000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 58, 76, 86, 91, 101, 156, 170, 182, 206, 215, 231, 235, 250] 0x400088000804000004004001000000000000020084010000420000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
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
    exact (j11.mp hpred)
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
    exact (j6.mp hpred)
