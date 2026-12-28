import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2b9)) (leaf 0x16e2d459893)) (.fork (leaf 0x1aa1642a845) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfe1ec3985b) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d21e434867) (leaf 0x12781e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ea3545a875)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1722d44c839)) (.fork (leaf 0xc21742a84d) (leaf 0x11f80e))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1de3b4758cb)) (.fork (leaf 0x14224446889) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ba35462895)) (.fork (leaf 0xea1cc31833) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1322240c809)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x18628c41803) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ba3346284d)) (.fork (leaf 0xfa1b42682d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1822fc5b89f)) (.fork (leaf 0xe61ac31843) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1de3ac7386f)) (.fork (leaf 0x114197) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x108175) (leaf 0x10760740c))) (.fork (.fork (leaf 0xc214426811) (leaf 0xf61cc1d833)) (.fork (leaf 0x1de2bc5582f) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(start h 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e62ec59893)) (.fork (leaf 0xbe1642b853) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x2023846f8a1)) (.fork (leaf 0x1021fc3d86f) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1a232462889)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1be17c2b84f) (leaf 0x121892))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee3646b897)) (.fork (leaf 0xe618c29833) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1622bc558a7) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ee2dc53837)) (.fork (leaf 0xc21642a849) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x15a2444688b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1b635469853)) (.fork (leaf 0xfe1bc2782f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x5d03a)) (.fork (leaf 0x15e2b4558a3) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x2023045e8a1)) (.fork (leaf 0x1ce19c31827) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ba36c6585b)) (.fork (leaf 0x106a0b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xee1cc33863)) (.fork (leaf 0x1822c4578ad) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x16a2cc51833)) (.fork (leaf 0x1aa15422815) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xf61ac2d83b) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1ae31c61847)) (.fork (leaf 0x1d61ec3686b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1822844f891) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xc217c2b84f) (leaf 0x120810))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16625c49883) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xee1cc29833) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xde13c1780f)) (.fork (leaf 0x17a2b44682d) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1722dc53897)) (.fork (leaf 0xc21642b849) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1d239c53867)) (.fork (leaf 0x13623445883) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x10e1d1)) (.fork (leaf 0xde1ac3382f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x85)) (.fork (leaf 0x1622a453889) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x17e2dc5789f)) (.fork (leaf 0xde1a433827) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ee3d479873)) (.fork (leaf 0x1722844c889) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1c23646a899)) (.fork (leaf 0xee1cc33837) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xa213c2684b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 89 [90, 81, 25] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17a2e45a895)) (.fork (leaf 0x1ae15c29847) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x104131) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x2022043c861) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1d636c668cb)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1021842e851) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1da394668ad)) (.fork (leaf 0x16e27c4b893) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x131832))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x620bc1682b)) (.fork (leaf 0x17e2c45782f) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x11e80c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1d239c54869)) (.fork (leaf 0x15e27c4788b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1e636c698c3)) (.fork (leaf 0x1021c434831) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x640a813024043084)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1aa324628c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12689c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1be27c4b88f) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1b632c4d85b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1348b8))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1ea3545a895)) (.fork (leaf 0x1822c457831) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x63e)) (leaf 0x1762d459893)) (.fork (leaf 0x1aa1742a845) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ae324638c3)) (.fork (leaf 0xf61bc3686b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x17a2ec5589b)) (.fork (leaf 0xba1542681d) (leaf 0xc758723e))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1a22c448889) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf61dc39863) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xba1340e80d)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xb215c2a849) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x108133) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x15226444809) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1da3344684d)) (.fork (leaf 0xe21bc3384f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023fc60881)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x17e2ec5789f)) (.fork (leaf 0x101163) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1de39c5786f)) (.fork (leaf 0x1b22644b889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1c23646b859)) (.fork (leaf 0xf21dc2b837) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xba15426845)) (.fork (leaf 0x15e29c4782f) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(finish h)⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(bitC h 24 0 3 (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1722d4598a5)) (.fork (leaf 0x1ae1642b817) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x2022043f879) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1d236464889)) (.fork (leaf 0x1d61ac3182b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x10d1f7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1be17c2781f) (leaf 0xced96242))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ae2644b893) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x15a29416825)) (.fork (leaf 0x1622bc5388f) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xf21642a819) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1d239c728c9)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1021c437869) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x79072)) (.fork (leaf 0x15e2b45582b) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x19631c61883)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1be36c6585b)) (.fork (leaf 0x1021e43a839) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023f44087d)) (.fork (leaf 0x1822c4578a9) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 90 [89, 92, 82] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x10617b) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x19231c62889)) (.fork (leaf 0x1d61bc35863) (leaf 0x1288a0))) (.fork (.fork (leaf 0x102145) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1c22844f821) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xbe16c2b81f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x16a2644a893) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1be3646b897)) (.fork (leaf 0x1e61ec39863) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ee2dc59897)) (.fork (leaf 0x1b21642b849) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x19623c45883) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12c828))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x4f01e)) (.fork (leaf 0x1722c454889) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xde19c31847) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ee3cc59873)) (.fork (leaf 0x17627c4d893) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1f23646a859)) (.fork (leaf 0xee19c2b837) (leaf 0x133836))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xea1cc2a853)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 91 [89, 75, 123] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x14622c41803) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d636c6588b)) (.fork (leaf 0xfa1b43582d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xb212423809) (leaf 0x10ea1b)) (.fork (leaf 0x1131a5) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xd619c31843) (leaf 0xd259d338))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1e23bc758af)) (.fork (leaf 0x16e27c4b817) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ee35c4b857)) (.fork (leaf 0xfa1d439855) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1622b41882d)) (.fork (leaf 0x17e2bc558a7) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1722dc5a839)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1d239454869)) (.fork (leaf 0x11318f) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1aa34c4a855)) (.fork (leaf 0xee1d439853) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x12620c09803)) (.fork (leaf 0x1d62bc558a3) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ca354628c3)) (.fork (leaf 0xe21a433829) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1be27c4781f) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfa1ec3585b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1622b454831) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 90 [94, 82, 122] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(conC h 6 (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2bd)) (leaf 0x16e2d459833)) (.fork (leaf 0x1aa1d42c855) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x1d21a433829) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x17e2f45d83b)) (.fork (leaf 0xc21742681d) (leaf 0xc658523e))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1a224446889) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1aa3144a855)) (.fork (leaf 0x1e61d439853) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x19222424809)) (.fork (leaf 0x1d62ec558a3) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1de3a473867)) (.fork (leaf 0x15224444809) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1da3746684d)) (.fork (leaf 0xe21bc35867) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x16e2bc538a3) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1de3ac5786f)) (.fork (leaf 0x1422644b889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b235c6a859)) (.fork (leaf 0xf21dc39857) (leaf 0x1328b4))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(start h 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3643c85b0b416628849032)) (.fork (leaf 0x1ae1642b853) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x820c416811) (leaf 0x2023846e8a1)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1d232462889)) (.fork (leaf 0x1d61ec35863) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1be17c2b81f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1da3ac728ad)) (.fork (leaf 0x13e2644b893) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b235c4b857)) (.fork (leaf 0x1e61cc31833) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xf616c1d81b)) (.fork (leaf 0x1de2c4578ab) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xf21642a849) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19a2b44688b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e635469893)) (.fork (leaf 0x108a0f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x6a054)) (.fork (leaf 0x15e2b45588b) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x18e31461883)) (.fork (leaf 0x1ce1bc33847) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x10813f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1be36c698cb)) (.fork (leaf 0x1021e43a869) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x2023c440871)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩,⟨(up h 43 [44, 41, 107] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1762dc598a3)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x102a03) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1101c7)) (.fork (leaf 0x1d61b43582b) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x14227c48821) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1762cc4d83b)) (.fork (leaf 0xc217c2781f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1a62cc49883) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1be3646b8c7)) (.fork (leaf 0xf61cc31853) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ee2e45b897)) (.fork (leaf 0x1b21842c857) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1de39c53867)) (.fork (leaf 0x13623c45883) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ae354698c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xd613425843) (leaf 0x87)) (.fork (leaf 0x1d22a453889) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xd219c23827) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1b22e44c889) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1b235464859)) (.fork (leaf 0xee1cc2b837) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xe615429843) (leaf 0xde1ac2784b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0x1ae15c29817) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x20220430841) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1d63346588b)) (.fork (leaf 0xe21b43582d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023e4748d9)) (.fork (leaf 0x1ca2d452825) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1da3945686d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ee35c63857)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x105603262))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1622bc4782f) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1722dc5a899)) (.fork (leaf 0x1b616c2981b) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f23a472869)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1aa34c62895)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12e82c))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1d62b45588b) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1aa334628c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1be27c4b81f) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfa1ec3985b) (leaf 0x110619268))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1be35c4f897)) (.fork (leaf 0x1622bc48831) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1762d459833)) (.fork (leaf 0xea15422815) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf61cc3583b) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1d61b435863) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1c22844f899) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xfa1742a81d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1d632c5586b)) (.fork (leaf 0x13625449883) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xee1cc31833) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xde14427847) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1da2c45682d) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xb215c2a819) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1d239c638a7)) (.fork (leaf 0x1922a444809) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c234448851)) (.fork (leaf 0xfe1bc35867) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x20238460881)) (.fork (leaf 0x16e2bc53827) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x17e2ec5783f)) (.fork (leaf 0xd219c31827) (leaf 0x124818))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023c4778e9)) (.fork (leaf 0x1722644a889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f23646b859)) (.fork (leaf 0xfe1dc39857) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xde19c27847)) (.fork (leaf 0x17e2bc4782f) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 104 [112, 72, 40] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x16a2cc52895)) (.fork (leaf 0x1ae17c2b853) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1da3a4728a5)) (.fork (leaf 0x2022043f841) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b6334658c3)) (.fork (leaf 0x1d61ec3584b) (leaf 0x129822))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x112a23)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1021842f821) (leaf 0x122814))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ae27c4c897) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1be35c63857)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x103e00260))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xde19c17827)) (.fork (leaf 0x1622bc5382f) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1b61742d84b) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1d239c72869)) (.fork (leaf 0x13e2444788b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021c436851) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xda14426845) (leaf 0x610a212422843084)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1b634c6585b)) (.fork (leaf 0x1021e434839) (leaf 0x10e615428))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1da3345688d)) (.fork (leaf 0x1622bc54831) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e62dc59893)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x2023846f8dd)) (.fork (leaf 0x1021f43a86d) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b232463889)) (.fork (leaf 0xf61bc3582b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x10c145) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xfe17c2b84f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1e61ec39853) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x4207c0e81b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ee2dc53897)) (.fork (leaf 0x1b21e42c857) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1962ac45883) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1de1bc3384f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x5a034)) (.fork (leaf 0x1d22e454889) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x2023045e8b9)) (.fork (leaf 0x1ce1bc33863) (leaf 0x12589a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17627c4d88b) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1ee1dc33837) (leaf 0x10c611266))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1b235c2c857)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x11a804))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x14624c41803) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1a2334658c5)) (.fork (leaf 0x1da1b43584d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe619c31843) (leaf 0x123816))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c23646b8d5)) (.fork (leaf 0x2e83d03e0780ea1c832034) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1822e45a839)) (.fork (leaf 0xba16c2a81d) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x10e1e9)) (.fork (leaf 0x14224447889) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b235462895)) (.fork (leaf 0xf61d439863) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x18620c21803)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ca334648c5)) (.fork (leaf 0xf21a433849) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 26, 122] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2bb)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xea1642a815) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfe1ec3983b) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ca35462845)) (.fork (leaf 0x1d21a433849) (leaf 0x12789e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17e2f45d89b)) (.fork (leaf 0xc21742a81d) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1de3b47586b)) (.fork (leaf 0x16224446889) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba35462855)) (.fork (leaf 0x1e61d439863) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x15222414809)) (.fork (leaf 0x1d62bc5582b) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xb5563234))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1de3a4738a7)) (.fork (leaf 0x13224444809) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x19a3144684d)) (.fork (leaf 0x1da1b42682d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1822fc5789f)) (.fork (leaf 0xe61ac31823) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fe3bc758af)) (.fork (leaf 0x13225c4a889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21dc39867) (leaf 0x132834))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1722dc1c837)) (.fork (leaf 0x1de2fc578a7) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(start h 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1762cc49833)) (.fork (leaf 0xb215c29817) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023846e8d9)) (.fork (leaf 0x1021fc3783f) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1b232462889)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xfe17c2b81f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1aa2d44a815) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee3646b857)) (.fork (leaf 0x1e61cc31853) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1622bc5588f) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xc21642a819) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x19a2444688b) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e6354698c3)) (.fork (leaf 0x1de1bc2782f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x6704e)) (.fork (leaf 0x1762bc568ab) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ce1dc37867) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x10613f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b627c4d81b) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1021e43b875) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xf61cc35863)) (.fork (leaf 0x1622bc56891) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 89 [93, 73, 25] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e62d459893)) (.fork (leaf 0x1aa1d42a815) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1be36c6b89f)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1d61b43584b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1c22844f891) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1762cc5583b)) (.fork (leaf 0xc217c2b81f) (leaf 0x120890))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1a625c49883) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61dc39833) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xba1540e815)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0xc21642b819) (leaf 0xb956b236))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ee3bc73867)) (.fork (leaf 0x19623445883) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfe1bc3584f) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb613425843) (leaf 0x7)) (.fork (leaf 0x1722a453889) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1ce1bc34867) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1b22844c889) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1c23646a859)) (.fork (leaf 0x1ee1dc39867) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb615429813) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0x1ae1dc2b853) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x107131) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x2022043c841) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b63346588b)) (.fork (leaf 0xe21b43584d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ca2b452825) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1021842c821) (leaf 0xd159b244))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1da3946686d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1be35c4b857)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1de2c45788f) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1b61ec2d853) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e23a472869)) (.fork (leaf 0x15e27c4780f) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1e636c69893)) (.fork (leaf 0x1021c428831) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762b45582b) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ca324628c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13e25c4781f) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xfa1ec3986b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1e22c457891) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1aa1d42e855) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xf61cc3585b) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1822844f899) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1ba1742a84d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x12e25449883) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e61ec3b873) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xda1341680d)) (.fork (leaf 0x1da2c4568a5) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee2e45b8b3)) (.fork (leaf 0xf21642b855) (leaf 0x11b806))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1ee3a473867)) (.fork (leaf 0x19226444809) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e234466891)) (.fork (leaf 0xe21bc2782f) (leaf 0x12b826))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023f460881)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xde1a433863) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x114a27)) (.fork (leaf 0x1422644a889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1dc39867) (leaf 0x10960b414))) (.fork (.fork (leaf 0xae15429813) (leaf 0xbe15c27847)) (.fork (leaf 0x1de2bc5382f) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 91 [92, 89, 123] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17a2d4598a5)) (.fork (leaf 0xbe15c29817) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1da3a4728c5)) (.fork (leaf 0x2022043f861) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xf61ac2582b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1101f7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x10aa13) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16e27c4c897) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1be35c63897)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x7e0dc17827)) (.fork (leaf 0x1de2c4578a7) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1b617c2e85b) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1d239c728a9)) (.fork (leaf 0x10e18d) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b635c69893)) (.fork (leaf 0x1021c437851) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2102202402803004)) (.fork (leaf 0x1762b4558a3) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1a632c61883)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x14227c4d897) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1b634c6589b)) (.fork (leaf 0x1021e434859) (leaf 0x10e615266))) (.fork (.fork (leaf 0xb215429845) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 90 [89, 94, 82] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e62dc598a3)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1141df)) (.fork (leaf 0x1021f43d875) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1a232463889)) (.fork (leaf 0xf61bc3584b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x103145) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16629c51883) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xbe16c2781f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1aa2644a893) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1be3646b857)) (.fork (leaf 0xf61cc29833) (leaf 0x130830))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xee15c1b817)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xf21642b819) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19626c45883) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b6354698c3)) (.fork (leaf 0xde19c2782f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x5602c)) (.fork (leaf 0x1d22c454889) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x2023045f8bd)) (.fork (leaf 0xde19c31827) (leaf 0x12581a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e634c59873)) (.fork (leaf 0x1b627c4d893) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1b23544c859)) (.fork (leaf 0x1ee1dc33857) (leaf 0x1338b6))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xee1cc2b853)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ea2f45a895)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x18622c41803) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d636c6584b)) (.fork (leaf 0xda1ac2682d) (leaf 0x12a824))) (.fork (.fork (leaf 0xd212423809) (leaf 0x110a1f)) (.fork (leaf 0x15e2a4538a3) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1822fc5d8af)) (.fork (leaf 0xd619c31823) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e23bc738af)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x106605262))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1622bc1882f)) (.fork (leaf 0x15e2ac5388f) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1722dc4c839)) (.fork (leaf 0xba16c2a84d) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x12223c46889) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1e61dc3a873) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x14620c11803)) (.fork (leaf 0x1762bc5588b) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d21c434867) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfa1ec3583b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1622b448831) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 90 [94, 74, 122] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2bf)) (leaf 0x1762d4598a3)) (.fork (leaf 0x1aa1642a815) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x10f1c5)) (.fork (leaf 0xde1b435863) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f23dc798b7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x17a2ec5983b)) (.fork (leaf 0xfa1742a84d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1da3ac6586b)) (.fork (leaf 0x16228448889) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e61d439833) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1d62ec5588b) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xc21642b855) (leaf 0xb6565234))) (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x19224444809) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ba3344684d)) (.fork (leaf 0xe21bc3584f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1722644b889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1c23646b8c9)) (.fork (leaf 0xf21dc39837) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xae15429843) (leaf 0x20230440841)) (.fork (leaf 0x1de2bc5388f) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(start h 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1141b3)) (.fork (leaf 0xee1642b817) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x2022043f87d) (leaf 0x117e2844e)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1d234464889)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1822f45d8b5)) (.fork (leaf 0xfe17c2781f) (leaf 0xce595242))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16e2644b893) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee35c69857)) (.fork (leaf 0x1e61cc29833) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x14227c1081f)) (.fork (leaf 0x17e2c4578a7) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1b21642a849) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1f23a4738e5)) (.fork (leaf 0x19a2b44888d) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021c43786d) (leaf 0x12d82a))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x73066)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1a631461883)) (.fork (leaf 0x1ce1bc33827) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x10a13f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1be36c6985b)) (.fork (leaf 0x1021e43a859) (leaf 0x10de14266))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023e440879)) (.fork (leaf 0x1622bc56831) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(bitC h 24 1 3 (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(prev h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1762dc59893)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x104a07) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1131c7)) (.fork (leaf 0xde1ac3184b) (leaf 0x128820))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1822844f821) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1762ac4d83b)) (.fork (leaf 0xbe16c2b84f) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xf61cc31833) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xbe15c0f817)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ee2e45b837)) (.fork (leaf 0xf21642b849) (leaf 0xba56d236))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ee39c53867)) (.fork (leaf 0x15623c45883) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1de1bc3584f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x4e01c)) (.fork (leaf 0x1d22a452889) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xee1bc33863) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb215c2a853)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 91 [92, 123, 27] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17a2d452895)) (.fork (leaf 0x1ae17c2b817) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x12622c41803) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d636c658c3)) (.fork (leaf 0xfa1b43584d) (leaf 0xeadce252))) (.fork (.fork (leaf 0xa212423809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x17a2d45683d)) (.fork (leaf 0xe61ac33863) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ae31c4b857)) (.fork (leaf 0xf21d439855) (leaf 0x105e04262))) (.fork (.fork (leaf 0xc214427811) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1de2c45782f) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1d239464869)) (.fork (leaf 0x11218f) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1aa34c62855)) (.fork (leaf 0xee1d439863) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x11620c05803)) (.fork (leaf 0x1762bc558a3) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1ca334628c3)) (.fork (leaf 0xe21a433849) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfa1ec3983b) (leaf 0x110619430))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1e22c457831) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1aa1d42a845) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c237c6d89f)) (.fork (leaf 0xf61cc2d83b) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ce35c638c3)) (.fork (leaf 0xf61b43582b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x14227c4c821) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x17e2ec5589b)) (.fork (leaf 0xfa1742681d) (leaf 0xc8589310))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x16625449883) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e61dc39863) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1da2f4568a5) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x1b21642b855) (leaf 0xb8569236))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1d239c63867)) (.fork (leaf 0x11e23445883) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3a03c0688ce19832048050)) (.fork (leaf 0xde1ac3384f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ce1a433863) (leaf 0x124898))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1b22644a889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1b235c4c859)) (.fork (leaf 0xee1cc33857) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb615429843) (leaf 0xee19c2b847)) (.fork (leaf 0x1de2fc5782f) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 104 [103, 102, 100, 120, 72, 40] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17a2e45a8a5)) (.fork (leaf 0xae14c23817) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x2022043e841) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d61ec3582b) (leaf 0x1298a2))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1021842e859) (leaf 0x122894))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ee37c6b897)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xee19c1b827)) (.fork (leaf 0x1de2fc588af) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1d239c64869)) (.fork (leaf 0x15e27c4888f) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1e635c69893)) (.fork (leaf 0x1021c436831) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x2402803004003004)) (.fork (leaf 0x1762b45588b) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x19a324628c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1021e42c839) (leaf 0x134838))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1822c457891) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x820c416829) (leaf 0x2023846f8d9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1d232463889)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xbe15c2781f) (leaf 0x121812))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1aa25449815) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b235c63857)) (.fork (leaf 0x1e61ec39833) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x16e29c4b837)) (.fork (leaf 0x1b21642b819) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1b635469893)) (.fork (leaf 0x1de1bc3382f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x5b036)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x2023045e8b1)) (.fork (leaf 0x1ce1dc33863) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x20238440861)) (.fork (leaf 0x1622bc568a9) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xb4561234))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x18624c41803) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1da3346584d)) (.fork (leaf 0xe21b42682d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1822fc5b8af)) (.fork (leaf 0xe619c31823) (leaf 0x123896))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1de3ac738af)) (.fork (leaf 0x111197) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x105175) (leaf 0x107607262))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xee1cc1b833)) (.fork (leaf 0x15e2ac4782f) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1722d454839)) (.fork (leaf 0xba16c2681d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1101e9)) (.fork (leaf 0x16224447889) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ea3646a895)) (.fork (leaf 0x1e61ec3a873) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x12222408809)) (.fork (leaf 0x1762bc5582b) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ca354648c5)) (.fork (leaf 0xf21a433829) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3945a875)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1ec3986b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1da394568a5)) (.fork (leaf 0x16e2d4598a3) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(bitC h 57 0 2 (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb22216cb5f04c62ebc12f4427831602542ee8258849f2d944c4824f13190f4e5ab841f09120b24188837e879f0f4c1e782c8883f2d5c244840980fe03ea1ffc74716be17445b343f996ae122404280fa87db0f5c1ea82c887d7126c254895313f10f7e1d583b105b10f767fc900885ef0bdc72a43d185ee394a1e1c2f71ca10f0617b8e4e877b0bdc726411d823a35921ddc11d1ac50ee608e8d60876f04746af43a9823a35720e9c1d31aad0e5e0e98d5486f7074c6a9437983a635421bbc1d31a9d0bce1798d3886e70bcc69b437185e634d21b7c2f31a650dae1798d3086cf0c8466b4361864233521acc32119a50d4e1908cd0868f074465a4307860e32921a2c30719450c261848c96866b0c2464a42fd990e0cd417e8c7886870cd463a434196aa244a19fcb550d750c5e5a7831682df2d3c0b740a196a60282043cb4f010d0cf65ac809b093e04a219dc6e111490ce61ee82c8866f153c2ab8b6706671d043ed432d86620e72187c7110e262dd2182c2e10d3a257c34b4303825a2d6217fce691cd60bee1998b6285ef39240008e4a85eb2d640948029025d027e04f8b5e85e734b41718d2e83a7352c6a6818b8e9e2d7c0c58b668373359c6b481b916b504766ac82e71ab5042668081091a05002e0058d131a02340c0e9800b06020c84689811d198e335c674800b1a2a33c467d41d399b62e8c66e411d9a06340465e8b99197d002e19b811d064233641808ccb061e32ec1838cab03a60bd417b82fb05fe0bcc0059007200a30ea005c00b18910bce1798c5685ff0c0c63042fb85fe31ba17bc2fb18fd0bd617a8c8e83a70c1464e411d86420c040e88307061233b46778cdb19ba335c6638cc9197a32fc65b8ca5192e047417e82f718ee31e46398c6703a6319208ecc871902320c08e832c866f33c467f4335866a318c16f8c64866b0bdc633432d8dda2d62190cccd05ca333a180c1d1061e32e20e8c321065a0c0417e82f71912322c6418c7718f231cc63381d118c90cb61848c9886430c1c653430f861e0c241828c9a861f0c1c65443099922000c6494307993e0b84650430585ea0c0464642f585f60bd463e42fb85fe0bec63642ff86060bfc62f430386060c14802900318710c160058c4686070bcc62a430185ea0bf463d42f585f60bd463542fb85fe0bec62e42ff85fe0c048019001186d0c060058c4485ff0bcc62942fd85ea0bdc63442f585f60bd462d42fb85f60bf48008fff18690bf60058c4285f70bcc62842f785ea316417b82fb1ffa3fec61842fb801630fa17bc2f318990bd617a82f71ffe3ff461942f78016310217acc4f05e72d4c625400b969e30f2004c00917d6002a178c00917d2002a177c00917ce002a176c00917ca002a175c00917be002a003c009178e002a002c005170a001a173c0051706001a172c0051702001a001c00516fe001a000c00116fa000a171c00116f6000a170c00116f2000a16fc00116ee000a16ecb5516a22dc216ccb53169e2dba16bcb5116aa2db2164cb4f16a62daa163c00b169a002215cc00b16960022149c00b16920022147cb4100150a0e59e800a85032cd4005427b9662002a13ccacd001509de512800a84b7288c00542579252001a12ac927000d094e4928006849f248c003424d923e001a125c91d000d092648d8006848f2464003424591d2000a119c8e1001508b63ab8006843b1c6c001421b8daa001a10cc6d1000d085e367800684131b3400342058d96001a101c6c7000d0806362800683ff1b0c00341fb8d2a000a0fac691000507ce347800283e31a2c00141e98d0e001a0edc67f000d076633e800683ab197400141d38ca2000a0e8c64f0005073e003864b0009072600386490009071e0038647000907160038645000906fe0038643000906be001864100010696001863d0001068e001863b0001068600186390001067e00186370001067600486310015066e004862f00150666004862d0015065e3118008832b188400441938c3a00220c8c61b0011063e2f78008831b17b4004417f8bd200220b9c5e70011059e2b9800882cb15bc00441638ad600220b0c5690011057e2b3800882bb12cc004415b896200220a2c3470009050e1a1800482830d040024127867e0012092c33d0009048e19d800482430ce4002411f866a001208cc3090001045e183800082270c14000410d8602000207bc2ff000103b617d800081d70bd400440e985e6002206bc2ed0011034e0d180048173068400240b7833e001205ac19d000902ce0cd80048163066400240af832e0012056c195000902ae0c980048153064400240a782ce0002052c165000102760b1800081170584000408182b6000203cc0b7000901de05a800480eb02cc002407381620012038c0af000901be056800480db02ac002406b81520012033c0a700090196052800480c701dc000406180e2000202fc06f00010176035800080b7019c002405980ca001202bc063000901560308004809f017c002404980ba0012021c05b000900fe02c80048053015c002402780520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2d5a07ec0fd16ad04060808b568d6b0b7c0154349800a0d22275c4eb16cd1ac62798b6689e313c45b344ef89de2d9a0f3c1e716b507860f08b5a80d3000c03441dd83ba2d6a0f2c1e516b51abe171871c84bb09745af425f84be2d7a17cc00705f109861308b5e873f0e7c5b146ad85e22cfa1d3c3a716c50e761ce8b628d572b8c5b446a780122d1a351cadd16d11a7e41f8b5c8d2b2b945b4469395c22da2348cadf16d104ae0958b58825304a45ac45ab8b562da2347c70316b11a3617086968d171c1c5ac46898dfa2d62312c6ff16b113de3808b5886e30024312435989ee13f45b9430986e20d646908d231a32345c6788b57027e2d646808d0719ea0c2433eccdb0dc633721acc3591a0219f45ab8cf119ea0c2466d80c319b91a1e16682ac8aef3c342bb8f0e83bf077c5ad435f86be0d94164430196ce17645b3818906011a164f98c2513f104be0978b588d072afc340ca97184e2a3a321c64319090d661ac8d0a8c6f18dc7e6467f8c6e3f2a33ec3591a1918ce3198cb08c5f18bc660467b956e2a5a02dc03900b60e0233ccb5f01360b6c31846759f4e3ea433a855d16cd19de2ac854916e519d67d38ac11f5119b675d83b31d7919ae78689c51e1d04961bf8125070119a63fa822b05ba001416c46679c5e0b4471646659bfe378c6ed466393a62dd2330cb5701f62e7407c465f941228141a7837e8cbb24ec4f9465b866213ca32cc38717120e0a32bcb5f0bb2024c318465581b2183c156465395da2bac5ba4651893227e2327c9c1137a2dd2252c4a516d119363518b5702062e2407f464b8bb218c2324c555035a14c2168c2d116bd191e15982a28c8b0acc15184ed8486090416444b3957e12ca1dfc467138a2d921d1c67306c30e8c5b143478f0a1e1c16b432189da2d9a180c55b0bf10bce3c0877905ad074e4af895b05ad07465518604823b112c2238b7282133aec1df8ebc820f27dc61489f280171914323811d03a60c1c6a482f306c20d1c00581d106020c846948d171a56336c678810719b6345c65680df16ad041e65a8cc90212337466d8d191a2e32f465f81070dd62d62084ccd7198a33546758cfb0212343a1a3c34719ca33c467c436199e20d8467d8d11001634aa323c1b91ae519166c28d7686e706e46b8430786e619141ac8d11060e0d8467e46459a4e0d646858d011a06349468c8ba71a2d0d661838cf119f10c2617e8ce0860f0bf41a38ce685fb0d643228647060e0c2432182fc8c8f18cc65946458c5e330a321c64316b2320c3398c808c8732040298c828c8338ec0038e3c8c7f39dc0028e788c7b3a1449d8e868c773cf42508f3e8c732d6c7ce85431f3d18de7e485f31f8d18d67f482f11fd50d9e7f880091fe50d861a38ceb06ce18bc1808cc6868f0d8431a8633068d18d63178cc48c6732b45ae8caf010a2d5a318c25916bd18be65e809f197d18b65b283c706221072315cb6912ba17c2314c18b013e0962313cb5d15e62102311cf8109f63e0a310ca39184228ea30ec98716c9186e5af826104b2024c16c826d04ce2dca305c09305b1181e7868f0f089e27645b243d996d22b746158ae286730f6419c426384c62d7a302ca9118222a622d7c5af16d118065ac86e10bff232437e41218872048421f43ff83160ffc3a38b670bf30cc427445f596b606dc29d81e08be72bfc5ae45f195de2b922f7c03b16b517b623882d9006e04122f5c18704b117a613b823305062dd22f3c0c501920b222f2c4c309820b222f1cb6309420e9a2eecb65120228144ae8aef0b81174e002818f031a0d222e5cb65131a30844c7420196b21c0410086fc8b870f7c1c045c193122d922ddcf8114da3e0a2d0c9d513b60b722cdc3df07490b4e1698597835212c20f1c1e3176607722c9c33116c5014e0298b628b230c9c22c843a84eb37bc13a8df08a4b25cc292402d805a2d5a2c5c92d05ad16164b885848b0f3f3c2ef8fd08b0b24b44fa457b8fb62fbc3ec4577939e272c16e43a187422d8a19bca15066d15d66d08db6826304c45ac457393222d9219bc8d9168d08162aa833683ff07fc10287028ae33ec41768fb28adf2ef4151456d921e2962227cf0d089e3c3a2b5cf811f0629bc53882dc826704cc5ac4569879216ba096cb59172a04b22b3cedf1de915967a482eb1e9515867e985608ac72f642d845358a6a3f722b0c5351fb5157e5338a6516e912862508b628aaf2c3c5818b748a9b29745b345458e062fbc382453d961e233c5a3453994ba2d9a29bc8070e3914d67eb82ef1fb114ce410881f05ad14be49889f68a572c145888b7484d737bc1358df08927124c5b2452592e20b5a28ecb63074a2f341d0451b92622a4a1d2c3a516c5145617785f08a1f0b4c15545098b5a2da226cc35106960b22042c0850d462d921aac35b06a913560c484e889a32da440784cd95e62b7a259c7470fa512c61558bc1054912be226844905b112b622585c9087912a65718b68894f183412081cb054112962e885a8894728345088b74891b26fc2464499940e28045ba449587ce0fa41644493849e2634246c9c305b90d561aa82c889072d7c2e8809504b112061fc8b6488ef1f7460287d688eb1a8c5ab810308e304dc09c82d888df2c0457985b088d317542d4446591fe118e5348a3688c325544ac82d6886716a4218c3e307c2) (ReplayFast.packedGroup 6 0x334396478b94d229ac16e47898d4a1a5a3bfc4b70eeb2bc4348426396be09845cd82628ee7027c359843c8ee30c44185476f805e032c0d586b48edb0cbc185476b847e08f41644769841a08442574767830605a23b2c4bf097a0b223b1c1dd1762077a3b0c20d04220b623afc941128a28d2396c2cb056606a4156471196d22bbc348470996b604941c081df00b205ac16c46d98db21a32383c93913e5122e504848b16c91c165048a0516ae14ec01d83808e073c6478d844f1e023b8c776470196ca28142e0410396ae040c5c980fc876f2d9c2ec818709d10dbe31a872d1bf618e417b8e0f06de18f43998de7076e3a7433487391bfa190476386eb0ace384c76d8eef06f20ee474f8eb31d923b7477887491e0e1d3c78c87511e521d541e8875d1eb614d47b383971ef20d9c7c485610c761c4a37fcf611eed1bf67b08f7287873d5c79a83c28de73c4479146f19dd23c0a376cee91df91bae7608ed685ff0bfc75546699d2e3aaa320ce971d610ede32083b68c7b190431e46399bea382a31bcdf51c2118d66e48dde8c2f37246f243a9875236da30acd7b1b2506e60dc8d8c877b35ec6c6437b86a61c44789435386a61c2477f435386a61c1c775435386a61c1476c435386a61c0c761435385fe1c0475642ff85fe0d4c1bd83bd1cbd0bfe17f8e9886a717841a986ff1c4517862df86fd1c1916fe2df86f31bed16fe2df86f11bc116fe2df86ed1b9516fe1d486eb1b710ea61bb83a91b450dde0dc83771b1d06e61b581b91af900ae007800d05be012c26c802a80f70b84062807f046e01ea29bc7ed044619a2255c77705c61d1c394853685d32b2c48b417785d205da044c2e90111028e25580a2868717842df42318c2e08c20acc61702b10c6630a831882e318540b842fd85fa341c1a186391a3d0dae17e836b0c6a34222b8c5710c6d190e32186368e3715c438d475d8c861c6a3adcf7f1f1d1d667be8f8e8eaf3dfc7c647559efa3e323a9cf5d1ed91d467ae8f6a8e9f3cb4317474d9e163c7a3a5cf091e3d1d267858f1c8e8b3c2478e47439dbe3bda39fcee11ded1ce675b8ecc8e6f3ae476647359d723b3a399c3c11d450bde70b82f68e63386417b472d9bd63802395cded1c051c9e6df8dd48e4b37046eb400b801636ba38fc00b1b590bf638f82fd19c51c7e66f8cf686cf3f841b343bb9fbe0d9a1cbcfe11fc90dce7ef8fe4860f0c1c6cb4345860e3652005c30700163662184c3451afd0c1e38f837307760e5c18483071a8d1c7e1a28d828e3b0d146c043679fc60d9a29acfd50a6918de7e286368e373f0c31b467f9f8219fa389cfbf0cfd15c67cd85708c873e642b8463b9f2a190a319cf930c6518be79d862e87a33ce41e845659e6e159431d8f428acb15947a747119df61c2677387079daa1c1675f87039d521c0617f8e948783399c1e043b99cca0ee21dbce63076d18fe73083b68c7b39741bd42ff877a18f431f8e5b05fe39b231fc63f1cf518f631e8e8885ef38ac17b43799c520de21b7ce2706dd199e712836e8c8338841a943bd8dfe0ef43208e1f0cce38c2320c6411c7d1bfe70486fd9be61bce6ee86f19b8e1bb66da86eb9b3e0ea66c58377837235e21b5cd1d068506e631c81b907520ddc69f8d1b06d506e60dc8d6a8c73341431accdf19e50cd6639833487bb31c419a436787ba0d9c31a8fee86cf0d9c7fb43dd87ba18e431a8fec8c730d9c7fa45718ae23ebc31c8fa48ae315c47dc46438c863eb431c8fa28c8715c47db46338c663eac31c8fa08c6715c47da462f8c5e18ec7a3462f8aca3d4a1e8c3d10c763d121e8c5651ea10f0e1e1863b1e810f0e2b28f4c87830f041e182ff1ce90f0e31f8e82878318f474843b987720f0417f8e72878318fc74043b98c7a3a3a1dbc3b707720bfc73843b98c7e39fa1dbc63d1d190dee1bd83b705fe39ba1dbc63f1cf90dee31e8e8a85ef0bdc1bd86671c710dee3208e4686f30f441bc86671c6d0de63208e4486df0f0c1b786671c690dbe3208e4286a70f041a986671c650d4e3208e40868b0d141dc83091a860dea1a2c1b91add0d0e1a183b706f20dbc6a04343837235b219ac3530c5e18cc1a283350686190a374c73516b91b5e394880f0d5d1b567998f310daa3cc42458f328dab28245b2443396d2173c219466396d2175421946079e1a3c3c30386628d3706dc323469785c21a6c34b465b96ce173c32d46d3952e15745b140bb85c202ec04a807a8397036411a82cd0c22072c156459386222d944818aef131513ce55f8b67158a164c27946d185c2026403d45f18be22da2004c009168d0cde00483368a7b002429e425996be138c273825887cb2da41f284688d9f1fb41118d191a2e1c3c334814b16ad1b36372880906091b2e0398065087916ce0338077087916b64fa8bfb13f904c65b485b3178216b2096c12d026107fe0ff8b588b6316c45b445a98b522da2274c4e916cd1b264218b5c8d8f21045ae46c5800e238a20ac41516c91b0e00088ec85db0bb456746bf94c22d9a35eca5b16cd1aee52c8b668c3f297c5b342f185e2187a07fc0ff16ad1ae64c58b648143027c050430b80020c2a19fc09f067d12d64c68b6482d30b8c0b44417882e2d9220cc41916c9107620e8b6485d70bac25a441b88362d9235bc2e100f503e607c8b568207040c5ab40fb81f6))) (q (q (ReplayFast.packedGroup 6 0xd845e583a08a8b15145ac485392ba214a48ec3110711246e16485e70d6924662808b72922f2d7c2ec85ea8d6f034435b49159bde21d46f8491396b60acc0f0422987062f241c0405580aa016407c4225844a08a45b946b7812e1ada488c48516e52426245805b824a016c16c4907891627e2482cf291ef20f44481c8891ecd06ce5ad81b311d123f64568aad0d5923ee18982d891eb2f2420c48f3905e1e2c5b388f1830e189a477c50314da2d9a373c6e70dca0b5a095c129173a04aa476c43f179610f20b6c16d146d1afe5b2841d1726105a35ecb670d7e301435e48eb808a04b2042c08516ad23a65ad853b11b9239e417800305b123962f189f891c7202c5798ae691c3276c3c588df8006116416c48dd8076077a2e1c34f0b8506160c284e891b7026c5af48d796ce05ec0b488d5816a0c82469c8a116bd23465788ae6919f2d7c1308b9504b9233624487a68f1f24b43c748c793e61c1c46048c5844a08a408e48c1926e14ca45bc2d1116e2d7a45fc90f12221ac245cc52515cd22de04d8630915f2c5445748b5962a2b9a1aec6e106ba2d5a457cb6711062d7a454c8af03c11b8e45482f502420b62061c0c30dc62d62459c03b0a7e0dfa458c6db0f6522ae11d8b5e91532d6409b8091025d01be07d806f01f911a65b4823908d1228e6cd8d9d044608ac16c48a1893e026c21c489f83be02c40f0489d86260e1a447c13b027a2dca3e1c3c7065e1dc2347c2d1059a1a3a3a7c2fd111e04fc680467586fa2f4c1c2446b8916128423589fc86d70b9c16e43098cea3dec3ad885d0f8500f64228b570cfa36241848d91007a33c46d28da71b3636741de86cf06d50ea64228d8916ae00f46788d770751190e33a86428dab1b543a743c39eaa1b541e146338cea18ca2b2c6d50ac91c76422871c8c7b1f3431e463f8f9a18fa2dfc845108616fc70843b98f9a0ee2399c7cd0e65226e4228308860f211418342ff908621143e682fe86a7210c3e6884506a506e642188450371178642288430bc1226642188450b7e382a44bc84510860ea21bbc84510860dda447c84510860daa17ec84510860bf21b7cf550f9a19d436a836e8e4f002c393472580161c923aec6750eb915c633a85708e3719d438d463b8cea18ea3a9cf550ea51d467aa875087a31b541e8462f8daa3cbc317488d9eaa3d62444cf551eb5220e0c3816890ff0cbc21c404f83be013c0f241bd837a0704164487b85522e9415548798cca370c6e64877953a2a845ba4875910221fc16e48738942284c5b1833108710c0e5ac849f025e0c0c04b804b059121c642b82eb16e521be5ad82b3036e077a080c8c90efa229207fc101170e03fa436c6b9183a12d2435c96312ca0b5a22dc453024e0b62229c45308b62dca434c3b1006e0e12433cabf16cd02160428b5c90cb06c4323481596ca3b94227881490c71e2c51d48618386217e16582a890bb3e247c585bb1ee23dd242dcf81105e3e0a153c2cd017e0a9a42cc2b3036e0aaa42bc3ad075e2dca42ac3df064a0e9a429ca0513e921464058b5f04760b2c155484f96c619b4764484d8cda3b12425c5350e26158442043d98c1e0f62424ca6d0a0a2d9a41fc6e302051c7e250839c868b2a8c54c400b908a1c7c1a28d89108e20fc0054345868a002a423c2151ae9211669d86e91a7919d633a8b62908700f45ab48419fce0d9a41fc309060d20f605f81b5104920d60db88338a9e14c2418cb5701920acc01780fa9047153c27443f7836a208a1f7c3f707de03ea016c041005a1ad2417ca7914ee0b72169c0bf05a520b62508a13088520ae48586c2827f346409f8d16902f205c30f40cf819e03344fa48278db61b7c16b48258096208e01786b483b7076c0f48624903b1a3c0ec86888e430b5c179873b0e41206e195830a903300cc35a408d813201ea03ec08d00f9205e12686ba8e1b1c343858b74876b0ed416c47cb85961f2a40aceed1e023c5217eccf105f920465788b5c901b020c3b043dd8106106a19ac2b316b500f61ee803d0669201676288039d363aba400cf8114f23e0a10acd9b042a36723ffcf0d08be3c3a313cb6706422f3427843bb9ec63dd2104cb5d16ca0824350862686e70dcc1dd47fd9b361fd46ce45a18bb6173c349435d82722d6210dcf0d0b423c3a104c21b041212d210bc573042e170211bc36306ba0b2211ac235046e0b223fdcd9b0fda36723fccdef10fe37c23f3c47101f91f9634e82d68fc7021407d47e188e204d23efcd191a2e052c0a882d88fbb1abc16b472185ae1c8435747d99de21f3e7828f1880fb01f435b47cd9cae0c5472c47cb83860a823e2c04d0edd0efe1df82d88f871d7431d85350e260dcc2b083ba85a70acc16947bf9b9a378a3dbca35045a28f23dac2a117660a9a3cacaa30f291ece359868c8a8f151c29847b18f06191c5ad47af8cde1f5c0f484f685871a7436342b185620b0c25847ad85620b0415347958f161e52065c53b16b5031e06380cb05910c56481831516c91e9e29d879f80760dfa3cec25d1756097a3c6c2390f191dee54f8a9882ab2d6c092876103c1054e0aa815316e51dde3bd877705ad1e6e0d982c88f33027c04d86888f2f069c0b4421981260972101c20304321a3a380cb6512021c023caca3d147623f43c9c72f05b91e4651d825314691e3e47b86c28f1b) (ReplayFast.packedGroup 6 0x370c6f88dcd12791e863d287a1102d2b8616681b7056602fc30682ac8497092c12b86bc90b30b3405f885895bf346468b87190e2e2dd256ec2d712561b0a33cc5d50cf12b6e4d38a8e95b31d3c568ccdb01863372567cdcf1bc6296a129c24704a61af22b4c5d50ad1294e04d8a52959b0f447594acb813210e2564c80710120b5a30ecb650c3a30a435c49a18dd223a24cbcb65140a15ca2a6c48d132e268440e418596ce1d94198818489671e1435741db8a9a308c30f405996b219bc259847705ae1acc0ed4049809201641c1436b88b227541b54a7996ae04e453c4ac58662176445045a781362ac2151c5a70b3a0a8a560c3c705912aee0528630956b15947b14ab188722f5c21d4aaf859a0acc25882ab16ba22ac2664aa995521a8a20ec41500e6107231fc8890c7d18f6444863c86f322241bc473191121cc217bc88905ed0bfe44482fe86df22241b74aad96ae227c3f34aab96ca2bcc2e04aa9982e1a52552cb6505b212bc189841a952b176c2e7869486d70dac16c4a8b810a1a344098b5c95071df446487d690eb21d4131431f863e0c2a53fc48916c929f605580a903c9203620e84190626203253dc5b70b722872057cb670662196c05784e8845700d4115891285e316e417847cb8c1a1f2a53ccb57006a040a1e6c3cd12c22d9249fc4a1105a01b449f4063831213d2030c06100c610e2036c44300da10e2539c5cf0bb61aaa427ceb5109d13365b4895d099929c65b489690d4529be5ad803b10dd298e7768f070e9a259c3aa875d0a6a21042b087130c763e247bc890313123c643818a618cd63be252fcaf116b92126477884905b12186245847f091227d44ae8b648f9721845cf87ca94bb1fe45ae4a5b9bf6370c31a497f9ebe3d8a473c84911cd25f64bf897d14690ed64448f6f16ce185c6fc8e0f0c7e3a6c7578ec51db63bb47808f150aca0f047bc875b0c6a18e431e86690dd61bb43798f651eea3e2c31d85710a6a0dcc2b0867f0c6616ec7c241099d763af408483b494b32bbc45a4a55891628143d348e791de239a056cb5f059a097c056863081eb02bc35840f381e603d41bf4a53859a18c2411c82316cd294606187b0949f023c0974a4d88de28cc57348d596ce060446a4a2f927228ba522c931140a16b2520c81306091aa60c582608d2f1aa434b436196c60e9c5c78360947f2a7c55c8a9a9467203c40982d69463123c48848539262214a26ac4d516cd28be36f89e8945327242858a9689ab156c26a4a278a862d6a512c1b50055222670e82bf1c350c1e444830714463642183c3071b51288e6cd8d9d17763622510ced31da20f344b08b6488131c3c38a82dc818f2d5c16480c7081113565b385d109a9287e4988abf15462a6a412c1bb104919865ab84890076198250ec213041e2dca50dc013001e2d9c3b285d1030e0c8250ccd770c2a2d6c6d28da7042a36241de4a0d9ede295c7b8456f819a0acc152c56f054927ee5b28a09096927c6061852513e527be2b286739e2a3c5c3358ef90dd9014e339805316b127ae1e6895d16c921ae435894e93d325a450989f293cf0a8c5d082a88e571cac6f38dda93c718342f285a893a72bc451a49d192722a424e7c239054d1d4e008801706720ca424b84388ea3128421c832916c519f65ac8d010cfa0bf22afc55f16ea2bd451b46d58daa1d4a317c62f0ea5199e31787508c7f199c31f4889860e36aa3a9c8890ea50f064448f6887730ee43e683c11d4927361dc8ea087a30ee474f40dd9e560f4206dc0db01b9272e2278b6504361fcc3f786069393271c55f8b66938f15745b142bf96b60afc5ab4979838a25e24c2c015130927160d1819f12722502458c9530d3a22c2004cac30011209605e882493772afc5b38b630662157427447b18efa1ec23c6c60f0f1926de404869d0db116f62f985bc87ab12f41ea49b392d622c24d7c9710f1d24667c08f830c462462436c86d16c90fde06483f69357202435286990db10c5e18a8316810f021404346158e3a18524d4c3c7088910b62168b5e934f24e449b82d6934b2c5434a499195e61a4a4c7c16316e5263625c84bb0591262e405869093133ca41e841c18382013602686b4930f1504178495192622dcc29f8950930b1d9440d498195de1a5206ec0dd059125e63c5872f146d25de39486ae92ab2554487894e92eb2da430785ae885b0b34216496d893611e2068c0d101aa0b22061c0c316ad259e36a875092cb012c218496386ee225c2ba82151b1104ce29d8857045104be5ac812f171e04ca446cf150acb22347928564886b10d477c479d8f3a2d7a4a8c93b070e215c5b140218042007c3ef8b5690bb3d7c7b18f7b0eb61d7429a88410ac21c4c42e863a8d5b2bdc356494f91f21b0a379c6f3078524ce4b083c916c9162e499858a8b572da42d58bdb0b6125365ad81e7171607924a5c779157e2a5a4a4c92b05ae24dc4f9494796b20b340974943836206d416440ff81fe2d5a4a0cabf05e62a3a49fc14305b124f66f18df88e9f2d5c678874e926b2bc451e492f926e1b0a004c8d9001113c613a826b16e5048e274812309e124b655c8ac30c9d24ae4b3896b05ad0f561ea892986220d2c40d492795e2218a492c13b027a0d6423849238dc2248a150c2a9173e0a8211dc23904761a8a491c9691243284c342491f96c6)) (q (ReplayFast.packedGroup 6 0x289c551889f122613641bf805b01ee1b2a3cfcb5b0076218407c4701944e0782212c4af16c90dc6198877d151e271c55f83b716bd019606480c504fa0a6c3b2870116d20dc406480c50eca2da403289730cea2d72032c10d022e000406480c50eca2da43808b6304fa0a6c06183470f3e019401d8b5a80cb045c0868b69000224e429987a516ca122408c8b690f7225744b48b65126221a430e837f144e0cc421284af065e019447647b98cea2d723cfc49d15222d6c51388610f3d0dc62f382e301161ee452f87c106e22a423e0ca2711ba2d6a3decaf116b91ee65b489390a4a19d45ae47a596d22574388406580ca106a3d0c72913a51cfe03c865c8c6f18dc31f467596d22bc44c5437191261e1c0a1c5250d2103865e8837c80ab038405f80c9018a0a54145829f04fa0a6c1b8867505160a5406280c9017e2d641b8814316ca257402a873f0eca2d744ae82e315de2a543be8b5f122e061c04f89bb136e2b6a39fc71110162d7233acb690b9e1d942d484330eca0f245b282e3079a173c3be8b590cea269c48b809f0e1119d654786051376289c33a4709936e2d7233ac08103bd19762508a1308750156066814316ca25745778371152a030c5b1833110a6038c07080df018a0a54145827d0536179c26c80550cba0cbc44f8a2708491976033807504bd0cbe16c83df061a0e120a1c61d06e21df4066814301c6038406f80bf16b203240628295051609f414d80c314be0cbc13e829506e21df430e8a5f05160a6c1e683c9078e1a442f3881f10422d7c48b89a7030e019c54786050f4226ea197c7090bce0cbc416873f144e2a8c18886750cba0dfa39fc00113a22d8c299831107aa19d434847098e12061c5af470985c61df439f8a271546077c04589bb151e24ec38486568e7f274454b8a910a4a26ec4d3876510421a4233ac3cd12ba106a24ecaa315210dc61b88701053e0a6c5b1834f0a6214ec5ad44218166098a1b8c54f16c505160a280d305b1053624e837082871cfc03b80e301c2037c06680c9018a0a54145829f04fa0a6c061814d08421d9438087a100aa050c212833116c5108614d827d053e0a2c14a80c501920384071814d16b601dc06f84210cea0cc45b1467580aa0b6444f817b0a8614ec2f3867516ca1f0c49d86048f432d6c07180e1144e2a8c0ef889f03c2016c04581170bcd1c0625d84b90bcd050e16c84af024e050c5b2895d10a61c441c2889312762a42212c89f0b221df45148a97157e109427546758b22257433a81e70dd202a43108b5d0642292c4714675816e02ac131405596b60154014805703c217d42a1877d0c0a28a449d891e8b2302e405a81e6884b02ac05481e688431124093814308b22d94577895d02ba19d41c2837d1276150c302415d9202265a0a6cb5b00ee05745b487650b5216c4219842508422f5c49984230be605cc0bd814d16ca1c044808a050ae6164416c805703c2079c55986e912f905363d08b5b029a015c0f081930a7e2dcc1b8855916c51e8616c8145024e050c33a838506fa24ec2a1877d09e62a4a2aec4f50aba2a620bdc17b0f2b05ac0b4473f8bb22d7a392cb6912ba264230ec5d916bd161e2c38b5e8bb709246de87248ad737a433243358316176c52b862684a71ddc46488a4849709cc5af42499b6222ac6d9421d9bb6379c43c41fb80ae0b620facf751e2a2ad206ec039076208a2065c25316ce037423180cb0dd229bc5ab41f392063de20e3c4990ae50376125825316ce2afc40b821d01ba2d9430e81f30f7a2a3c3c082f303a620aa06ecb6704a607d406e8a8515f503765768b67049607d43de8b5f12761e5455f825304923af47e881cf038e2a5c3d28a2716d20f242ea81fb1da63a9c5b181f305c23a4c6ed8f911e1e22ac6d881cf038e2d9c2b58f6f05f624344508ef90cfa1c741838dbd0e4a2d6c50c8dbb1ba61cac6f388790e621ccc39c8f5f08c61e8470a837907a23acc7648edd0e7e1d1406e899316ae122c01d837f04520c4420088ed01260f7c19a8943113d037677281fb1da63ef470a837907a23acc7648edd1de23c1478c86670eaa1d7429a88410ac21c4c31d8f891ef2240c06e88151db63b147578e9b0c7e383c703880916b91e963c586bc8f432d7441487a483eb1e547498b67157e205c6ed821d1f222bb47de8b6904923af41258f0f16be22ac6d88fd1039e071c2b58f6f1aee226c1838dbd0e4a3d7c53486bd05f624344858ef916c63a9c51085d5079222845ac867d104e28646dd8dd30e56379c43c87310e661ce454787c10efa1ee43dd87a103ea381c3448acf1c2620b470783790c7e0f4474d884f1d5e3b74762873f1db61d147798f051e32199c3aa875d0a6a21042b087130c763e247bc8903131203747908815080a25d23cacb67039e071c3ca8b5c95ff1df43414afb94d228f23cdc1bb0f352bb65768b5c95ef18e431e47bd8f7a2d9a576caed04a62d9c57b8a33121624ba03dc099079601ea57bc25316ce204c0d187c108c61ba40658a6f16ad2bd616485e708621b42576c25316ce07ec4b887c116b614ec5ab8a6f0dd2118a575c6ed0de51f065b389410f7b2afc4d3821d102d09562208b9b0885092612482550d7908662ea82188f431e846ce8575077a36243e087bd102d2b966f7826f1be12b8e06681a90566214249ec2730f4b) (ReplayFast.packedGroup 6 0x23b235ac3510d69244642b8910952b12841c889f909160e1a488c911070d2a4e7868f0f1056117422a822486930eac1a44a8b812e10e21b9c9031f0a3de43198f890c760dca531ca270c4129662ba8dce94ab262c16c4a218aea18d24ffc3c513df12bc30549e79e1a3c3c3ff836a93b73dbc5b38f5f0b7625f24e8c633138f19fc2b049bb90ee2a5a4dbce9d1d5d0dae4ed836a932f3b141b68eec9327013c16c49918f2a0db24c7c55715cd1f5633787d493172d8c19183ab074925fe6cd8d9d11460b943de40e792063ef4073497d9df23bcc44c49759e022232305c443087e0c8c305496395de2b9a486ce0f0c7d242e16c83df0691237e2ba8dcf1bc523761948438919700e41d883829153026c05648999e0a1d34381896713121d5448180e79ef23e2431d80e6912f289c54b484196d228cc266479f96be175430d45e186520c2a2aac06d07bd148e402836c870f0e1c5c583848a43178431e450b945615ca15dc0f30a9e2d8a072cf8101ca3e0a128ceef1e0219cc3cf8f1481e703cc2aa8b6282b70aec0f040f382b62d9c3be8a1f01e62d7a015c031005503de1ed847f019a11e2079cb6316ae2d6c01d852114aa03dc5ae850b0cb2056c1288b670a460e441d5839501e608e42ea85190a3e11bc4fa8a87127224dc56488970076142c29189c902020acc4548a6f113e13d437483df108228ea44bcb5915c104ae04d812a81e7030c370812d16b211c4079889e912711c40974889940a24c44ff487985ae1bae35989b685ff0bfc33686ea8f4f2c5447142af8cd21baa0b1c47f06fd056e12882af16ae09445ad82b30a161484291851f0542191c4f38197019a2d645228a55018619643d389f90076058c2478b630942284c489889f071a035c1ef815b08a6171421d809316bd0946128885d16b9094612888ab099a2d72128cb5b16ae0acc5b485210a46147c32389e7019a2d6452a85ad10f209443484879926e24e45198b5c90c704ac5ac485d96d22bcc4c5484d92622a6a425c4710259092e6f7824b1be10dee46586a686a70dec1a98ef90cd61bca422ca5316bd210e299810090830b943c548059d4e2d8c749866d100920ce4b38754905f092c16c43738ae219fc1b9482b8ffe0b64414cf0d08b23c3a40bc95714b120566bb82488f2b3a9c5b18e9d1d5e2132397cf0d1e1e1ffc46f821a82f305e43ca41c5838a072439788628fdb23fc57d45f18bbe17542f847cd91f217023e1c66f05b91ef63f687f505b907a66f78df883b307640f487d684a32bcc5ae406180c210e41288168855f08e45af42a9855e0b0415447b99e1a115478746b580661ad41ca83828f3f113c77143738a6a15841b9474f8e2615820adc37f0706056c4c7406186160184164458795a21d3a1e1c58714c50c262c383c112fe0c221dac58714420ed2124c24915a2258a1bdca2115a2092444483c30f9a210c422837b1e451e262c3885c8e87161c18443a995a209241d446eb94421baa2dfcad1049216fa393ca210e85159e510856685ff2b4412482fe86a728841248ad111120d4a0dccad10371178656882490bc11c2656882491131195e5688249112d0dde568837685fb2b4417e436f8b0e28841b74575849215d230ec2490e4d002e124800b1b7e375a29ac5870a6915862c3856086db288476d428f849236f213cc2491b75064e5108edc82cb2d9c3a08a6b03b5050e019802a81ef11fc3d340e78b0e1c6c42540e590920b9441740658b0e3d7c3788f1b1312240c4f7885c80ab030c14d827d053e0a2c14a80bf019201545b1806501ca039c49d89390cae0a6c14a806501ee050c4418b5e8287050c01d8b5a82870a6c13e80f70f82030c14f828b052a033405f80c900aa2d8c03280e501ce257449b89390a662bbc573861d0f4a24ec2f384310f8626142da83150e1228f413d88e9129a077c0b2819306da1df45258331152e1b4c1478279029a178c1d3865b0ca2124428081428caf2d943e185e705c6269c292879f0f7202045b284890792245c1318657013e02cc545878915491ee633a8b5c8f3f220c5af4789806e03e22cdc03b01f1050e0038b7281ef030c14d827d053e0a2c14a80cd017e0314064805516c6019407280e712ba24dc49c853315de2b9c30e87a512760cc45ac86e901ee1ba4498893b05c602044d381430f12166c0408a4b0c4e195c473459b893a0f7c32b40f78bce10c43e18985062a0c3451a8a2716b600ec44f89130e12268c2cd848b01ee03e22cdc9f9094201b416c803f0b351c2618a85930ae6021424580f889eb19bc3fa8a8281cf24ec1988b5916d210cc2d585cf05c617cc2d48931134e0f341e48b6501ce05a4374814309ea014c32b833107be0e94215891689eb195c1ef84f5138e156c464877d0fa62d7c314870889eb13d42748a6d09391e1e3748a36893b188451b8a2706e30c5432c414382d202cc13140e7830e2d7a072c06516c60a7c14d80e5069e20cc29d8b5a81cb187414a80c9053e0194061829b04fa033406280bf16b201545b18371086627a42f3833101ca0a6c13e8b5b01ce019414f82950192030c14d827d019a031405f8b5900aa2d8c1b88431086600ec0a189e9066202c40eb877d093a1364430805b0d9603e20a1c6050e01039e3e0860481cb1e7c07380e50f7a03dc54888930f0e1e140a140f796b6)))) (q (q (ReplayFast.packedGroup 6 0x240c3a18f630aca3c5433987ff10520abc451883285ff2d8c753879505fe0dca367cd770d9e2d6a419cb4b0c7920be00284088c0f079c3748a348be30a8425880c909d90ed64bf82fe832f065c49889c90689065e5b38b5d032e21745b5412b82562d620eac26b04ea24420e2cdef1be209bc4174197832e2d745ad8b6303aa2d8c0e2819683ab2bb4268834d1392269c54c8a2702c62d5a0e2c60f01ee2d5a0cbcb5b16ae00ec5b385bb1ebe381c6ed8b5f1ede2d744e48b6316a62d8c5ad8b57056600ec5af89c9032e24ec5478a990f06289c5988b16832f2d8c5ad8b57056600ec5af89db0be227240cb89cf168a16642ce878316dd065e5af82391d2635dc44d83070bb60a3c6e18dd10e56381c17b87331d4e2d8c336873916b62d5c01d8b6713b617c47908f5f16ba2bcc6ed8ef913923e445ac8d010cfa286413c821d1b9a384c6f1837907a23acc76481930e4e33c40cb8e931aee226c18385db051e370c6e8872b1c0e0bdc3998ea716c619b439c821d1c260de41e88eb31d92064c3938ddb1b9a378c5af823916b62d5c159803b13b617c47908b5d1df227242cc859d0bc219fc591878303aa27245b38a27153216ec7af8f6f09123b8c7788f050e9a20cc49b8489141217dc0ca82391392289c0e285cb0d3a2c920eac387071a0e541c8806d15960f7c0bc891a832f07547498d7711360c1c2ed828f1b8637443958e0705ee1ccc7538b630cda1ce450c8279043a384c1bc83d11d663b240c987271bb637346f18b5b16ae0acc01d89db1e422d9c2dd8f5f16ba2bcc5af8f6f1df227247c88a09091216b47718939126e3bc45198f0515ce1d3458789670eaa0ed42448a09091e27245138b230f060a840cb81c50b961a7459243b587062d446fc8e0f0c7e20141b6870313120ed43ff802116d90ed65b183ab143209e46e6866d1d4e381c6bb8b5b1f220f7c45182e7113e1e0c0d48a971b122a8454e83bd0aea0ed410d89cb0c0e19bc46187d683ab0e1c1bf838d075a0eac5a88391144e15045918df915321fb43c181d51c1e24dc15082a9146618fc5288197040e254440283bd06da2c944bf8ef30d3a1a342ba8f05013e1d34381843b1562259c4c4845d1dc63c3c1da4b539f762bb42688b53134e1e0c54c8b45144e2d641c58a090b592dbe591867e96db09241da467f96b60e0c596838d00da2b2c1ef8b49113d07162448ee3090a2d8c1598b670b763d7c7038af31ede27247c88a2702be2c8c0e284f10f0637e4707863f100a0db477687031e0226244818f791f1218ec2b88535072e0d9c2b0867f0c663e147ba8f630aca3c54786872f08ba24441608267043e0aac07182f88f271e4c31049db96ce2da44ed8b6b96c61df45ad8b5f0baa2d5c01d8b5d13922a3c54b893b144e0e0c596838d072a0fdc5b081b1086212ac21c89a7013e1b325b0ca2716b60acc5af8239007617543e0889f07be01b404984310876020403c825c96ab289c59849db96d2276c3078b5701ee2d8a5a4c1b1036a2d244a149db93b6381c5af8fbd1bb63dbc5b38f5f0b762d5c5a9cb5b0076272454b8a271e423a4c6bb889b060e176c1478dc31ba21cac17b87331bce3e44547893b16c63a9c32c837f0cda2d4424487391bfa3b8c709856706f20f447598ec9032625f41b688050c7e383c6fc8de31b9a09e42c38a1893b72da45af8b5b0f06276c307856f16ad2d1e6ed8df914b62d1c48a4b519bde37c4139826f07bd276e5ad87831c0e3ef45b48b5f16ae00ec5a282b316b2340433e89db0db61de44d38b1716422cc45b149db9d2635dc44d8307051e370c6e88a1904f20874709837907a2376c6e68de316b600ec79085db0e560bdc3998b5f16ba27247c88b5116c63a9c245866d1d6633c41c587371d92289c0c98a990e4e276c49d836d070e20141d5863f1c1e37e452d8def1be2092413787de96a32bf45b38f211aee3e444fc89f516c63a9c250893b150a19b475987ed0e6e3b240c9872713b60db4402863f1c1e37e452d8def1be22454139826f00061ff416c857513160ef45c88d88896b20dc41c84b482b7083c0ad4b4f87823de207bc497069a03da5a6c3e112850dce1b68ef304a23c142b2874d0e063d8c4b389891eea1d541b94b4b944218e21b5c2390ad1076622f81d906d50abe7498b631d4e19b41574b49886217825a3c7fd0ae92d1605f8aae8d8b1fc43624b438bce191a5a0c0cd0c8d2cfe551893115312cf6502893113e92cee7868f0f08aa11745b94b39878a04742214207840e362259bc36310791b3e2ba82490d9e366a59ace1306f12cce7c088491f052cc6245838a965f117c1b54b139ebe3be4782874d1dda1c0c78089890c5e2c4c4818f710f12139c2b2825d1e2a108c7864b2d872219645ab41638076058a595c347152d21fe2e782c9086221fa594cda504f10e2e1c5837e964f088c0f14b2585e62a5a591ca27152d2c865138604963f0eac44e4b1d859a0aaa58cc4d916012c4e7af8ef91e0a1d344b38eed0e063c044c48b12962f16b44fa8b5901860b342584b139ebe0f0c4818f811f0620043c48505161b1cbc4464a8b87c62a2a585c9891e2a240c2b28788960f14dc6ce4acb87c62b2a580c431130a0b2257dcec506d92bb65b48af310261a4256dc03b12252b46061885287170e2c1be4ab5861e1e2a559c06b00f2) (q (ReplayFast.packedGroup 6 0x267c4d186ba8d9f0a3414b86308cff064c3ec89888ce7286413c41979d8e0db201ec197007a2724498877d151d15765ab803b01fa0aca137c06f05b1065e0cb803d04de2d5c5ad803b16c611fc1c58a270efa1b4a07bc60f01ed09be4e48b3f04de2d8a2aac9430d0d13960da866284df00f40cb877d06622d7c2ec8b5d16b627245478939126e2b243d2826f139200f40cb877d16ba2d7c547893b126e24e456487a516b62d5c01d83310bb21b8454a8acb16462a5c1c1839507ee1d945a48b6084df2d6424f8a8b04de2d3456244d38dca269a01ec03d13920ed201ec4d316c600f45ad8b5708fe00ec1c58a2716ba27242688aed134e2a62269cb6316ae2d6c01d8b5f1392134c5ac82cd017e1394281c33d072a0e6c1c144e596461e0c55744d3807a2d745b484d116ae2d6c5b1842310261c42211c03b134e16b424582ff96420e2a13ac3df0711081e1988554807b00f41038b6284a30b4425842078c1e03dc5ab403d807a2724103403d84a2065c2e78b5b16c60cc401e8b59093e2a2c3394061897a12fc4a18b42807b2d8c5ad89c916ae00ec2118b630cda3a9c7498e071aee226c183828f1b8637445ad81970ab600f413c8dcd0ad6384c1bc83d11d663b240c98cf11b12161c1de8b5f16ae0acc12889cf1a0208dc7af803b07f615642a48f2100c2173c77c89c91f2224ec49b8ddb0c6a2b3c707863f04ea0cc411c85cf139212f425f8b430f06250c5918b2d159509d613a82e107c60bcc5b742759bb63a9c6bb889b060e176c1478dd10e56381c17b8e930e662d8c33687390e4e2d6c15989cf1a020cc411c8f7116920aa432389110192067413a8b01123218e40c38a1b02f618f41ac818d0fbe0bfc10c88a2884716b4245838b144e2a62137c23901360b34562814304dd09465ad8b5700760acc5af8239032e2d8c2698b63032e2d7c5ab8b5b00762724128848b0716289c24e8a9884a32d7c5ab8b630472065c5ad85ad12760944680809b059a20f41378ac484a32d745af8b5716c616b449b89391bb624ec7538d7711360c1c2ed828f1b8637443958e0705ee3a4c399866d0e72161c50c82791b9a15ac709837907a23acc76481930e4e065c2ad8d89077a3d7c2a48b5b00760acc67885f7032a3c840308f710b9e27247c88237159e383c31f880506da108c1288fbd1466167433f8a27164a1b6c182826b13f1134e5ac82cd017e2b141558a25036210c2002c575000a24f4451449d96ae00ec1c58a270a920acc2fb81950472173c4e4893b126e21a41c38b25072a0eac1d682e107ee2c043b28187036205ec30d83df051201ba137c917086109ae04f887284a33d7c77c8ef31e0a1c0c4c489031aee226c18385db051e374439582f71d261ccc33687390e4e1d344b38b5b12fa1e247c08f830aca1404128891104d609ba211c4cb0b323e047de897c876b24c41a2426f9aee2d6c7c08f8314ee140c28287df076908de2ba86cf1b39081e4988344831f127c5454061832e2d6c26e84e516be01840c78b6280c3272403089310689063e2e782390c1e125c5658b57019a2d04432823680c32d7c0cb806116b62d8c2e784e5093e2b1454583e112862d145ab406196c62d6c0cb8b570b9e00ec5ac837300c20f247718d7711360c1c2ed828f1b8637443958e0705ee3a4c399867d143209e46e6856b1c260de41e8866d0e6e159c5af823907c22d6c1f18943032e2d5c0c78b4309ba173c5ae846f11061ba42328f5f0542081c1de86470192030c79084e51df23e4449d8939126e2a547538eb31bb63b246f18193168e3bc47078f050c7e1d344b3826f1f7a29345258a3b16c212721fdc03b091e15041c5437389ca139c26984dd0ab901865ad8b5700762d640cb84e509ce134c26e85cf16c615740cb84dd16be063c234823916ae2d6c01d8b63138a173c5ae846f056613944e4893b126e19fc5268a271646292c3c187b114a228ec15080c9152a1ba4030418f96b62d5c01d8e931c0e35dc44d8307051e370c6e8867d143209e46e6856b1c260de41e88b590bb61cac17b873316be08e40cb84e509ce134c26e85cf032a17dc6ed8de316c619b41b98737079216747718fbd0ace157433685491e42381c7c8893b1d4e3acc76481931de2063c1b688050c7e383c0ea8df8831f3d7c77c8f050e9a259c2a48eed16261c0c78089890846240c1608789122215940c7874286e72d6c5ab803b16b2065c27284e709a613742e7855d032e156c5af8b57138a2d7457e867d1aee36241de889b060e176c1478dc31ba21cac70382f71d261ccc50c82791b9a15ac709837907a219b439b8f5f0a922d646ed8de30bee06545ad803b05663c8411c84e509ce13742e78ef913923e4449d89370cfe3a9c5138eb3164a1fb4764869d0db62d1c0c98a951c1e1c9c12a84390c7e0fec04f88051dc61a341b68ef11dda28cc7828fbd02621d340b9896712220194160826b055e098c31e80e906e618e23a1cf0d1e2915762d68b550ab90dce6cd8a2084df20141b68eed1e021c0c4c4890306e61d0c6f78df10ff23d8c1378b0c884709642118f0d1e2a15941e0878887f7047416083fa90671ba451d43fb87f6112422383870762186a3cac69d0b8108de11b8b488ce72d5c05f803b144a2c641208864828703540a14225844a0b621b9c80506da3bb43818f011312) (ReplayFast.packedGroup 6 0x24ec1fa440782be0b3401d80bf0a050dce046855916b62d5c1fd8549007605fc0af838b090a2d7c01e84dd0caa08e423f8a090566139c5ac8a13080e16b44fc893b126e030c41383830c7a0b8c21a8373050a10ca21ac239113e12c41ef82c116e609c410c43f587060dce1fd84e309ce15242ac826104b201ac1ef826d04ce24420bfcb5d16ae1e0c5ad803d0caa2d7c0bf860f0add05fe5ad803d011a137432a85590a92156c5ab8b5f04720fec159878309c6139c6bb889b1b1236443358f910cda3a4c703828f00163c840bf8b5b16ae00ec159808d0f0600f432a8bc116be1ccc2718b5906e62d643bc8655126e0f0c504849c82ff33c456c83bd04f2374c3958535139e0a945ac8d0101860aa45098407046e27cc7538ddb043a3ef42d884a5159e24ec39c8b3507ea24340ea891107a23b8c74d8f5f02fe159c4278eaf1b8609741838afb0c6a10d43a48eed15ee3c144b382af00c91cce05f8b1c830b2d94244880c801f004c00781848e63068c0d7886a87731cc41dc42f785ee0ee2393c7310e6514d617b8732872f14d41cb419383261c9a30ec1931de50c1e0c98ef0851f0c1c14743799c2a0de213ccda704f1177e2ef8b5e86df18741b7473d846a2bd2390ca13127d1c664f18b688e2728cc39046798cf22d7a384c23915c1086610c8b5e845708ac5ad46b5839225e2357c011130902f65098750805702f401541db83b62d9a33eca27145105be374816e86830bec1a0414580f20512330c8f30c7d19565b48b150c55050e0da81428c7f20cc441463d836a1ad2285c50b0c7918e611c85548c2f2d6409c88ea8bb719bc27b41e39a32345c41787de811b2d9c0468aff03c508b65b3873d03b608b425945bf8356069c16445878e1218f22b0cf191e022c2a287c81d0f1507f67598ec883c7078c5ab81f903fa02345ad803b0efa057c48943d98c6201ac130422396360dea0f1cb57011a0f645ad877d02be00ec4e48a8f12760e0c5b186e1126e0eac1c883950dce2d9c3a38b5901861df444a88910d5e1f6c37481e316be088c42543d996c62d5c5ad808d0efa057c01d838b08fe28244fa803d16ae2d6c01d838b08fe2d7c50489f9142624ec1c1839516b202fc166833c86db376c567423b8b7e18fa0f6c239059a1952046cb67007a2d6c04681a903da2d5c1598b5f059608ec16582b303521e3416983d9096108ee5b48b1506da29145688b590476143a1eccb5901860f622a5caa3120228d21ecca05142627e20f6cb6703da2da401e8b1516ba2bcc34a436d8ade21ec45583d883db07b45ad808d16ae1e345af41ed96ce00f42c38b5b16ae00ec159808d16be0b2c79081a91c0e00f411c82d309620a845ac80c3032a17dc5098b6313f2041c2a5848b127607541c5838510d2289c5ae8939126e2d9c0f68fbd1466205a0f6cafd0cda3a9c7498d7711360c1c2ed828f0cfa286413c8dd30e560bdc399873916ce16ec7af83ab075a152c5ad803b1ede19ac7c88dc31b9a15ac709837907a23acc76481930e4e376c6f18df91c1e18fc402836d1de61d244b387550eba14d41cb83670ac21c4c31d8f891ef2240c4c48f191e0e3bb42ea861b1dc607b44c186068b0f2da458a869515e62d722baca1311110e6e3a386d682530e641cd81288adb15d430b43e9941212242e543e787d20f9c4a186448ad30b3411c87b48a17370c3844423940a24c44fe408d811a272449883448787284c41389f8811b2d7401e808d07862d9c58a8af30d290f0e1e18b5701ee2d8a1e1cb67011a00f458a83c30d2a2bcc5ae43c396ce02344e2803d1392108c1e18b5c88472d5c5b38b5916ba101e5ad803d162a2bcc5738813101e108c5b143c396ce2c545798ae716be22ac2ea8b67162a2bcc5738b5f14a628cc0c5856c811b2d745b48b57011a03dc5b141658aca18e478a863d055e1bc2046cb57011a2d6405f8b5b00760acc5b48b5f059a12c43c1815f0a062d8a0afca27145102365ad8b5700760acc5b489c916be17540af80bf059a12c43c181b1036a2d8c218808d0cc2142c01e415f807a2d9c6c48d770b0e0ef46788b5b16ae00ec68082370ad236246bb8587077a33c4680823716d22d7c11c85d5143209e45ab8fbd0bee2d8c1e18195007a284c5ad803b05662d9c4e484890716289c0af894b15fa059454b87ed15321e0c49d8937134e0e1443488270d660eac1d6838d13f215144c18409147a181c07e80f914da0a2420380830c3602ac48543c39d26381c6bb889b060e176c1478dd30e560bdc3998dcf0ad6384c1bc83d116c619b439b8ee30ace0f0a2b4c85d16d200f45af82391426161c50c827916b600ec1598fbd139222c435986db0a8a245c5b48b67091215a42f9841301f2059438c87170812032c41e87ec922f3b8c7498e071aee226c18385db051e374c39582f70e66373c2b58e1306f20f446ed8acf1c1e18fc74d8eb50e6a213c0c9872707862d8a42ec86505e6142c4e48489152e289c42e4661926e2a3a046c49f01360acc04686610592101c19489a890cb24dc4aa450b93922bf454b8a2710ca2d9c50989f9104e1d1c369850b03b52196245885d87162d8a41ecb1b161221da1e1c66d1e423dbc5b38f911bb63a9c5678eb31c1e3b2431f8193100a3d7c778836d0b760f0a3ecc34b0bc11d0e4d889ad0d751c4635985448da7))) (q (q (ReplayFast.packedGroup 6 0x6c458c417f93921df4547893712722b2420988b109162c942a1838a80c32d6c5ab806500c20a9c5b1406196c600f40328b5716b60acc0308b5d16be273c5ac8a2f1e4234046bb889b051e370c6e88ddb1bce02347498e0700161cac29a8afd19e22b6430a803b0cd627247c883fb0ab2156c2a4817f0cda101c6c48f71127624dc1de81d51d4e28cc13c82371bfa1ce44588acf0c6a2cd44d38b25121a2bdc1e887290a863a6c15786690c820dfc465884f032e282424481930c3a3bbc77182090e923c1c3788f191e2a26242b2862f1ebe0d4a030cb5700ca2d6c0308b63054f033423f839080c32d8c030823916bd01867498e071aee226c147800b1b86374439585350cda33c456c8615011a156c6c483bd04f237346f48665166a0f4439b85490ab22d6c5ab83fb1e423ef4159803b007a19ac7c8806500c22d7c6ed82a70ba212945ac8d010b6208dc5ec8407159e18d4771893b121a159c0ea8ea71d362bdc4278eaf055e0c1c57d8eef0de21d247838f1b06110e5668c81531a2d0e461a6838707220e5423c83f707cd0c264c48f150daa1594184422588be115411240658a3e0192113c61d113106567838f1881b7366c1138d9c80cb019406d877d13922a8c28d412d847e0fd2032c0db0efa2d6c5ab806516c611fc01d867d071501965b18b5d16b62d5c01d80db139200f409680db053e2d6c5ab803b13922a3c49d89371b8610d47498d7711360a3c0058cf115b21854046855b1b120ef413c8dd30e560874393866d1d4e1ce45ad819516be2d5c1fd854903aa376c6e68de31bf20de41e88eb31d92064c09f8f2116ba036c01e866b13923e44504848908263b8c681830704921d2431a86371d363abc57d8eed1e0e3c644c486d500ca289c595869d0d9a1b9421944358cfa0e2a096cb590dd6284c3708413020e122c49b838b144e2caa032c66d1d4e3a4c6bb889b051e2b6430a855b1b120ef413c8dd3043a2d6c0ca8b5f07f615240ea8ddb1b9a378c6fc837907a23acc7648307027e340c12486350c6e3a6c7578afb1dda3c1c2e8803b07060e441ca83ab025a04dc238888f114609b40c08521119e0abc2cf8fbd00c910ce4fc899907d1104e50986e113f10fd65af82db090500166ed8b5f168e001452d40db81b62d8a1b9cb071b35036e06d89c906e507d60fa8f8486e724c41a240db81b62d720b9c943096104a67c088e71f05036e5e080db011a2d6c0b98b5716b20acc0a18b5f059a12c43c181b102520dbc58c412982522d62185c3d5083e0b2217fc4750b810b166cd87bd1b3904a6094809509b109be776856082e7036c2fb860f02fe02342a48bcd0ab200f45ad8b57056600ec5af817314360b8c0d884b10b22101c160893b126e24441e184fd141221a41374173811a018430780db16b62d5c1598b5f00760bfc0b98d01059a12c43c18b5f059a050c5ab803b05fe0dbc4a18431103505ce5ad808d0ab2381c0bf8f7100c2183c06d803d16ae0acc5af85490bee07547498d7711360a3c005855b1b1236446788ad9077a09e46e9872b0a6a19b410e8b3507a21cdc6ed8237159e243474d884f032600ec7908bcd0cd63e4457e8407126e24e47538eaf15f605cc30e859d14661d2418588b107ea269c33e87290c7a232c1c583d314123b8c7768f071e32262436a8dc3041218d457b82af0de23c542b28f5f06a505ce5ab803b0ba20acc33581731dc60c1c3a4860f16ae0acc01d85d102e63b8c790866b0cda3a9c7578afb1dda3c1c78c89890daa2d5c159803b0ba205cc7718fbd0ab215242fb81d51f220b121b7cb5f090602540c0867d0cb20eac1c883950fc10bfe49d85ad14120bfa1a9c9031ef21d6c7b18f751f1618ec2b8839706ce271c3198f851f0e216c59986fd0ffa00841a942c58c1e3c847038065055e2bdc6e1863482e72d5c24483ef01f6104c09840db807a183c061808d16b62d7c5ab80bf16b2284c4fc89f31412127204bc3c10f11018604684bd097e27245ad80610b3205cc1a680db012e2d5a0b9cb5d007a023425f84bd00c20dcc57784db13922d6c5af843316b228bc1fa8b57151e2c8c01d89370c7a0e2c5198ae70e7a268c04283e880c32d6c4e4808d00c20d3430784bf097a036c5ab809782c61ec444b4061811a01845ad8b59097a3ef421a84bf01a21ed416281430eca135c5e689c906de2a5c2a18b5707f600ec1c584850cee10c424f80970b5e05cc222436f8f622d5a030cfbd007a2d6c5ab803b011a156c25f8435097a3a4c7038d7711360a3c6c48d9119e22b641de82791ba63a9c15985e700c2107c77183fb1e423d7c2658f8109b605fc7b885490ab219ac7c8866d080e24ec5af8ddb0866075468082371b9e378c6e1836e880f27242034435807a023425f84bd06e617dc7908f5f09963e0426d817f1ee235dc44d855b1b1236442a485590cd627247c8866d1d26381c1478b5b16be376c2198b591a020bf45ab8cf1077a0acc01d823704f2373c6e98de307ea2a3c33e893b0c7a3a9c0ea83d31dc6370c1b743f58f061de41b989c916ae0acc01d8b4509620b441fa840688672d7c166814309061d92203ca990b5a150c504838a87eb284c49d8937134e209c17086b31236014c34443738bce2d5a0bfcb5d16b600f4046865516be08e45ab817f02be0dcc166840700760e2c504847f0b5a) (ReplayFast.packedGroup 6 0xd3c06e498596ca020c4c2403585b21d8401a89128dab1b545af48a39146078215bc2b7055919e65af81830cf12b1e18a878b146d17be5ab82bf0bde03ea48ac09311d920663bf8b668b170d3c5b1447b849611ea29ec313070907265ad80330392016c0f0435b904e162c4fb41bb83760d6c40c447b922a2d7c0018ae505b103661e7847b01b1038e563853c81bf038c06f841495770a3c56c871c80630324018804c956b24dc54c414d8c060532420c93712722102558cabf152d2abe0da856e952b2d6c0d48432864f0c9c224843c8847254c211491787921a42419caf104851fa62ef87e91066245a545cb570dc22d7c2cf8b6291272d64166889294e31ae404280fa90ab215416c46479286191a4d2c50316b525b623d890680cf019c3ce40d981b225b2351cb15134a305c35145658aca113c78a4895818622541554963803e006c1738b590812055a4abc95712c5296e198849f0889294e3be883c81ff2d5c23880ff05b11a962ea860a8d331a64352868c94a32d9c19883b6949f09245ad48f386622892212c01f003227ac4ae842511d9233e4fd831506fd07265ad8033113d06fe5b281bf039212344ab86b8839f073c0e4813f06122d62444c8a70abd220e147889b1aed071e0e38b649037068444440c1869a030232bc65710350136008804c81a72d9c5af8181119e034c31345e18cae23ca00bc0170bc115d64a985748fd32c543f4484b836e212a031c55b00c5195632a8b6288ab11545ab4503869e140a26bc4d716c5088e56382228f8b14ec59147a792ae1e9a0aec15d16c916a625f823d1105158e5b485630b51090e5b486ab185e1a4211fc3d7047d01f61f18243018a01f21b1c3630f8920961b288248dd72564375492f92e224ba1dfc3bf1e190aa611c82a8934b26945b44a4d803a00643f54a298046007c3f54a258bb210ea50cca15157a14f23bdcab70ef51e265788b5c8407080c0ff87888e4b177c2ea8724931f194c4c74043874e010c1ce47638ec62d6a4f1c67d0701029e0538aba8aef0b9c2bb420796c6081c19883a693b7272454b4815902a2d6a4e5cb63074a2e441d3431f861a0c7a391cb5b0a7600ec24485c3069e227c46683110f350f9e39d872307cd1b765b386b1175e13ba1dfcf0f0ffe0efa2ffcb590ce21b742ff49c790162bc435549ad96ae2d6c01d88b4935314ec114499987560e141be893b144e2a424c2c44d0831260601d8b5a8d6f01fc35b497f96b614ec219481795de205a11fc07f047d25f65b38765064a13524bcc44f1e3125565b283c70622106a49fc017002210c42ea8438927b2d8c25085e317220e9248bc0ad05b1244655186049217130426185a5168503d607a84e891e32d9c2e888f0895322ac11c84a891eb2d5c01b813901f923ce40d890c91d73c5c2b248d190162342465c2d907be0c941b0489d87560c8c2f1810713ee2d94245889c916b2d5c44f8471020503fe04180fe844b117411248a38ed20612327caf10c9d226640582d70e520f9a327c9691169071e32781c691131d1c1f345098a122da243cc1f903ee0e72435c5d51141217e5e8839e90bb2da42e787650261178626c85e090b72d5c244806e90971e0c41ecabf152d1ed62f387b5048605ca2cbc2b30b2d06f616484d9009b06f4026441796ca23d420b4173856605ca2cdcb570566166a41ac18b0c6120ce00f8019012212bc21f482f96b62d5c01d806f02a9206e56c871d1b222ca41b6415b82b62d6a40bcb6912ba1a42406c09f01361802402cf6f14963dc23f2c7290fc906e65ac8d03027e06e23f9cb690a4a1a423f5c8a316b51fa62ef8b5f013604823f0c3cd078a16b20fdc89f03f500fe01f891e8fbf2da458a8a708f1f27a45ac478996ba2bc436346ad940e1ab21b8c3df06e11d6e29d88348ea31e6c29d85308a131744284464b96be0624325473381261bf6559825e8dab026428d465587561952343c5670e89126e4ae83e4892b128424d8106818311fc24a80c08cff06b433bc761041519964a985cc8cab0c8c1d346499a321c5c68b464196d2202c266463d95e61a42031c5d90662018a27dc50109f62dca31bc98116d118ce55982d884cf099c42b45cd94261b84342446188c221e2057cb670b9e02ba2cfcb5900a20b6c09545718be628d22b0c053123d14865328a67156905362e6814c8a3f014c028868887eb0f441fa451b96be17440c486308a0714ec324400f96ce173c00744fd96b204dc527412b96b2127c09544e388b6182a26dca0f0ca1135e02384cb8762247a24ec49708f111666fc837887eb3acc1fa4455807611fc07e44358f1628da079cec903250236079808c88672b6c5ad426f9ebe0c1c782874b12ce09ba1cbc48d0fe6193a1b3c39706cd08ee6ed823a880f0de41dc43fb843e0b62112c45904490306060896c87ef273475943f59d9219fa11fc23f01750f9e3bb87dc87231e3c16b436f8be62bbc2d54061857601821a9c89f05b107a62ea8aca800b00140f443099a32102468b42a78fd21fac5ba4237869a25b2104c14307aa13b20eac2fd077905fe764830680cb06a442f406180c22724498834480c32d8c5ab806508fe01845ad803b13920e2c513877d152d01965b1806116b62d5c01d803d13920234032877d151e24ec5ae817f16b22d7c1598239017e050c166868706de)) (q (ReplayFast.packedGroup 6 0x32c0668b56819705f4071881f0346038c410811716ae01545b380bf16b223240be80c30a6627142ff867104020cfc36082e9048e2b5456980cb0681091e4f98341048e09345438a5f14790fee22488c507f5038e5b18b5b0efa2d5c02a8b67157e287c33c80c309be1f1401d837f053609f40ef86e9062a02fc5ac805516ce038c464829b018609f44088999146a2a8451645398922111c12a41a3834609144f84521892e1952270c9390fe500e65ad87ff1052279c3b08039129a07843748a6282fb05f45b3805516ad137e2448b65091625744fc449b93260f6e05b8a7d04c50f362ab8b7515d22b9a1d9c093084906ce5af85d5108905f655f8b5703662da45af85d5019206cc5b4817d018a045c14d8295051609f41a4c5e516b60bb401d8b5f0efa1ecc52989f712761f045b1889f03fe022c1ef84310e650bb6498834485730ae43858520850703744f74277895e0c4c1a44203862a0e0a0ffca270f821964045810d059106ce0be82950516030c10183cd0316126c0d981ff0bbe137c35e41ff81860a2c14a817d04060f340c58747093606cc5ac80e311922d7c3be8abf106a18a43cc85ff0a8a014c3d48b6313e2149433c893713f2210c141827704662d5c02a86bd1606155c43b87df05da14641d9891e83672d644648b5f0e8e2afc3be8a490366163c1ed41b38c5217fc40e852503661e2c46381ff0db1126e42285df0b1e0f6e4e38b5c879b2afc0be8117052a0a2c1e688db07b6137c270884487b71aec2ef80a701a2046408988d316c50f361e6805516ad0f365b1877d157e287c33c817d0a722d6407188c9079a0a6c061827d16ae0324062849b0a3217941ed8aa113022a1c5ad84331602227c43082e500b50f6e54d89371272210c29987a516ca0f6c00f872287b72d6446483db160222b45ae449b96b2038c464877d0f662ac44e28937154214cc51643db85ca08041ef8560879b14345138ab0840703345ab41b3934e0b5c54d8a2b125d05f65ab817d0efa06cc2c98a1f0e4a2afc24d829b018609f405f8b591192038c5ae8b5b10162bc44fb803b020210cc0ef88ad09ea1ba4101892705ba2c04232878716ca0c5424480e116c506ce0be85930efa0a7c14d82950516030c13e8b690b560dbc2f983db07922f6c1f08b65143e0f3408389f9126e24e42458b6316ae02fc2f38b5905c6269c4b68a5316ba2b2418281b3013e0204318496d957e289c07087c116b610cc18a816d16ba13d44d5878a8e4b01545ab467992760d3c547459396ce01545ab449b94d61d0429c436f88d22d7a0becaf516c6005c5b1867912da2d7a00bcb5d022e0a7c14d82950516030c13e8b6506de041c49b893915921e944d78b6716ae0324062801709362d7a00bc4ab134e0c1434e809f16be1c94318825f030605f416484310cc6005c4768ab3062a164c4708998935f01545ab496d853e0c045ad85030f6519e65ae89af16c60a7c14a893b126e24e45af83010ac61df45ad839b053e140c5af830116ba2b2414a856315e20a6c061827d0a4a1fcc4b688d107922c3c3b88a53154219e45ac88c916ae28b40708315133128b6516820316032d643c585210bb519e614a867901a126be57a80c3135e2d944988106935f2d7c57a8b63053e0a542b189af16012206453888096030a7c06182950ac60c043428973068e287a2b1cb6908d22f6c2b14af5819a2d5a3b8c3290ee12bb62ef85d50d552b865af80930c622d742ef85d5138d2b3e18a8384822f2d745ab80cd017e2d6450980c315c227cc49c8937159e2d9c0648b5f022e0a7c14a8ac90c9e2bb45ab80cd159e2d9c05f8b591426030c57089f3126e24e4564864f0cea2d7c08b829f052a17542b14aed96ca1184171866295c32d7c08b829f052a25a41f240e19302289c070483b9546122441d834b16c52b3e02a8b569487011c108820a83cb00e410881e0816f02cc05b81e48d471a8c5b44a398f0e28f4513876293ef289c29d8a96933328f451b86e90f810386070883a92d72da42e88562920f0d1c56d453d875614f241dca2713020dfa3efcab9153a2a5a0fecb631d4e04240fe411796ba045c405880710122da43ef883b097e12f42f38b5690772d9c4d387b2906f28f46008a38903327dc61689f48fbf045c4058b69098613042f38b56822f2d5c05f8b591192045a287c3131331045e5ab80c5019220cc3b28b67017e2d6450980c316b6045c4b589ab0d66143c5ab80cd019203140618b5b017e20cc3b2877d114a2d9c5ac8a130b9a27e44f9848b127600ec3ef883b106e28dc51d831510311f7e4d984ab134d045e5ab80cd019203143ef88330eca2d9c061829b017e1df456d803b16b2284c13e8a43144e1f0404581170bce0434567837f12a6241a521cb57019203143ef88330eca2d9c3be8adb15222a5c4d389770e52290c3108ace95b724c45518a90959f2d945ab80c5053609f4244803b14a6289c3e0808b022e179c086837e9033289c1bf47df8bca2da43ef8969103127fe1ef89fe8477370c11d49ff86260e1a419c83316d125be24b89fe822f045c01382c8924b2b940f1441796ca12bc20b47b38efa2afc547442192de1eca0a5c17d084103e60a5808301f1223e194893c910322f419d4537862a28f227cc92509f213fc447424b9b3a366c6f78df10496220429b4acb8a76) (ReplayFast.packedGroup 6 0x2d7a119c8150c6908065ab80cd004e2d9c03680bf16b2009414d827d053e030c5ad82c315de25741a7823310a623a44bf85030a7600ec37480b10a6211940468201062a0b9410b8a090b850b0e5b28233804e2d9c2058b5b004e2d9c0368b57017e2d640628025053609f414f8723069e122447485030a7600ec172837f0dd2080418a878908c501b65ab802716ce005c05f8b59141e28540618a530f6627145508a9d13ca24dc119806d0a660f344538b5c8467009c5b38a530f6624ec14d83a5086609f43e08017017e2d64064802509420a54145829f16d216ac11981ef10f20dbc2bc842f0c6108ce2d585f30dd22d9c55f84f516be158c3318b6505c60204232827716ba21d41614025804e2d9c0128b6916ae045c5af85d505360a5413e828b019203141a440399e1a3c3c3ff882b11c2000c01c41e5967a257c4ad89068297052c5af411996be024c39f825e809f175402740d196be024c071825e809f0f244f74025804a009c5b3829b052a09f41458435076a2d7c01280170942045c14a828b03ca2d94577881712ba2bb42d180d100c20e7c00e8003022e0a2c14a83b503ca2d9440b80d107be25745778025004e2d9c14d827d16b6018418a810d062e0c64264823317aa141c382804f042e0462119cb67098e0e94119443587b6141c1d2439f873e0b62119c08b009d079611980251392009c5b381e505062d6a0f2c117076a08cc0128027002e12845b38b5b03ca2d9c49d85170f6507960f2850707490a0e565877d074a19e406e41e596be12bc0f28b5d048a19d44f58282876b202c5ae4233804a272428c83b483cb168c35241198dd210d205bc1e516b5009601280c516ad00960128113016e179c5ab40d196be024c2c785a30df902de05b808b014a0094191829b052a09f41458ae10a1a126a05bc08b014a0094191802705360a5413e828b16ce0e941318ae1009e02dc16c4025804a177c2c789c716b9009608b8295004a2d7c42288a1014a04640684025804a2d64061810110162d72036c1010f6627144604025802e1284012802716ce045c14d829504fa0a2c44384ed087e009c14d829504fa005c145811700da12840128b670bca1122036c117002e128421f8439013e22144458b59141e009c5b3827d018613c44f2806d002e27940138b67069e1eca036c71f00a61a2c11987b316ce01b45ae89c7115a2d5c3918a3f0aad13c633a8b5c89db2d9440b8b5706932afc1a4444988861ecc1d2893b00860f6c257443f93d6168c33a8b5c804f01545ab4025804e0092214c93b144e144c302440f8ef22132161cb5d10120b0a205c77d143d0efe4878adc875315dc1df42f19a062d645ab813f07510ad615a85f70a820bc2202c3c9059213b435b43ed8e6a3a9c75943e7944e227a1dec2c9086223721dcc49f01360ca449f413795b20ef2048c137012204d21d2cabf0efa225a002c00512190e7e08f812708850e56189876086e32a4454d84b710cd0d065b2811d0d7d0cfe4548b5e834306840d281af103e0f9a174cb570076122442d805a84ef269c3d9426f96ca15cc5048a70848b2bc457642418046007413b4227847201920fecb730a2a29b427d8b66831b0b041678b7282d3272436e400f96ce156c0074165934e2d8c17183d50591032e19280ca82c32da42e783c90261054e46188d916e90426498891080d701ac5b3833116c503865b483c910b9025e55180e080d7370c5ae8b6915b22d5c05f8d0116b22d9c06280c90eca381c5af8ddb0ce637346f18b6309aa01ac0d1890c80d7370c5b483c916d209145af8a1b16ce2d5c06280c90eca17440c384e902c205f43018241051209840c685f7017e03340618631013e3c845ac829911ae01ac7038abb1ba233c456c8d01072a19cc10e8b35139a002c39583b902121cdc6ed88150c6a0ba42a281530c1a3e440b48f711f7a14247af8227012e17cc20789530816041c2ba89f91276260c434833e812f3b942b381fd060e0d04291848907be3bb47838979089e10dc214874d1312199c175809709e20592113cf5f1f223c847038ef90a72113c2788af71d3a213c0c9899104de089c7728b33081e102c083893b126221a21a0c93112210cfe424878685d32da43b2817d0c1a3e4430185f70ba23ef47038a131df207f422783c910ba064c4168539080a13c47728af7132209ba122cb5716ce2da406280c90eca0fb42f3892916c5068e56c867316ae37e41b687f915ca078c1d4417d96d208e44b540e380d601e421f4025804a0e72065cb63074a0e7c4e48678802f038c3be829b018609f45ab80cd00aa2d9c50f8a53138a2d8c3e080170116179c08680e11076122c5b289f903a612ac5ae401781c62d5c02a8b67019a05f43d9824504fa0a6c529877d16c6287c4e280bf16b2032c14f8295018616ac0d185f316ca0ba417182d703a6005c4fc848b12d90ba614a829f01962d5c064866316bd038e0658b6901c6130426185e716ad091e6cd8d9d0fe21fdc5ba40e381c603345ab40e396ae0a7c07181a316ca1df45b38a1f0186041c5b189a5052a032c2d585f3150e1fb449d829b04fa02fc5ac820105ca091a126cb67157e187a123cb5b11d225fc29d86e901620dc451a420191922afc3be8b5b12fe14ec3de84f50a62081416e41a3852a0a7c065856316bd038e02a8b568197))))) (q (q (q (ReplayFast.packedGroup 6 0x3a6c22a439780a60e5a21dc43b17b611022c3cb5f07be151442b44ef957a2c6c35342b78bee0ada203cb6709d62f8427743cb87962b02010c407144200841b945858eea2da22bcc66d16c515de13c8d768aeb0cc42ec849f0b4d10966c48424860f0c1c2b9cea71d5d158626c876514a1157637089e88aaf00c416442f596b2026c17a433d96b2012c19e438390ae0e0a2a2c0930b9209c412f42eb82920baa0e6c1cd005914ce5b183ad09220e9a297c8ab047213345ae43cf941211fc2d64279879e2ca413c8a23026d10fe6e1843f1bb6288202ec05d0a351486594884705f9147632985570d55145e5b1834d0a41145624489fe8a270844106896e88af12e41958822816325fc05888e888a31d842288457143914365b28afd0d710e5e02887d2831f173c198818e854f27041538396851708f41454507862a1aba26fc28f043905f65b4860d02f913562a8867e894709b428a42fd85fa2ca413c8a2303a910962768d9104f235dc0ea41cb884a0a3c395821d039507fe55181fe860f3b2c18344879d9618720c9cecb03251206764861c87db27341f64479939a3ad21e8c3d107d911561e88eb486f337ec1bc443f9bf6243221cc8831ba5002e441800a851f0a3c6e94425851e002a203ca4f0c690fee5278dce879f2b6430a43c795b21c7217ec2fd0c2900d60d480348477195c11d43b390aa2d8a00ac0150871009e0138b68833306641fd436d835e206a1abc5d509450bde21f8b6685e32d7c04d842c804b1b6c01242b992d20eca15ac9c716d10a4e23f84de84fb2be447e427591562252018c351006109064b4842483db256434b41a395522da208dc48705690446191824081a30a4c15c40c18182005c5b140c181822d6c06c8b69098e3a4c5af82390e5a18343be893115462a42060cb6304ea03045af8d0115b21c7414786731ba60f1c6ed821d080e068c6f18dc31b9903065af80d916d22d6c13a81ed056600ec00b84c71d261c2406081110cca2cf41da80d082232d9453c81030222046c13e89310efa20644a28a9084fb08e402785d5015909d656c871d051e19cc1e382f109aa0db420341ed95b21c741478673078e1b8417884d506da101a060c1430566183c0f681b101810926501852e846f2d8c1a6827c81b32d8c2638e930212036468082fd0e3a0a3c3398dd3078e2d6c159803b049212240db853b0bea227c11b80171c0e0bdc59a821c8493131c749893101b22d645b2895d140a16b45ad847f16ca2814498895d019e00ec15987e30bb908de1a78b5b0a761574100c06f00ae112413a406d856601b20e5cb3505ed04564988a9081b3036456c867281b303647038d7711360a3c1e38dd305ee2cd410e40d996be131c74980d91a0604fc08a41bb893e143208acd7711360a3c17e8673078e2d6c678824906da135420340d98402072c5ad82b3017e115408a811b08fe00ec0dd877d0d062d9c5b18b37069a14741ba83ab116a0a740d880d883972d941008b5b03961c2432041cb96c60d345ad8b37056602fc22a8115023611fc01d877d0d062d9c28e837507562ab414e81b1067208da0ddc1bb0c22072c1ab83cf08f108065ad82b3007602fc100848b140a30944a280fd16ca046c08a860516c6141c5ad420192461b845ad82b3007602fc2c28b63093e144c37082010d3a1202289c77710a62d94081811512621f845628b670d06141e0db853b069e262c4d644ed85fa1c7226acdd31b9e15aa263cd7711360a3c0058dc31ba21cac393821d15b219ca1e3c00b1ba61caa110c3c70ee1087e549821f04422cea251c5df0d5510e63b2876c86bf126425189fc800300043708b5882f32a8c4e9400196c600040bc896911a22d720bcc00116ae05e44058b5c82f303444f583c915ce2d945798b5c80032d5c28384ed09aa131c37080c30dce2d645af8b1516c6000404d85df02f20d7c58a8b5f0c2e2d6404d83c90fd10d7e47c8b6482f30d7c58a83e30b462d7c5b18b590136177c21c8517112605e45ad443987922d941f185a316c60d3c3068ad70a250d7e21c82fb125d05e604d879b02f20d7a28bc323024e10ea289cb5b05761d42286cb5f16b2026c166833f0dc5141e3708b59093e2d8a278c8a710fa1b22276cb5f0471135626386e504ed131e3c2839b16b90d7e412835e894b25dc3948a4914750f964ae83e489372d6405f82cd09f9118e5ac80bf0c2d11265ad83130a760d4a21fc5cf0bf110d6042807f15562d721e6caf70b0e297449243bd9b36367452687f501c90ed649989eb16d1065e0cb8ea70cd10e7e5af823886df12ac13b42bd891e0af44c3435f893e0ef21a4cb6706561352019c2c9006606f2196c01709390c663888b588587223c5b142a5956e2a7c54d429b9d4e2d8c3368738852b1be437d87d285172d7c2e885ea81a302fc5af82cd047221ac04d85d5093e0c8c05680d105b204d609c8045026901362f3802f85920d7c017804c84fb2d8c24b832c840325cc41086d90dea27e2036c1b70549009e3b584a4804b25cc34c401796ba08045b48025053e2d7c23483e116ae032414a866307ca02fc5ac88c905862d945ad85ab0be601b400b8a0f142a03140138b67053609f41458abf069e1d44474897f134a0234374808109ea0c5423288750f0e28d45338877114e0ae436242c3852a0a7c01282010ac6) (q (ReplayFast.packedGroup 6 0x1f7c13b8809060a1a74159809f0ec6218c37484a107d6088c2458a01012e0c54444869e805f2d8c5af8b5b001e1a0c5b385d1005d04b60288b5f05b62d9c0d38b5f031204b20d3c97d034d070e5ad803b16c61df400786830912070c50988c9056606a408b823d0b1e216c1d28154847b2d7c11c82cb03522d9c0c485d10ab6146c01783d9013e180428f87d10c6a19e401141c389122d6c01d8b630efa2d7c007868316b20b6c02881ab047e143c0d3883d0b1e0e9404b83110b7e0acc0aa811709f9008e0118514834f2d7c5b381ad031217442ad81a7047a18d20d6cb670eca0d241644171801e1a0c0b88b67096e2d8c1808b5e82e32d7c007861516d21834007861516d22d8c5ad81ad0c5100be5af823916ce0624165855b035201440a1848312fa18d2007c00f049205c425b8b69101613345b28b5b16ae015425c84bb16be01ec0178b6282e305c45b2864104fe2d5a0b8c29716b6092400781c30c822d5c1598b5f00f6122429d897f007623a40588769011605bc1aa81710992131448e895501060f7c5b142978492003c14b85a50982130c3068b5b16ae179c3968b5e852f09240078b690982130c5ab85e716be08e45f1872d16b509fe124800f0982130c2f38b5f04722f8c3968b5a84fb08842ab42498492003c5ad850316c5092614b828d04fe003c0e1824916b614ec1ed860d053e19045b28b57091200ec42d85c316c509261248b5f06022d8a124c00f15162d5c308860d16d219d44b88973056a2c3c5af827d16c6167c5b4834704910a960c183ca84930cec4058931068e0924152851c856f116c48a42678b0e0e0211bcf811f06200428281e281c7038c2e2405395fa1fb43c587928067099c1ef400f96c6014c5b48b5f00662d94007877d16c62d6c0d4803316ca08da007cb670602003c25e85dd16ad079677c83b480672d7c5ad8b6300a62da400b82cb047200cc5ad81a916be014c5b4823905962d8c2ea8b570c5207941f083e30b2a155c3b3818302961b3c1ec83df085610bc4e5893b0f6507965af805316d208e416585d516c61ccc5ad8b5705662d7c0298b690f1a136c0f281a916c6005c37082b70942144c49d893909560e940e98573105d00ce5b38301001e1b5425e80328ae7122c4fc42b796c6014c5b48b5716be2d6c0d486290c060b2c00b8239056e17541d28b5b056606a41658a95016e0f6c2b945c5842215ca0f2c6e103ca1e345ab40e38126038c3ce457388a2182a289c4a1092e041a26dcb6316be167c5ab44878b22101a1dac7031e0a15cc243439d897e05ea0e2c1c50bd50d5e15987c0864f024c22688ec80a7014c5ad41ef885e272a029c1a90efa014c5b181ef046f2d5c56d8489056619da029c1ef16c62d7c5b385d916ae167c02986e1059608dc5b3800f07aa177211bc675057206a44058af102be2d9c0c4855b0bb20cc427582b30ab60624521803b0bb2167c2c888c913de0b642508799064d011e1ef804705b107be5ab81ef16ca2d7c320878c83df08dc5b28b6316be0e7437081ef0942202c57985a7161e1df419d84a5153a19ea0f7cb57076a2d7c11b8b65007619044058af306ae0e9415981a9073e0b2c0f081f703de07e44c58634876b08dc49d87b2873b167c5ab423796ca2d5c5af8b63060219042cc85a50ca5057e1da8916822b378c1fd866514b1031e380860680a72d6c5ab82b316ae2d6c01d811508fe014c3be85c50ede1a145b28237034e136c0638b63092e0ca41ce89c902be1a041c542378d0a2d9411b81150efa2d7c5ab8b5b0076202c5788aed16c6144c0f08a2715611a16320811516ae2d6c5af878c8caf2d945ad803b1145114e352845308a108de5b3811500a608da26dcb5708fe0c44063423796c6156c11b44a592ba1a144fc41158d2e04544b889730d150cee40588808493283c12441158cae1df434b8b5b022a1a9c32b877d11a22c0c34b8a190dc2202c252833b114e20f43ef84db10ed1a9e0d48b5716ca12245b18b5b056619de1d2858f002e20ba252c8d116062bc450c86e110161bdc45e86770ca22a74252411594321b8440581148caf1a5c32b897112e61a2a32bc65716c62d7c18085990ce91a5e5b18b570b3e2d7a342caf30b4e2c0c24c411592621a1408a877b141e1bdc553898f114e0cea349cb6716d21a4c3bf85df0245195e5af8b5716c6167c32b8b690cea25c44b9868b8f9219c444c468396d2202c419467f96ca3b942278aea8caf195c5af82388cef1b8437b86ef020e1b344d3427d941609f2339c3c9095e23b207cc0f916ad06ae0d5802a8cd322b455086ac8ccf2d8c250885f0e3d195e32b8b5a8ccb28a40f1466399e204dc5ab8a210799195e5af8b5716c6194e00b872c8b6b171c2da463587b219da314c2cb0566005c11c82ac84d309a417c456d8ada10fa290cd910a41187e11c81170e5901d66ed80748bd717ac57b461d848a0ae230ac80b0c9d17e652c85f88bff2bec24345f99bb6378c2f583788b270fdc2c943079d360c1a03aca5900e911e652c856c88cf119c3f5430788f20c1a2f5cdc31441177603d85568b8b0d345b145ab847202b2236c9c90a9e11b22d3c95d15cd164e336817e80eb378c21f400180021a42033c07500cd11b63be8a8e80d324ec245846d13e9011e108804700d1163e55f867888ab17142db81308883) (ReplayFast.packedGroup 6 0x8340fc81f70b0e247a071c7211279037e7908b630cda3a4c2918e9b09021d244b38755052e0d9c13f863b1f1207cc4c4819503ca3bb44a98ee3130627e205bc02f16b60acc1138b5e8167013c023802f16b60acc0d4836d00762d7c16582390f961e3411384b10c0617dc2ca80c3020e12845098b6301be07842a1860480fb130426182d4809f011c0178b5b056606a40598bc10c0617dc027893b126224e45b1803b00622bf45af82cb0baa12c409880e3141201f405b820d041e2d8c498893b0ece075c13340b78862179c108820d0426083c19487d9065e116c04984450922070c50e407d808e00bc05986030bee013c49d893912622d8c57e8b5f16b606a415982cb096204c40718a09006200ec0638315016e01841c3886907560e4c03e820b030610c2098c5d516b600ec15981a912a625840e982e30bce1f6418f8315018e083c109820d04220adc3b040e3805e02cc3078b5b03520acc5af82cb0962030c2ea804f12762d8c018803b0bee180c5e0836d13f2128450980e3144e0d5c44f815b0866037c21880810b0e07bc31840e396be0b2c027893b016624c45b1804715fa00c45ad803b0bee180c5e081a9016e083c10680df08621d9c37481d7146a161c10140df84220834109820f08a502de5af85d50596013c49d80b316c6011c57e803116b600ec5e082b30352079c063831500c2135c32a807d086205ac04083a880fb2d6c01780b300762d8c0238afd03520acc063831503ce2d7c16584b10baa2f043ec85e702d602041d440638076215c1c183870a7e28c2027c02f01661834023860f0bee180c5e08b5b056606a41b680df16be0b2c25880c3020e12845098b63030a0834027859d01c5013e01780b30c1e3c847af836d008e2d6c0d482b316be0b2c25880c3020e284c77c860d15fa02dc5b1807d026206147538e93098e19b439c820d094208440278ee30ace33c45038a09141e285401d85bb1f220f046bb82d31a020bf414782151c0e18141ab8a9d012e1ba418a855f14721924536817106ee018c2b58f6f1b860ed20c2cb5b00760acc0d481e10a861812098c5ad12b6257c4a040df8baa2d7a03ecb5b007602cc306804715fa183c5e082b303520db4502854b05da24042d686e90e522724063895b12be1d8c1ad8b6306d20dd4250865507420b0c3b081eb00fa1e5c2ab40b796c60c045af40b3805e2d6c159822716bd011e0178b5b056606a45b283c904f224ec05b81310c0617dc2be893116c600ec24486570a7a26142a1853f0ec2079c374808b030a0a242f3810d01be0d040598046830b2d9424483c90562047420c862d037904c60178b5b0566089c5af40b796ca0f24017827912762d6c15981a905d624c45b1803b091206ac29e80b715e215fc32b89850a861d840c281e70c0e179c0b5831501be011a05bcb65079209e449d82eb12622d8c5ad81ab0912180c5e081a903360be42f381310be62d7c3b386e902d602dc51a8315070e21a41ef84af07b904c65b283c9026217545af42f9805e2d6c2cb82cb16bd0bae0178b5b0566089c5af427984f20bac5b28b5b07920acc0d4860d0afe195c513860485d700bc5ad82b3044e2d7a13cc27916ca2d6c1e481a905660bac306857d0cae289c30242eb805e2d6c159822716bd09e65b2819b16b60f240d482f9018a10bc3068bc10c062d7c2ea813116c609e43b3816b0c0a02de5b2848916b600ec08d83c9056606a45138097016e10cc0ad83fd081a29ec42b82eb154910be0178b5b0566089c5af42f9805e2d6c2cb82cb16bd02ce05982f8885701f416c42d58bce19120c2cb5b16ca0f240d482b30cae14fc01d811b0562165c16a8341023a0c540c2860688332d94244811d00fe106c20c83150ae1039e77c80e687f71b6c52042eb89220baa1edc5f70b7216ba1e5c02511cd0c3e18782dc8783226c2768d7505a634021dfc315071109b67c8863a806709b401943b58ada2cd4073ce93060e039a1d4c2d907b107d636f870681cb03941d481f486df3d7c1dd414f9666053c48c436d96c6167c5af40e78a46039a1b2c27f06cd039e77682d71e02259c16d80e686ab3c042bc899681cf1d544c480e6860b3d8c182434987823dea1a3c9030ead0c164818f7a85b73c1c78d42d79e0a1d2a15acf051e35002e005872a854f3eec3ae429f9f761d3a14bcfbd0eb90a2e7de871a84ff3ef43a7427d810a1a3213cc4d904f909a61df82d6849326f41534035806a2d6a11ec5ab16bd066e1e48454802b0f8400a419983360662110c1a506d907361b281cc838715145af41c188ae2d9a0d6c28b16bd0096409802483570d2c1104031801a00c20d3c59316c505c613c83fa828f051c134412d9b86198a047c311012d00be5ad802f001e1a0c5af878c80bb159c3a44051881a1422017c02f021200bc2058b5b005e003c5af805112462da402e405196b62d8c5ac8825025a2d7c5ac82db16c601445ad8b67031215440078b6910162bc44b4869309aa023c24f886280bb183430f402f801e05c43418b6316b600bc37086e516b206ac1b7812c805f05c45ad803b16c62d7c007868303862d944a9802f14261bac20981070566045c1658239134e122c49d80fb05c612ac0e081ad00ba2d9a017c17103862d943348afd16b600ec5b1877d16be003c5ac82db00a200bc41e84ab074a))) (q (q (ReplayFast.packedGroup 6 0x10fa16bc9971d4e200a16acf5f0485084e4c4821284472844111418983122d92109c62f0425018e166806284c33d7c2278ef901e6259c2ff826085873c040f9888d03fd098608f82c284870d1c1828242806700cc1304267911a099a169c7cf05971d54158c98905610b0e4c482b79ebe16ec1a382b183e6090e0fc820304fe0d9a0ffcf5f0b76090a018c0311ebe16ec01781fe854f07ac34383071e1a3c3c3ff846700e908564b8897313da25020ffc20303fe0852152c18d0c61035606a899683af075c5308192808f07cc1a38046852f091c4eb82c4808f07dc1018046851f0eec106829e8517003c4014265877608320a2c14504c905362ac814c801f0ddc2bb80750476381c0078d888223024c22f88f281b7036c3f5835902210536167814c84f32944218427596c615241d783a684db0f1c2bb828f043a376c1bb80e30bf2092c22c426783e6090e1dd8f85041509064e089bd125a26ea105c759041a082a113c44f03ad08560f78f8503fa0d9a105c1fd03de0d9a0f2cf71089e07947af862f04150846033821084272d3c3ac81f906ce09fc1b7820c803707ac4b3801a842326241088366803f09fc0ca89050405006e780821305b6006c00f89891666082e0f983470416080c1b242139e020b6c4c481f30eb207e41b3827f040608344008b0d077508460f9820304fd083e21284ed0a4108367c5826c84173e2414542039f1209b20ffcf630dfd07f67c889d083f33e4414b41f79f220a9a0f7cf910c85064e0c982d683d7159c16b40f381e61d120f2c0f30e91075e0c9874882e305c42b541c194b215aa0cbc1971ddd06f657d8eee82ab21b40aa408381062da203ecbe300f9052e306814a83370f6c5b44009942e002200ac19b16d100460088014833311340cc41a995d22c14573419d96ca2bf43e6419196ce03d4103414b896e052a0c4c8f90a19061625b875a83072da45748b050d2905ae19582c882b726340a54155919e1ae20a5c34f0eb5051e0c084eb0c3604ce27f818c80c7018c5ac41318a0e0b2208fcef9089e1f3a089cef90cfd043622f865c81cf2da4578861d0d21038e0b88de281ab01d440140c78ef20e6a05bc24b15ed029e2db85b481071d944b540718de21592033c44f032901964658b6280c7035419e403980ae077201ac7f50fa900c67b28348805f0d1c3ac85bb1ee1008e01c8b6916b62d7c011803116c6126c01a8b63006200e45b48af1005e2d7c1658b5b056606a4571887b06c6090c35582350bbe024c3a9403592ba210429786370b5a024c2ef848b00ce1e74038859a8063008c01c8b69005e2d7c5ad82b3035225743d288410a5e2b8c428806516c62b44067848b007600c41a7851102a900c65ad803916d2008c3d28ae3056606a4428803b10822574067848b16be2d8c1658275020e18145138097113e00d454a811f03ee07e4333402380722da4578802f16be0b2c5ad82b316ca2d8c0118093014e018c5b38031010609042ef85d70b9212a403285fb0a5a037c059c03b0265020e01c8b6915e22d7c1658b63016e008c0498b6516b60acc0d485850d2a22ac42885df0c6203241528326806300e45b48af116be00bc1658b63004602cc5b28083003e0064226807b16b60acc018848912aa155c11a818300ca0f640e185df0bae1a544f58417032216f430983430c31018e0498b690bb2018c15c858480472d7c5b2807b16c62d6c15980390046031c39180df957e2da45788aa3143e103c3c085250fe6204c519839111ee2da449a8af1148e1a52063c02316be2d9403d8b6300722da457880310912031c49c89371466138417182c90622025c4a540c796c62d942448b5b0c0a289c04b83951529013621c821c80472d7c5b2807b16c62d6c5b383010312176401181c10099008e5ad81a916c62d7c5b381890596156c52185d9066213ac4248b6500722da457882b3004624c448840238076122451c8315012e28ec37485910ec60b642148022816f00e45b48af116be0b2c5ad82b30352090c409880f15c6214413a89a7017e1e3a059cb65010600e45b48af1005e2d7c1658b5b056606a4571887b08fa090c2c286ab13d6177c049844d014a10f407688310469029e1078146809b12ec02640a596ca020c226841a80c722ac325400996220022027cb6912d21a8a023c29f06cd00e6059893b009e011c6bb802f16b60b4c68082fd056606a410a836d1c0e2bf45b18031016e2f0430185f716be0b2c25880c50eca2d9c01c8075026235dc5ad803b056606a454a894d018e150c37488ff147629ac1848cf106ed00e6059802f16b606a44988b630cda3a9c74984c70e72381c6bb82d31a020bf41e084df166a2b34079804f00620acc5af82cb096203143b28b670b763dbc05b860d1f2216642c48bc101ee3c847af893b014a02cc0178b5b035224c45b1866d1d4e3a4c26387391c0e35dc1698d0105fa0f0426f8b35159a03cc027803105662d7c16584b1018a1d945b385bb1ede030c05b860d1f2216542cc857d0b1217dc3018bc101ee00ec0238afd1ebe24ec1b6810d022600e41078213041a084410f80630b0e038c0ce81c303fe037c16c8451106e174c0fe40398b762d8c7af894d018e052c01c80df127a0ec407140a58aae029404580a707b225343b083ab00460c8c4e58ee3086e039a098cb63041e) (ReplayFast.packedGroup 6 0x36246bb8d0103aa10945098abf05da3a4c4e28f5f0b7608e47038f210f061de43d882a11256031406180c905a2252404184ef0d660c647b786890f461eec6788d9d03b601d45338a6501a2200c00586511dc9022e41e89f70cf2025c1148311075e0eb4126818d0b6e171c2d885af07ae023c3e0808b1685066e5ad82b3047202fc166823f0556023c5b1412d96b6381c0118d89003e069c5b38b5f16c615d4680820f084a087459a84ed03962da41e48303029a0f542ea83270cda3d7c0358f71001a06ec11c819b00f6113c77c8ddb1e4205cc06d82c1123235dc0ea807507da3a9c1fb80f312ce1d540fc836704fe080c0f98989023e17fc09689b6839b26240f2404193922d9c19884f301ea0edc1ac82d909b20b24020891a834f008c006801f03762da45af8239079217540cd844f1df2376c7038f211b122afc7af85bb16b635dc0d5889b1a02109410781d5043a072c59a8b630cda0c9c0d3814d0606036c17680751d260fb42208ea701e6200c4b385ff023e262416a833d037a0abc6e18662834f2da400f8b630cda381c0118d89001a2d6c0d58d01041e109410e8b351aee226c0e581d5157e376c1768e9307a23a9c56681a7000a370c3df41bb96d22d7c2ea83c9047206ec5b1408f8912250c047884a834f3c845b38f6f05da3a4c130407d913e10cc02b88fa808b0acc01d841f0c8d007e5ad8023003e15dc6ed8e071b1235dc09b80051b861efa015cef91e42346468b823702a21c543aa89e700f9007e5ad8b65039a19ac6ed8ee3001a381c79080231b12007c5098423078e15dc17c8e93043a072c59a83ed060e01745b18ea70cda200c4cb8195131218bc7af802b1ebe008c0068b6516c6284c2118cf10cd62da47718e071e422afc2dd8865056e35dc1218f6f111a1bc4157804519e2284c01d82b312a62d7c11c8e0700461e0c3bc82f3104e0f0c35989f309162a1415880bf1a02370c05b40458cf2011405f8d011b8602da022c0231aee33c45b48e07008a2d7c2e88b6304720b340a181b30136127c19f82f1030e139c09a843105760192022cd011b8602da015cf710056084c7c08f83077a223453b88ef0de211ec1578af71aee04dc6e18a20803f0acc5b281cd0cd62bf45af8ee3001a381c5b48f21004636245ac8d03017e0b342768425041e12c410e81cb0f062cd41f68b631d4e19b424d81a700ba3d7c4b3801f16be2d8c24d866d1d4e2d641668b6904722afc2dd83410cf23a4c401899700563dbc2e881b30256127c19f84e7008a0eca00fcf71003d0aee03c8a5a85630aac07e82d1059a1a3c387881d00a507360e68b5a849b0a840d887b4839b3d7c703802316d200340d58d0109da10940e58d89041e087459a83ed039a3b8c7908d7716c63a9c33681a7049a3d7c7908ef91dc6381c0118b69001a06ac68084ed084a072c6c4820f043a2cd41f68ea7034e07ac4b38b630cda35dc0ea8ddb16ca16ec1a08e931006265c78082db1312090c44688eb1e1a3c3c3ff88290dda27543f5847b055e2bdc6e18a20849b3dc400d899719e226dc6e180b6839b2da45ac8b5b035702fc5b1817596be175411c82cd01360cfc24f80a304be04d41f18014816f376c0108b5f1b1202dc1e6415d96b22d7c2ea823900c610c40dd40a1900602820a4cb650c9a03f4245819c82432d944a98937129e23e44cf826e81af1b4c1268a2b04dd033e5518604814702fc16683b902e502864cb802a80fb1f3c158402b9e4201740ca802a803f2d943358ee31e42127c17a807d16663a4c3aa880303f2265c00f836680fb2d944a9815d1336108a00dcef91dc6006c5b2402b92ce0b2a006cb690c1a003426084c30bce2d7c0368b5a802b0484319400d801a2da43068b5f0472158a006c00d16d218345b2895316c60d3c5ad82b30a7606dc47485310dd20aec18a8b5f0e1201b45ac80c314262bf451a8a87020d00360068b69079218342348b5e801b2d8c1a7800d16d218345b28b5b056600ec29d81b7016221bc29886e916be08e42ea846907ca01b423783e10576030c2f38315010228d454380cf0a26122c38285c3071a024c10c80790875003619b8b63001a2d6c5b4814b16ce18345af8239068500365ad853b007621bc0db82b301622d942448b690c1a0f2400a84c1098601f40b785e7168600ac00681cd02ea01b42c0858d014626140508672802b0d3c5ad853b036e00ec4898b6902360acc244860d0a62151c0d580150aa617c406b8857023a2dcc1c4849110e2052402b8448805700ac202433792022bf45ad803b0a7621bc3748aa3146906ee5ac80bf03762d62133cee3060e200c7718355056908464c486f104cd002e6c481d5084a083c0b88b35001614d41e88441060e089c4b3875503f20cdc1084343943e1de43c087b1125602fc061892116b10d0655f82ec846728cc45c4171838205c451487fb03c5073e0c382c882fb2da425b817c81c7038c6bb40219b12075411981cf0041045608a87fb11bd0986401826086070cc429c40ef96b2018c05f82cd139e0ee4253830301de1cf219ecef9089e25d219bc579132d0bf6578875f1341045668082fd022a2d62197cb6912ba18f20cfcb69033e204c3f94329961e0cda191cb6915e2031c18fcb6914661fca180cb63008a132a005c43900150be62bb8438841f083c21c42eb88f2)) (q (ReplayFast.packedGroup 6 0x120c3b282c901a60f7c32c8381062a0c3424582fe814324dc49c8ac912623a4c7538b650cd63b8c6c484d3134e33c40f6826d06e604a411d8307014101ae5af805916d2007c5b18b5901360b342e88239031e0cc4031849f0eca289443f846311e2061c0a2406796b22d7c5b4870916b50166011800b0efa2d9455f805900d6045c4a98223016e1b84033841314261bac60a88a7115a122c0838a9704ee2d6c2f7893b144e1d1c259803b010a15ec41c824902a902de00584ab16be2d64166800b16ca1df402c806b16c6126c08b8abf16d2007c2e88239151e19e44d386cd013e04bc11e825902720192035c05900462afc00f800b0efa2d945b480b70dc227145ad806b097a2a3c4fb893715fa12ac56481d304ee0b8434c894301a101ae011800b00b202dc55f89c516b61b843be8b5f16ca2bf425589f703a609dc404869901a206c403540d196b600ec15988c9157e1df40ef84330dd213d423282dd0f7a0cca05bc05916d22d7c005809d96b202745b14059803e2da4306858b16c606145ad401f8046002c3be8b6516ce2afc5ad82b3007627dc05b8a8f003e271449d893716c62d6456480170dc2232445280d112a6104c50984610916016411682210fc6123441c815481a32d9c00580b7138a2d9406884ab03a5034600580230efa02dc00f8b5911922d9c55f8a8f126e27145648cf116ca3a9c0608b630cda1ce437080170d023a4c680893b16b627dc01d82b31aee3dbc57e84ab01a2269a05bc02300161df45ad8b67157e02dc4fb803b05662d7c5b28b690982130c29385190a521c242fa85e701622d6427a840b09561b845b1807112be074c4d382df0ce21794541822b113a10aa038cb630dc201c45438939126e269c0298ac90d3101c603889f4816f2d6c01d82b300462d9c55f800b0efa2d9405b8b63002e007c5ac86e11192035c4a980670826284c37585cd182a122c08381f5152e24ec49b89a7144e0dfc02c822d04420c54246883904dd035e05b8b6700162d9406b84ab138a074a06bc023001602dc00f8b5911921b846808b6516ce3a9c0608b630cda1ce400b8b5b00760acc6bb8abf1ede1df459e8e9315fa12ac33c8a8f13ee27144d38cf1126e2b24068c6cd03e21a640aa8091084a3624107821d1ebe3be40ea8ee316ca3c842fc8acd02fe07ac00d8967132e0adc4018989001e1f3c68c8d171e1a05440ec4091858a0dcc127848b00dd01ae5b48239053a139200fc00b00462d945b38b63002e2d6c01d82b3157e1df400f895300d61b8446480670826284c37585cd182a122c0838a9704ee01bc47a893b144e1d1c25981250fb61ba459382d880d72d7c5b4800b16ca2d9c5b1801f0446254c166801716b600ec1598abf0efa08e42ea809b00d620d445d889115fa294c3ef874301ae2c24328401f96be0b34005802316d22d945b38b63002e2afc3be82390baa127c04d8835013a1b844648295072e041c048893b003d02762ea82cd16b60acc55f877d047201ac45b815d013a02043e08a52816f2d6c01d82b316ce002c5b48b5f04722d94011860d0e1214ec0db85f507ca2d64537889f0dc2162c3748b3d16c614c40468315036e183429888c916ca08e41f28abf0efa17542378465008a0b94484821680e3122c03785c280d7175404d812b106a0e5a033c6e10202284c375880703ea2522022c7bd0fae08143e140158baa08e4166849f01360cfc180825f0caa0b6400a89650121007e166849f01360cfc41a8135072e2952006c2390089002e5ad80231b122da4006801f16be002c5b3806b00e2340411c8b63011635dc0ea82b309620b045ac81091c0e083c212821d166a3a9c7498acd07aa0114301866d09da072c14d811b0076376c7908cf110b6040c08a8dc3029e001405b8803055e17fc0de8066811700ec15981b1036a0c2a028c3f100a1019e03381cc80e30b3411f817307aa2d8a005c00d16b600ec1598abf025a2da45af801f09120bb40cd8b5914262d8c04580d1025a2da4006801f16be066c5ac8a13138a2d6c01d82b309121de403880c312920c6407c801f091200345ad803b025a2da45af819b16b22d8c55f82ed138a1de44958a1300e2030c4f9893b0a7a022c14487830c06046c1598239034e007c244800d00462d6c01d812d16d22d7c0cd8b5916c62afc17689c50ef224ac5098071018627cc49d853d12920c645428ea71d26381c68084251b1235dc0ea8ddb19e2045400288030f06022c3018f5f0b763c8418a883714d629a4204859b08221034772800b1ede2da42e88b5b02360acc244807b01c2058419880c906a200b426784dd0962072416c8533058214fc0c6811d0945069e434838711660b641d680a90f3d0346547883d13ee19e404b82290622034401d82b3053206c40da83d281a3227c21983df0156030c2f382e3134e03e418c40ab85660ba2054c0ab01522532038c023001a007c5af812d1ebe3c842448b6903362d647538abf05da3a4c7038d01084a2d6c6c48d7703aa376c3bc8cf1022a0014401820f043a2cd456684c707a22d8c33685ff044e259c3c18a1300760acc2dd823901f6370c05b82af037a019c4c482d500e23b94432841105e6209c04b86b30561022e0068b69003e2d7c5b18abf05da2d6c08d803b056608e4244808b0046003400f812d16d22d7c0cd8b591d4e) (ReplayFast.packedGroup 6 0x270c13740519b12340c212804d166a19ac7908acd02fe01744b38047131226c40ca89fd132e33c45038a01100606e412380748097284c517896916ca134457988330d2a28cc420873111f227c44ce826e8057002c4b4848916c620cc57886951156203c40985df16be269c5ad82b3005600ec159800b12d20d3c29d81b710b22d645178a130b5a27c417e801a80571814513809706260c44015803b056628bc50989e913e220fc20f885b128607ec219402b96b2126c05f81430056250c03f8095015a17b2016c3f9084100ae11a8b1c804f07841a7820101f9007e5b28af302522ccc35089c3037e00dc1d883e9159d006e5ad82b30055005608b8b5b083e250c031400b96b600ec1598027003e002c00d801509122da402a8b6307aa0cc45af807b1286012c016810900c6272402f80590a7a00a2016c04b16d2005400f800b16c60f545ad8b5f00f6250c19880550b9e0f2401d82b30036232437084890aea0c9c02889c900be01641ef85e30746203427b867311da0544016810508060382028c00b004e005400f8b6316d22d6c08d85cf16be0f24193814d06060f5403d89430472015401d82b30efa12245478679126214f407d805109122d6c3be8679056627dc0e4405181061d94185828d00a2061c43488b30f3d00a65b180fd10b60f7c16c8029123d018e5b1877d151e19e449c893715920fe442d89b3126e24c40b28b2b144e072202cc181090d012e5b48015003e002c0138b6307aa2d6c5af807b1286015401d82b30efa2afc2058679074a00ae44f82e91225009e00f801502fa2d7a00fc02716ce2afc005877d002a12245ad82b300762d7c03d8b63002e102c33c808f10b60e94141801e804f2d9c5b1834f0016005c5b4860d002a2d6c159811b036e2d7c11c836b055a16dc16082cf081602ca00dc0150912002c5b48b59017e006c5b183d50efa2d7c11c82cd047e126c5ad82b30076050c4a18765059205ec0d683df11ea040c07f810b021e032a00dcb59002a12240058b6916ce2d8c3be8abf16be08fc24d801b081619e45ad83a505062604159808f003f2c7c1a9401b96c62d645af801516d208fc5b4823916b20f242ea80630e3100560058b6916ca1df400f8059004e1b845b1802b13922ae4561806b034a06bc4038253114e012c5408afd0e5225dc51d818b002a254c509865114ea0cc420340158056008c005877d00d6201c4bb87ab1b3a009c67885771b1201347af804b12623a4c49d8b63003e2da45ad814b1aee04dc17189c91d4e03043368739002e01647b88b5f002a340400d404b96ca002c0138b63003e2da4011806b0dc22d6c0a58d771b1233c409b8577100e00ac4e48ea7018219b439c80591ee21df45af81070942284c19881e90cce3d7c4bb80cf009601343d58e931a02367400d406b805627245b2800b004e3a9c0608b630cda1ce400b80591ee2007c5af8b69004636245ad8d770296024449d8931127224dc4d38e9308c21b3404f8ddb19e215dc09b804d1ebe01ac5b182cd035a0052035cd01022a01aa048cb650016009c5b1801f16d22d6c0a58d770056272475380c10cda1ce4370805916be008c6c481070942284c198866703d23d7c0258d01084a083c0ea8d011aee33c40b88cf11a022d8c5ad8d770cda3a9c7b88ddb022a01ac0e88e9280bf0d442b0404b96c6007c5b48b5f059a0ee404d804b035a0b22015cb650016009c75380c116c619b439c80170046232437080591ee2007c3be8b691b12017c6808425041e00ac0d281af100e094c6788b5b1aee0afc45388ad0076052c0ea81711ebe2bf4547867912ee24c46ed89f70e763a4c08a806b12a6284c033848b0fc60554120854d06f501ae7718b651e423be400d8a4d0ffa0ef412589e708b21a1c566896702fe0b4a015c02300be34042128b650016009c75380c116c619b439c80170dc201647b8801f0efa2da46c48b5b1aee0acc01d814b03aa3d7c57e8a8f126224e449b89a71d26074c2308ac90d9a07c434c804d19e2024400dcef91dc62d9479085f9159a05fc0f5801b12ce265c015828a80bf002c5af8b690efa08e402f880712ee062c0d9405f96ca002c0138b6316be2da400f877d04722d6c0a1805f127224dc4d3846105c20ee40e781b280cf254c209405f96b6052c547402780b22d7c5b4801f0ba2002c3be823916b20b345ad80b713922d8c0a1802705c6201c4bb818b09061d94164832b09d1009e0058b6516d22d7c02c802315fa3d7c75380c116c619b439c8b5b16b2126c01d82b31aee01ac4a980671a0602fc09f8f710efa0284013837100be2d9457e81210dcd017e08389f50916025c18a899b04dd009e5b2800b00d6254c0118b5f00b23dc46818b59027e019c5ad8d7716d2007c05b89c91ebe3a9c0608b630cda1ce424d80a100760acc05f85d10472034459e89f5092a122c23180fd01f6034c09d813d16c6050c01d8b690ba20f7c2388065064a048c1a586dd030e0504164837d00be1504013860306b103465b2895315fa1b9c30288f9129e052413782fb117e0d744ca80f505b227f40a0848b012d02de5ad803b056635dc5b2806b12a6019c5af8b59059a02fc09f8d0300b23dc45b4801f0ba2008c005877d047203047af8afd151e2d8c753893b126224e449b866d0936050c564873901420b8c4bb89f70316)))) (q (q (ReplayFast.packedGroup 6 0xcd200ccee30de222341dd820b1f0a3e04009c01f0a0206341ec4007801600b4011802b15e22d8c01480070056002c01181091d2603647038d891a02083c5ac8d7703aa1094016895d0b5a33c40b88b3507a22d8c1e78605012e0c545008a9d15422d6c01d82b315e23d7c3368f711e420024335809113d2376c7538ee30186045456687e304de01bc002817f037e27044df82970252200c02e8adf132e259c2858195055e0842003cb5f16ce0cc42e78b5912ba181451383cf16b600ec159810900e608e45ac895d0b5a2d6c15983cf0c0a025c5b385cf00760cc402a83151402289c1a583510026031406185e71286017c3b2810711e20e742d484330a9228540a08787062e29d418d831d10ee08c404480070fe208bc00c8057010e166a009cb67029a08e45ac83cf0c0a025c18a8a2716b600ec159826f01fa01bc03b806f01fa0d2c5b383310b9e289c5ac89c91586017c00983e3013207a421e8491024e27544ec831710ee0c6c18e80070e2e05640bb896302ae05bc01c4077951e1e0c3d887c10866227c15185f70b321e1c02b822510921a941cc865a80e70e0403e83df012601bc06181070cba01cc03b859a80fb2d9c0c0889f0f062a3c4e48407016a016605c81dc805b2d7c7af8f211dca2d94016844f1df22d8c336800b01b2008c0158ea70e721a1c4b3802907922d9c19885cf16b6046c1ea8d891a0235dc0ea82b302123a4c578820f084a2d647b88e07029a01ec19385391286036c0e08b35159a05fc08f898903e600bc02d8605127624dc01f82f3004a04a410181ef06ce07f47c283bb067a265c4018dc305d500fe5b2848916b600ec29e8b670662276c03e8059062a0f7c16c803f0c0d01f65b283c916ce0cc42448b5b0076025c1c280a513b601641ef405b96ce0f545ad807b12860f242e78327029a0cc408d848900760acc51380970866227c189805b05b2017c462839904a900b60148b6316ce2d941ea848916b600ec159800b15e22d640158969142628bc5af82390ba201f449b8a33012200b43c1877905e6209c17080250d6626cc18c827d07f2166c41885e70e2a1d94330402d801600a45b3802b16c62d945af823900fa2d6450983d509122d6c01d82b315e2276c01680c5018603242f3894302ca1d9447880830c7d00b60058b59145e00a45b3802b16c62d945af807d126e28cc49d83d509122d6c01d82b30212022c00682a30afe01fc18a87a1104e00b44d3407f96ca14f411c8b5b05662d9c4348385082a107416c807f00b20e741c7891a8123002c4b48af116b228bc0148b6700562d8c5af823900fa24dc5198ae71276284c1ea848916b600ec1598109144e025c18a8091018a030c06485e7128605943b288f1115e020c0b6409196b600ec159808b0866227c0554083804a0c6407c88e680fb2d6c5ac89e900fa030c045407d89122d6c01d82b313d21814061883f144e025c037807c80d71c341874051862a1e52015cb6700522d8c0a58b5a8053002c5788029157e031c0cf8b5b134e0acc01d802b0016008c0148b5b00760acc0638af1033e269c55f80df0a7606dc53785f501621ba4035895d0c5611940288b59079e16b45b1865f0b860c541728787146a1ef45248a890af501ae005802300522d6c29d8a6f0dd200ec15985f5036e2d7c55f80df15e22d945b1834f00d623344d482e50936024c0738315158e22ac51a866f0fea2a2423b857b05a2062c41a82a10386098c2eb85fb01d2215a015c9c512822a645478b630a4a289c3c181a303be00ac18a88f900f329fc04b402b8f0e291c361402980163d7c0158ef91c0e0364790802316ce3dc45ad82b3005204245b18ea71d2619b439c808312ba13340d188ab16be177c04880bf093e15d419f82f1059a026c771813511e620ac03c85770d0e2ccc0268967008e2cd41fa4091908218146bb895d0346177c6ed8b630cda0364753873906620424749803b1df23c846c48b591a020f3c21281d5012e01346788b35022a2b3400288030bfe075c4b380551dc6265c0258f011312011c0f98f811f06200401785050e5e07dc446828f06cd020e0158b6716c62d94041857516bd020e011800b005600a46bb8f5f1e422d8c33680d91d4e1ce477c8ee516ca113c343896702123a4c7b88e071b12340421281d51e42013459a8acd02fe047c4c4804703e60ef4017807503ee200c1b38997053e0cf4132405588220fcc20080fb0886030c289402996b600ec1598b67001614ec0db802912ba21042668051034622ac5ac85df148a0f3c5b183310162170c03780c5018603240ad810705120462014c02b16ca01545b28b5b00562d645b18b5f16ce153c1a78331091206dc29d803b0566002c2ec802912620bf42d68a6f01620ae437483df00c500a603d834f091206dc29d803b0566002c5788acb0a7a233418a8a6f01621c8c37484af064e024c15c89d302be19740fa8a87101e27c4014406b869e00ec56588cd0891018e1df817880ab2d8c5b3857516bd014626688ab10b22d7a025cef90f9e0ad43ff88291e021fac06a402b8016381c06c80231b1225a40278f7100562d947718af316be376c5ad82b300763d7c41986950306012c455884119e22c445ac8d030aee06e409f80bf10b2013407189110c0a2cd40028e9307da2d8c753866d093601447c181291456) (q (ReplayFast.packedGroup 6 0x1e0158604800b2d8c0158b670052002c578810916b600ec016895d000e24ec49c8937073e28cc5af8a73001a05340098a2700b60014247848b007a12f425f85e70662166425e85a30f5a191c04c86d1087a021421a89fb062a11741c1403d800a1214245848f00522d8c015800b02122d64016800716be0034009805b150a289c5b3833115e224e449b8a330b4e29cc1cf893b12ba2d6c15980390126014436b818b07fe0f6410c854904e2063201cca3316b600ec5788b67003e0f7c32c83150b82085c34e87e50fba28dc4738334800b3d7c790802916c600ac0058023021200b40038b5f001a004c02d8ee30cda036475387391df23a4c7038d01084a36240268b35159a05fc0f589671aee075402589891ee207cc0178a9d15422a045428a2716ce0cc45788939126e28cc5398ddb073e24ec5ad803b0566025c1c0831519e204540028803132e3c0401e80c501921d9400f803907bd00f61d88af1127224dc51985a712ba2d643f1826f00de2aac12d827b07be2ccc4ef89dd02a60b9c10181ef06ce07f47c283bb111a1ebc10d401f96ce060446a80590641004e006800b16ce2bc40038939126e28cc539802d16be24ec4ae8b63005600a4009801f091600f402080c501860324149876500910106005802b15e200b44ae8007127224dc0068013003e122c01e8485091e2d645af8b6300522d9c0a68331146629cc1cf8057012601443bc804080af007c5ac802d000e2d7c5b1802916ce05340058af1127224dc5198a7316b60acc01580570f061de417982a3104e0fec135829280af1214245848f16ce0cc45788939126e28cc5398b5f073e24ec4ae89db0082269c41383fb0526239404f887307be168c057404989420122028c93712ba269c413869d052604344fd403d939200f40288b2480932d9c1988279032101065b3833115e21ca436b8a3b03160ffc20385990f5a13ea00fcb6316ce0034198800b15e2001c49c8937146629cc0168b5f00520e7c5ad801f019200e47af8f2100263b8c5b1866d001603640038ea70e72003477c802b004604247498e071a0210946c48b59005a013459a8acd02fe07ac4b38d7703aa012c4c48f7103e600bc6ed893716b60104179802502520dcc101807503de200c1b3899703fa3c047c283bb111a23ac7868f0f10521bb44ea82af08f62bdc6e18a20808300a400f80c516ce03243b28b630662002c5788007127224dc5198a7316b20e7c49d8b5b005604244ed853305ee196c00c818b062a1b5c41b83cb134d00e6049803905c6061c0d885a9134e0974374869d04e61b1a01cc4310d9616cc2cd401f96b600ec159806f1ebe3c840098ee316c619b400580d9000e3a9c39c800d1df200ac01181091d26381c68084251b122d64016804d166a2b340bf81eb12ce35dc0ea804b13123dc40f9802f16be00a45b3814d15e224e449b8a3314e60e7c4ae8b5b00760acc00f87830ef21ec417982a3104e17dc01283fb02520dcc04f820300ea21cc0f7880313f20d9c4cb81fd1e023e141dd888d1e1e087c4bd8606803f2d6c159803b005a1f8c0098b6316ce0cc40058af1000e24e449b8a3314e62d64014839f1276257401581090fbe276c2998019062a20dc3db87a10b8209bc07e8281134e209c4ee8a071402095c204802502a61f0c27b401996be2d9c0a68331007621a41c288b306fe0eac1ef85410302186c0998406802700340058b6715e2001c49c8937146629cc5ac8b5f00522d8c1cf8b5b07aa0f2403d83271286004c06485e702ca1d9447883cb0c7d004e0148b6316ce0f540058007127224dc5198b5916b600340168b5f00f6250c19883c90a722bc45398327023612240a6839f007600ac0b98647058216640208b2507f6027c3b984ad08022542006c02b001604240038b59005a2bc449c89371466169c5b38b6300520e7c49d895d16b600ec1598a131162269c38982f30dae062c0068489091e121414980c30026289c5af8b59029a26e44d1815504de1a84326831511fe0b7420480490cb219bc1d583af0c4a0b443cf40139ee23d7c790802b0016008c0848e93000e3a9c7038d01084a36245ac802d009a2cd45668b630cda2d6c6bb81d51bb633c408a8005100617fc335800d09123b8c4cb8195131207cc242848f01b21ce40eb8967126e24e451988b105e6269c36b818b0e521c4c5b38af114e62d7c014839f127625745928a3b0f221eac1848d9d0a160abc378888d0776082c7c28f810c46004a006cf5f1e4200b45b1866d001603640038ea70e7200ac01181091d26381c68084251b122d640268b35159a2d6c6bb81d51bb633c408a8005100617fc0eb8967126e24e451988b105e61f7c4ae81a90cd6002449d803b15e23dc40068a2715022a8404b809107022b7c18a8ee30762071c4cb82c71186065412389890a1607cc15786f1111a0eec10580e50cde1fbc3eb400d9ebe3c840168b630cda002c06c80071d4e1ce4015802302123a4c7038d01084a36245ac804d166a2b345ad8d7703aa376c6788115000a200c2ff81d712ce24dc49c8a3311620bcc4d386d703161ca417187130cd62bc42d38b6714e62d7c014839f1276257401d8f71164a1e8451d87910f560c541848d9d10d20e14459837f0a160eb42a082af032e06544c481f3003200ec15983d50bce003403785991092) (ReplayFast.packedGroup 6 0x243ef800f16ce29cc3d28a45002e1f8c00b82b3007601bc5b383310efa1f7c4ae8b5f0a5e00445af82b3007603ec0378b6707de107c208830300c2017c00c401180221f1433e8429158614cc00c831504de170413d849880232d9c5af814d066200ec1598011127604941c083af07620eb41ef801f0302227c2cc8583050e0af43cf401196ce0cc4236807d0a260f7c0f4805f074d003e0338a010a5500265b3880b02961e92003cb6316ce2d94003800f16b62d8c0038143001600145b3880b15e229cc5b2801700760acc341820907aa046c1858b5f083e040c2aa89430b52020425f86030011003e2ba8b5e801313e431340079ebe3c847728b630cda002c06c80050046001c753873916ca2d9c5ad82b300761224007801716b20fe4370880b020223243be87df12d2104c34181a9142628bc004855d136617a41ea8937113213dc3e38014801f113c77c868712ce005c5ac8dc31b1234041078cf11aee07542128171083e216c0848e9315e21df47b88b5f1bb604540108379159a05fc08f8989001e0f5402d8943152224ec01f400f83e600bc02381f7077a08dc1b3800f053e083416b833d0775001e5b28489000a2d8c00b8b5b00760acc29d81b7113e009a002c023000a2afc00580291c0e03647908d8915e2031c5b1866d16b635dc01d80071df2004c49d8931127224dc1cf89a71d263a9c2928a3304660b8439c8b5f048a2c0c58780a316b234044138025084a07540268b35159a00ac016869d07f6027c0088a2715422a745428f5f006a2d6c01d82b3011e037401840359dc605540bf804b03d626244b38035036206d44a18431017a23b414989f90ca227541c0897b11860ec435a8b2f00d6176a01acf5f144e2d6c01d82b3157e0d5c44f84330dd2119416287bd00ea15ec4018741141a265c39782c28023008c0058005018e004c4d3893916be00a45ad8b63000e0b840518b59005a0fec04f8abf15e200940158ea712623a4c7038d891a0210940268b35159a35dc0ea89371466091433680d90e7208cc1cf893b1df200ec1598f2110963d7c3f68053058a000c03a88030bfe064c4b380311dc6099c4cb89891e0200f45ad82b31496295c3108a3d0dd20c540f385a9002200d42f38250807b3dbc0f981ff111a3c3478787b91056117444f80a90a7e1504152403196be2d6c08d83c90ce623b444f80a9088e112c29f82a4805b008c0058029000a2afc5788b63000e004c06389a705c224e45af8b5b01462d64012802b1d4e24c47498e071b123404212804d166a2b346bb81d5126e28cc1228ddb0cda036439c823312763be401d8f2116ca3b9424483c9011e0a9c0bf804b1ebe14f4193896713121fac03a8803132e0cf40188305022607fc1578805005a0c5429b878706ad00b643481c480570e7c49d8b5b00760acc306853b036e17d44378a87151a242c15086e90a620b443c880448027001c77c8b5b00760acc6bb8b630cda008c0058005018e2bc455f80291c0e03647908d8900260d044e28605151e06ac7498ea70a4a2d7c6ed8a2715421e0c5ac8d010e7216b42ea889f06ae0ca4212848b0dd2013404b8b351ebe0c5456686b5146e078c533802b14021cbc678824701e61784285896710060abc2ff81970f9e3c044c4888d00620c1437981ff0dda3dbc771833100a900ae00280230016001c009860516c62d6c0148b5f0baa06ac5ac80c7138a14942d6848b15e22afc547878306ae1ba404b8315146e29a475383411d26381c6c48d01084a013459a8acd1ebe35dc0ea866d01b21ce46ed8ef91e422d9477283c9054e0c4c0bf832712ce1fac23d811f00ea262440189971b860cf4510803115ee0abc089401396be2d6c0db853b005218345b1834f0016242c298803b10de1ba4159889f0bea052c0038af10046001455f823901de01b415080c305a2218400980290c1a2d6c5b181b7055208e429d834f0016242c2988553007621bc374811b0792029c059885700c5004e5b2895d148a023423285c3062a0b9451a8a890089001e5ad8b630016001406380290c9e22ac4098b5f134e001c4e28605128209a4432831500f1001e30687090d362d6406189e8800b00a400280bf16b62d8c0ba8013144e002c003848b000a2d8c5ad8143056612245b2895d017e00ac5b3802902122d7c11c85d1059a15a425886030b3a16643c181b101a600f449d8939126e28cc4ab804116ce2d7c2e88b650316109c1ec82c9005a00e2020c6d70786269c24d82e102d600e201ec48916ca257424780bf16ce0f3c2358a8f0936118c4e482d900ca0c9426c86b1012a13e44a340138016004c49c8937146600a45b1839f1276001c245800516b6050c159848916ca257457980bf00562d9c4ab8a7316be0b342b484b10b3a16643c181b101a6276c01e86d70f42109c098403d8786269c24d82e107be0b241b0802d81da1aba009c02b0c09001e009893116b600ec0038a271276002c49c8937146604940148b63073e0acc00280bf16ce2bc45398b5f0ad2166406987e680272d6c01d82b3000a02fc5b1802b16ce00a40058b5f0472174416685690962180c2fb859911ea03f4037878301a613e416c8a8f064a05a2003cb5f000a02fc01482cd16b60acc2588783001615a42cc803b16ce17445b18007073e24ec01589db01a6003647a806f00c9))) (q (q (ReplayFast.packedGroup 5 0x2d9c06685850bb222ac037849716ce0cc41a686090bfa002c33e800880172d9c13a8b5f0a66145c021814705b100261c08b5f07be060444f8285006500165b28b5b000a2d8c003cb670662000424b834d0006183c5b4861104ea2bc423f803b0a7a0f1415986090bfa2d7c181807b0bb2095459c82c1033200244e48007144e1f1454c87810ef224dc18f400780760e2c003843280132d9c5af85d904ea081c021818109d6186c1488590800f0c444a1400596b62d8c5b280010006183c1a6847f0c2203340028605144e025c188803b0566107c4a1801a8007000400180f716c500165b48939126e28cc419400396be2da4001800513d619d2001c00116b615bc55781b10672000a002cb6300020d3423f832c800700040668b63069a11fc24e40018016000c002877d10162d7c0038b6515e6257419787a711c600045818b0f0012027419d8ab10fbe21dc50784a480130014005800716ca257457980031016000459e8b5f065e2d8c00b8023157e031c5ad82b3007614ec0db87090bea02c45ac84f500e1001e5af800516c6005c001800715fe1ecc1d2893b16b600ec03d808f0035001e244800516c6005c5ad82b3007614ec0db80b1004d000e005800510162d9c5ad82b316c6005c0038af312ba004400183310b421e940c78b5f11420ee42ce863880072d6c5b180110286002c00280070012257457980170efa2d9c40587a50cd22b9c3ef8b5f059a08e4007800d0006168c3b280bb012a03c40974003801a122c244800b16be2d8c002877d000e19a44ae8af310162b9c5ad82b3007600243ef800f09361e9411c8b6714e60424008801701a6004c49d8939126e0054001801d0c2e11d41f584930342134a00acb6705b20194192867d0071004e0058005000e202c3d28b5f04722d9c5798a7316c60044069800d09121df4334895d15ce2d6c159803b00121f7c007849b059a005c236886108d6034423183b305c61b5c21384d8801b002c002800710161e945af823900220b344ae8af315ce2c440d48b6714e62d6c159803b16c600243be87df021219a40a180170fc600343b282e1012a109c21686d7134e13c41af400d80de23d43be8b6701a60f7c16c80131276278c006401396ce0c9423686050d62050404b400f8676003a008c00b000a2d6c1598b63000e00244ae8af3002e1df45b3880b16b21b84080833b115a1e9457387df14e60cc45af814d0a5e0044244848f091612141e7829300d224e449b84a1141e285413a8b7505de09ec518818d0b9612d434e864d0fba03ac3544011801600140038b590dc21df419d880b020222b44ae8af315ce2d6c159803b16c6) (ReplayFast.packedGroup 3 0x11fc001860f16d2001455f86090bfa18445b1834d092e013c10a81a30bbe001c42086410a5e2a645478a2716b61e0c0b182b3007610cc43d8381113e059c16084e2800f0004001860f16d2001430882150346177c0278b6500f625bc00180050002184430789c5157e0c8c5ad8ab5056600ec04783e6800b000400280030c2224c448840058002000c3078b69000a2574005878116be2d8c5ad82b3000211fc00280cd00761f8c001860f16d22d9c31b85850bb228cc47c8497000e26d44974007800e06740c48111115630441a68b670c1217f43088009144e278454c400b800600043078b5f16c62d6c01d82b308fe)) (q (ReplayFast.packedGroup 1 0x2d7c000800308e600040018005000e184455f89310689001e0028abf0002000c307861108fe001c01b8b63069a0ec44e283810646289c55a40078002) (ReplayFast.packedGroup 0 0xb5d16ae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400082408004000004090001000000000000010008020000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400082408004000004090001000000000000010008020000810000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400082408004000004090001000000000000010008020000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 77, 87, 100, 156, 172, 175, 182, 206, 219, 226, 229, 235, 250] 0x400082408004000004090001000000000000010008020000810000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j8.mp hpred)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j12.mp hpred)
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
    exact (j6.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
