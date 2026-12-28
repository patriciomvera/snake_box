import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1f23644c859)) (.fork (leaf 0xfa1e43a855) (leaf 0xf35df258))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x9a11406805)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x1a62cc4b893) (leaf 0x11f637270))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xc758730c)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ce38c51863)) (.fork (leaf 0xfe1ec3785f) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2023fc7e8fb)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x1762744d88b) (leaf 0x13f84e))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xdc5b1360)) (leaf 0x1a233c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x1fe3846f89f)) (.fork (leaf 0x1f21e43a869) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x1aa34c2a853)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x16e25c49817) (leaf 0x13c848))) (.fork (.fork (leaf 0x1c21842e859) (leaf 0xd3da0246)) (leaf 0x1aa33462885)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1f23a464869)) (.fork (leaf 0x1922a444885) (leaf 0x11361f43c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xbad6e238)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023e4788e1)) (.fork (leaf 0x1be27c4d88f) (leaf 0x1458da))) (.fork (.fork (leaf 0xfe1c437867) (leaf 0xe75c7250)) (leaf 0x1ea35469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 108 [124, 76, 44] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(inc h 19 2 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 6 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 12 5 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 112] (by decide)),(inc h 10 2 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(prev h 28 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 3 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(inc h 15 6 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09406805) (leaf 0x1c23746a89d)) (.fork (leaf 0xf21dc2b837) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x13225c0c817)) (.fork (leaf 0x15229c52889) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x2023e47b879)) (.fork (leaf 0x13225442815) (leaf 0x125643274))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0xce595242)) (leaf 0x400608bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1f23c4748e7)) (.fork (leaf 0x12a23444885) (leaf 0x10d613424))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xb55632c4)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x13a26c4681d) (leaf 0x142854))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0xe0dba24c)) (leaf 0x1e2384688c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1c237c50861)) (.fork (leaf 0xfe1ec3583b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1d232454889)) (.fork (leaf 0x15a2ac5288d) (leaf 0x158880)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1161fb)) (.fork (leaf 0x1b22644a889) (leaf 0x13065927a))) (.fork (.fork (leaf 0xea19431845) (leaf 0xd85a9248)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x19a2b44888d) (leaf 0x13783e))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0xc0d7a2f2)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xf3)) (.fork (leaf 0x1c62ac528a3) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1e21c437869) (leaf 0xeddd4254)) (leaf 0x1f23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 34] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 124 [123, 128, 60] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 8 5 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 66 [68, 70, 74] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(prev h 1 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 13 7 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 112 [111, 80, 48] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 63 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 11 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(prev h 4 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 120] (by decide)),(inc h 17 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x1f636c6989b)) (.fork (leaf 0x1ea1f43a835) (leaf 0xf55e33c4))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x13e23c0f80f)) (.fork (leaf 0x15a29442825) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16a2744a893) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1ba1f43085d) (leaf 0xcad8e240)) (leaf 0x37c3f85f8ba16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1fe1fc2f83f) (leaf 0x133836))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xb2d5e2ba)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x11519b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xe21a424829) (leaf 0xdedb624c)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x116a2b)) (.fork (leaf 0xfe1f43d86b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x1fa3ec3e87b)) (.fork (leaf 0x1762b45582b) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x1422644b889) (leaf 0x12d6534a4))) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0xd5da4346)) (leaf 0x1ce32463847)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x15623c4688b) (leaf 0x115623444))) (.fork (.fork (leaf 0xb215424819) (leaf 0xbdd742e6)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x5b036)) (.fork (leaf 0x1822844e899) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0xeadce252)) (leaf 0x1ae34c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(prev h 19 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 110] (by decide)),(inc h 7 5 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 63 [47, 31, 127] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 0 6 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(inc h 13 3 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(cycle h [61, 62, 125, 126] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 35 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(prev h 10 6 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(inc h 16 6 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1fa3746685d)) (.fork (leaf 0x106a0b) (leaf 0x12e82c))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xa213424845)) (.fork (leaf 0x1d22a452829) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x2023e46c879)) (.fork (leaf 0x16e2644b893) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0xd1d9c244)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x1e23a4728a9)) (.fork (leaf 0x12e23c44887) (leaf 0x110619268))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xb8569236)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x2023fc788c1)) (.fork (leaf 0x1ba2744a81d) (leaf 0x145e84286))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0xe3dc024e)) (leaf 0x1b634c49853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1c236450861)) (.fork (leaf 0x1fa1f43d85d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1fe3ec5f8bb)) (.fork (leaf 0x17e2bc5588f) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2023f47a8dd)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xde19c31847) (leaf 0x12581a)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x12223c46889) (leaf 0x1388c0))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xc3d8023c)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x14a864))) (.fork (.fork (leaf 0x1e21c434831) (leaf 0xf0dda256)) (leaf 0x1f23846c8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 110 [102, 126, 46] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 84 [82, 116, 20] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 124 [128, 108, 60] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 9 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 2 3 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 14 6 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 112 [108, 80, 48] (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 5 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 63] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 56 [52, 24, 120] (by decide)),(inc h 18 4 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1ea1e43a835) (leaf 0xf45e13c0))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x1322240c809)) (.fork (leaf 0x1ca2a452885) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x13a2644a893) (leaf 0x139842))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x120890)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1d2394718a5)) (.fork (leaf 0xfe1dc3783f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe218428849) (leaf 0xb0d5a2b2)) (leaf 0x16e2cc49833))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x17626c4981b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xdd5b3364)) (leaf 0x1de33c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ca38c32863)) (.fork (leaf 0x15a2ac5188b) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xd20c414825) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x1422644b895) (leaf 0x12c6514a0))) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0xd4da2342)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1922a44c889) (leaf 0x114621440))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xbc571238)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x42004)) (.fork (leaf 0x1822844f899) (leaf 0x14685c))) (.fork (.fork (leaf 0xfe1c43784f) (leaf 0xe8dca252)) (leaf 0x1b235c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 58 [60, 26, 122] (by decide)),(prev h 19 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [91, 73, 25] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 12 7 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 52] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(prev h 35 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(prev h 10 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 3 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 63, 39] (by decide)),(inc h 16 2 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfe1dc2b837) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xaa13422805) (leaf 0xe21a418829)) (.fork (leaf 0x15229c44829) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f23d474879)) (.fork (leaf 0x13a25442815) (leaf 0x13b846))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x122894)) (leaf 0x400608be1782e058040)))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3105209411021441004) (leaf 0x10e615428))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x11b806)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x1422744681d) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xfa1c43686b) (leaf 0xe1dbc24e)) (leaf 0x1b635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1c237450861)) (.fork (leaf 0xfa1ec3a85d) (leaf 0x1318b2))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x1c23745089d)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xe20c414811) (leaf 0x2023f47d87d)) (.fork (leaf 0x1b22844c819) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xd95ab248)) (leaf 0x19a32c4584b)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x15a2344280d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xc1d7c23c)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1c62cc538a3) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xe21b434831) (leaf 0x12b8a6)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,⟨(up h 84 [83, 68, 20] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 62] (by decide)),(inc h 14 2 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 112 [110, 80, 48] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [78, 80, 110, 112] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [20, 8, 56] (by decide)),(up h 126 [125, 128, 62] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 11 6 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 5 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 56 [54, 52, 24] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfe1e43b857) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3a06c0a813)) (.fork (leaf 0x16e2a453887) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x1aa2744c895) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x121892)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x1de39c718a7)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x10c611420))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0xb3d60234)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13be704de))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0xdfdb824c)) (leaf 0x1e2384688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0x1c237c6c8a1)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1308b0))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x13a25446885)) (.fork (leaf 0x1762ac5182b) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x13225c44819) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xd219431825) (leaf 0x124898)) (leaf 0x3a06c0c918c31044048)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e23bc7386f)) (.fork (leaf 0x19a23445885) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0xbed7623a)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xc3)) (.fork (leaf 0x1c22844c891) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe21bc36831) (leaf 0xec5d1254)) (leaf 0x1f23846c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(prev h 26 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 1 1 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 13 5 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(up h 112 [111, 108, 80] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 76 [75, 68, 12] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(inc h 4 2 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 80 [76, 72, 112] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 24] (by decide)),(inc h 17 2 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1f21e43b875) (leaf 0xfadee3da))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0xf21a42c849)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ae2644b887) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xc217c2c851) (leaf 0xd2d9e244)) (leaf 0x1aa32462885)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x1f23c4748c9)) (.fork (leaf 0x1922a444887) (leaf 0x13583a))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xb9d6c2d6)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023f47c8c1)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0xe5dc4250)) (leaf 0x1ea3746a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x1fa1f43685d) (leaf 0x1328b4))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x2023f4708dd)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x13466127c))) (.fork (.fork (leaf 0xce18c23827) (leaf 0xdb5af35c)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3e83e07a8f21c83505a074)) (.fork (leaf 0x1a625449883) (leaf 0x11e635270))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0xc4d82302)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3205404805)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14b866))) (.fork (.fork (leaf 0x3c0400710dc1b028030) (leaf 0xf1ddc256)) (leaf 0x1c23644c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(prev h 21 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 40] (by decide)),(inc h 9 7 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 2 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(inc h 15 3 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [110, 112, 126, 128] (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(prev h 12 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 122 [121, 124, 114, 106, 90, 58] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(prev h 5 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 18 6 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1ba36c698cb)) (.fork (leaf 0xf21d432835) (leaf 0xf3de03be))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x11e21c07807)) (.fork (leaf 0x16a2a452885) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1a62cc4d893) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0xc8589310)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x1ea3a4728e3)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x119882)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x1762744d81b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xe21a432849) (leaf 0xdcdb2362)) (leaf 0x1de3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xb214424845) (leaf 0x1b634c2d853)) (.fork (leaf 0x1d62bc568ab) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1520a413809) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x16e25c43817) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1c21842c851) (leaf 0xd45a1340)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c817) (leaf 0x1f63bc758e3)) (.fork (leaf 0x15226448889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb215c24819) (leaf 0xbbd70238)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x2023e4708c1)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x129822)) (leaf 0x1be3646b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 19 3 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(prev h 6 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(prev h 12 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 44] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 84] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 112] (by decide)),(prev h 10 3 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 44, 76] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(inc h 3 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1c23746689d)) (.fork (leaf 0xfe1dc33857) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xca12422805) (leaf 0x1c628c31823)) (.fork (leaf 0x15229c52829) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x2023e47a8d9)) (.fork (leaf 0x16a2744a885) (leaf 0x126645274))) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0xcf597242)) (leaf 0x400608be1782c050040)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3105209411822042804) (leaf 0x10de14426))) (.fork (.fork (leaf 0xea15429845) (leaf 0xb65652c8)) (leaf 0x17e2dc59897))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x1422744a81d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x12781e)) (leaf 0x1e238468851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x1c2374688a1)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1422744c895)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xe21041882f) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1b22844c889) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xd8daa248)) (leaf 0x1b63346584b)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x19a27446885) (leaf 0x119e2c26e))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x11e80c)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x7f07e)) (.fork (leaf 0x1c629451883) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1e21c437831) (leaf 0xeedd63aa)) (leaf 0x1c23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 84 [83, 82, 20] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(inc h 8 7 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(prev h 1 6 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(up h 112 [110, 104, 80] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 56] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 11 5 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 30 2 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 56 [55, 24, 120] (by decide)),(prev h 17 7 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x1fa3846e8db)) (.fork (leaf 0x108175) (leaf 0xf5de43c6))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x19e23c2780f)) (.fork (leaf 0x15229c51827) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x13a2644a885) (leaf 0x12363f272))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xcbd90240)) (leaf 0x1171bf)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x10be10266))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x11a804)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x1ba2844e89b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xf21a424829) (leaf 0xdf5b724c)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1c237c6e8a1)) (.fork (leaf 0xfe1f43d83b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x15229444885)) (.fork (leaf 0x1d62b45582b) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x1521a418829) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1422644b819) (leaf 0x12de544a6))) (.fork (.fork (leaf 0x1c619431823) (leaf 0xd65a5348)) (leaf 0x3a06c0d019231044048)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x1e23bc7586f)) (.fork (leaf 0x1962ac4788b) (leaf 0x11662526c))) (.fork (.fork (leaf 0xf21842c849) (leaf 0x11d88a)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x60040)) (.fork (leaf 0x1c23045089d) (leaf 0x1478de))) (.fork (.fork (leaf 0xe21bc36869) (leaf 0x12a824)) (leaf 0x3d86f0d81ae3184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(up h 110 [109, 112, 126] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 19 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 7 7 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 26 2 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 13 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 112 [111, 110, 80] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 52, 84] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 76 [75, 80, 12] (by decide)),(prev h 35 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(prev h 10 7 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(inc h 29 2 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 52] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf21dc3a869) (leaf 0xfa5ed25c))) (.fork (.fork (leaf 0x105145) (leaf 0xc216428849)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x16e27c4c897) (leaf 0x12964b276))) (.fork (.fork (leaf 0xc217c2e851) (leaf 0xd259d244)) (leaf 0x19a32462845)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x1f23a4728a9)) (.fork (leaf 0x13222443885) (leaf 0x11161b268))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xb8d6a2d2)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x2023f47c8f1)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x144858))) (.fork (.fork (leaf 0x2d83b03e06d0d41902602c) (leaf 0x128820)) (leaf 0x1ea3646a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1c234450861)) (.fork (leaf 0x1fa1f43a86d) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1a2334648c5)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x2023f46e87d)) (.fork (leaf 0x3605009912c25044018) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xee19c31847) (leaf 0xdadae24a)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1a625c4a893) (leaf 0x11de34270))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xc458123c)) (leaf 0x1822fc5d83f))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x2a04c02803)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3c0400710d81a028030) (leaf 0xf15db256)) (leaf 0x1f23846c899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(inc h 21 2 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(inc h 9 6 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 2 4 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 54 [53, 50, 62, 38, 22, 118] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 112 [104, 80, 48] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 126 [128, 110, 62] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 12 2 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 5 6 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(inc h 18 5 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1be36c6989b)) (.fork (leaf 0xfa1d432835) (leaf 0xf4de23c2))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0xba1340e80d)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16a2644a893) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1ba1842e84d) (leaf 0xc9d8c240)) (leaf 0x1fe2fc5d83f)))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1fe1fc3b85f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0xb1d5c2b6)) (leaf 0x3643c85d0b616628849032))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1fe3ec7b87f)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x140850))) (.fork (.fork (leaf 0xf21c434829) (leaf 0x12689c)) (leaf 0x1de37c6788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3bc3806f8da1ac3384f05e)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0xfddf425e))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x1d638c35863)) (.fork (leaf 0x1762b45588b) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1b22644b895) (leaf 0x12ce524a2))) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0xd55a3344)) (leaf 0x1ae32463847)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1f63ac718ab)) (.fork (leaf 0x19226444809) (leaf 0x114e22442))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xbcd722e2)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x4e01c)) (.fork (leaf 0x1c23045089f) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1de1fc3886f) (leaf 0xe9dcc252)) (leaf 0x1be35c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 19 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 110] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 63 [59, 47, 127] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(prev h 0 4 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 127 [125, 123, 63] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 111 [112, 109, 107, 103, 79, 47] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(inc h 22 2 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(prev h 35 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(prev h 10 5 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 63, 119] (by decide)),(inc h 16 4 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1fa3746a89d)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x18a13422805) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1d22a452889) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x2023e4748d9)) (.fork (leaf 0x1aa2d44a885) (leaf 0x128649276))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0xd0d9a244)) (leaf 0x400608be1782e0580a0)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1f23c4748e5)) (.fork (leaf 0x3104a08c11021441004) (leaf 0x10f617268))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xb7567236)) (leaf 0x1ee2dc59897))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x1ba2744a88d) (leaf 0x1438d6))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xe2dbe24e)) (leaf 0x1b635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1c236468861)) (.fork (leaf 0xfa1ec3685d) (leaf 0x105603262))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x13e84c))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xd9dac248)) (leaf 0x1d636c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1fa3e47a875)) (.fork (leaf 0x15a2744680d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xc2d7e23c)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1c62cc558a3) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0x1e21c436831) (leaf 0xf05d9256)) (leaf 0x1b235464899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 9 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 27 2 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 2 1 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 14 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 112 [108, 104, 48] (by decide))⟩,⟨(up h 62 [61, 54, 46] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 11 7 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 5 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 56 [54, 24, 120] (by decide)),(inc h 18 3 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a03404805) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1ee1fc3c877) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x1322540c815)) (.fork (leaf 0x16e2a453827) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16a2644a885) (leaf 0x124e42274))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0xcd593242)) (leaf 0x2023045f841)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ee39c718a7)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xb45612c0)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0xe05b924c)) (leaf 0x1c234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x1c237c68861)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x19a31446885)) (.fork (leaf 0x3543a85d0ae1562884502a) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x110a1f)) (.fork (leaf 0x1422644a889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xda19431845) (leaf 0xd7da8248)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x19a2b44688b) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1b21842c819) (leaf 0xbfd7823a)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x6604c)) (.fork (leaf 0x1c230450891) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xe21bc34851) (leaf 0xecdd23a2)) (leaf 0x1f23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 18] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 8 3 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(prev h 1 2 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 13 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(up h 112 [111, 104, 48] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(low h 85 [87, 81, 93, 69, 117, 21] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 11 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(inc h 4 4 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 80 [72, 96, 112] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 40] (by decide)),(prev h 17 3 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1f21e43b859) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0xc21742884d)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x16e2644b817) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1c21842f851) (leaf 0x123816)) (leaf 0x19231442845)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1e23a4648a9)) (.fork (leaf 0x19226444885) (leaf 0x112e1e26a))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x11c808)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023f4788c1)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0xe65c5250)) (leaf 0x1ea354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1d639471863)) (.fork (leaf 0xfe1ec3b85f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe21842884f) (leaf 0x2023f47c8f5)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x1762744d893) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xdbdb035e)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1a626c4b893) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xc6585308)) (leaf 0x1822fc5b83f))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x11221404805)) (.fork (leaf 0x16a2b4548a5) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3c0400710dc1b034050) (leaf 0xf25dd3b8)) (leaf 0x1f236464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 112] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 28 2 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 15 4 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 12 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 6 3 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(prev h 18 7 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1be3746d8d3)) (.fork (leaf 0xfa1e43a835) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x6a0940a805)) (.fork (leaf 0x15a2a452825) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1fe3e47b877)) (.fork (leaf 0x1a626c49883) (leaf 0x11f63746c))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xc7d8830e)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d638c51863)) (.fork (leaf 0xfe1ec3783f) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe21842884d) (leaf 0x119802)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xf21c434865) (leaf 0xdcdb224a)) (leaf 0x1be3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1fe3846f85f)) (.fork (leaf 0x1f21e43a859) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1762bc568ab) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x16e27c4b817) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1c21842e851) (leaf 0xd45a1246)) (leaf 0x1ca33462885)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f23a454869)) (.fork (leaf 0x15222442809) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xbb56f238)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023e4788c1)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0xe7dc8250)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 31 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 6 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(inc h 12 6 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 112] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 3 2 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 15 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x1ee1e43b837) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1d22a4538a5) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x1f23dc74879)) (.fork (leaf 0x1aa2d44c895) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0xced96242)) (leaf 0x400608be1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x1e23a4738c9)) (.fork (leaf 0x18a25446885) (leaf 0x10de14266))) (.fork (.fork (leaf 0xba15429815) (leaf 0xb5d642c6)) (leaf 0x17e2dc598a7))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x1ba2744d81d) (leaf 0x1428d4))) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0xe0dba372)) (leaf 0x1e234464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1c23746c8a1)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x18ff182b0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1181fb)) (.fork (leaf 0x1b22644a819) (leaf 0x1306594b0))) (.fork (.fork (leaf 0xea19431825) (leaf 0xd85a9350)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x114a27)) (.fork (leaf 0x15a27446885) (leaf 0x1378be))) (.fork (.fork (leaf 0x1b216424819) (leaf 0xc157b2f4)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x7c078)) (.fork (leaf 0x1c62cc528a3) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xe21bc28831) (leaf 0xee5d5254)) (leaf 0x1f23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 8 6 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 66 [70, 74, 98] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(prev h 1 5 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(prev h 13 7 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 112 [110, 108, 80] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(bitC h 60 1 5 (by decide))⟩,⟨(up h 76 [74, 108, 12] (by decide)),(prev h 36 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(prev h 11 4 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(prev h 4 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 56 [55, 40, 24] (by decide)),(inc h 17 6 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x15e23c1780f)) (.fork (leaf 0x16e2a4538a3) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x16a25449885) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0xcb58f240)) (leaf 0x1101bf)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d239c718a7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1a615429813) (leaf 0xb355f2bc)) (leaf 0x1ea2d459895))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fe3dc6f87f)) (.fork (leaf 0x1422744d88d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1d21c434849) (leaf 0xdedb636a)) (leaf 0x1e2384688cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1c237c6e8d9)) (.fork (leaf 0xfe1f43d85b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x13225444885)) (.fork (leaf 0x1d62b45588b) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1b22844c897) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xd65a5246)) (leaf 0x1b232462849)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x15626c4788b) (leaf 0x13683c))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x11d80a)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x5d03a)) (.fork (leaf 0x1c22844e899) (leaf 0x14785e))) (.fork (.fork (leaf 0x108a0f) (leaf 0xeb5cf252)) (leaf 0x1ee35c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(inc h 7 6 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(prev h 0 7 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 127 [123, 111, 63] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(prev h 13 3 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 112 [111, 110, 108] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 10 7 (by decide))⟩,(up h 100 [98, 108, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 16 7 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x1fa3744e85d)) (.fork (leaf 0x108177) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x19231c24847)) (.fork (leaf 0x1d22a444829) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1f23a46c879)) (.fork (leaf 0x13225c49817) (leaf 0x128e4a492))) (.fork (.fork (leaf 0xc217c2e859) (leaf 0xd1d9c336)) (leaf 0x19a32462885)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x1f23a4728c9)) (.fork (leaf 0x14e25c47887) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xb85692d0)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x2023fc708c1)) (.fork (leaf 0x1ba2744681d) (leaf 0x146685286))) (.fork (.fork (leaf 0xfa1c43684d) (leaf 0xe45c124e)) (leaf 0x1ba3646a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x20238468861)) (.fork (leaf 0xfa1d43685d) (leaf 0x106605262))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2023fc608bf)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x2023f47a87d)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xde19c31827) (leaf 0x12589a)) (leaf 0x1ba3346288d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x340580a012223044010) (leaf 0x11d633270))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xc3d802fe)) (leaf 0x1fe3045f8bb))) (.fork (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x1201c02803)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1e21c428831) (leaf 0xf0dda3b2)) (leaf 0x1c236464899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(up h 110 [126, 78, 46] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 84 [68, 116, 20] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(up h 124 [116, 108, 60] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(prev h 34 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(prev h 9 5 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(prev h 2 3 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 62, 38] (by decide)),(inc h 14 7 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 112 [104, 128, 48] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 126 [128, 122, 62] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 31 2 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(prev h 5 5 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 15, 63] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 56 [40, 24, 120] (by decide)),(prev h 18 4 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xfa1d432855) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x11e22c0780b)) (.fork (leaf 0x16a2b452885) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1f23dc5b877)) (.fork (leaf 0x13225449885) (leaf 0x120e3a272))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xc958b240)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ea394718a5)) (.fork (leaf 0xfe1dc2f83f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe218428811) (leaf 0xb155b2b4)) (leaf 0x1762cc51893))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xf21c434849) (leaf 0x12681c)) (leaf 0x1be33c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fe37c4f85f)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x1ce38c33863)) (.fork (leaf 0x15a2ac5182b) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0x1fa3ec758db)) (.fork (leaf 0x13225c4a889) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0xd55a3246)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x1f63ac718cb)) (.fork (leaf 0x15226444809) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xf21842c855) (leaf 0xbc5712e0)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x4c018)) (.fork (leaf 0x1c22844f899) (leaf 0x1468dc))) (.fork (.fork (leaf 0xfe1c43782f) (leaf 0xe95cb252)) (leaf 0x1ee37c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(inc h 32 2 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 7 2 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 111 [127, 79, 47] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(inc h 10 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(prev h 3 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 63, 23] (by decide)),(inc h 16 3 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xf8dea3d2))) (.fork (.fork (leaf 0xca13422805) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1d22a453829) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f23d46c879)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xd0599244)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1d239c648a9)) (.fork (leaf 0x3105208c11021441004) (leaf 0x1348b8))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x11b886)) (leaf 0x1ee2dc598a7))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x1ba2844e81d) (leaf 0x143856))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xe25bd24e)) (leaf 0x1aa34c49853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1c2364688a1)) (.fork (leaf 0x1fa1f43d875) (leaf 0x104e02262))) (.fork (.fork (leaf 0xda17426845) (leaf 0x202384608a1)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xe210418811) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x1b226444819) (leaf 0x13165b4b4))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xd95ab354)) (leaf 0x1b633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xc257d23c)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1c629c51883) (leaf 0x157ea854e))) (.fork (.fork (leaf 0xe21b428831) (leaf 0xefdd8256)) (leaf 0x1f23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(prev h 20 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 84 [83, 116, 20] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 9 2 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 14 3 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 112 [108, 104, 80] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(inc h 24 2 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [80, 96, 112, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [32, 8, 56] (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(up h 76 [68, 108, 12] (by decide)),(prev h 36 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 11 6 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 5 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(up h 56 [54, 40, 24] (by decide)),(inc h 18 2 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfe1e43b837) (leaf 0xf6de625a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1a624c29813)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1f23dc7a879)) (.fork (leaf 0x13a2644a815) (leaf 0x124641274))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xccd92242)) (leaf 0x1822fc50841)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x1ee39c718c7)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xb4561234)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1ba2744d895) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0xdfdb836e)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1c237c6c861)) (.fork (leaf 0xfa1ec3583b) (leaf 0x1015fb260))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x15a29446885)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x1b22644b819) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xea1b432863) (leaf 0xd75a7248)) (leaf 0x360680c918c31044048)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x15a2744688b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xf21842c819) (leaf 0xbf57723a)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x64048)) (.fork (leaf 0x1c230450899) (leaf 0x153ea053e))) (.fork (.fork (leaf 0x1e21c43786d) (leaf 0xecdd2254)) (leaf 0x1c23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(inc h 20 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(inc h 33 2 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 8 2 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 1 2 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(prev h 13 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 112 [111, 108, 48] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 23 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 76 [75, 108, 12] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 11 2 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 120] (by decide)),(inc h 17 3 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1fe3846f8d7)) (.fork (leaf 0xf21dc34859) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x19a32c2684b)) (.fork (leaf 0x3a0580a914c29044028) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x129e4c496))) (.fork (.fork (leaf 0x1c21842f859) (leaf 0xd2d9e33a)) (leaf 0x1ca32462885)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x1f23c4748a9)) (.fork (leaf 0x15226444885) (leaf 0x1358ba))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xba56d2d8)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023f4788e1)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xe5dc4386)) (leaf 0x1ba35469895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1ce39471863)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x108609264))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023e4788e9)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17627c4e89b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xf21c434867) (leaf 0xdbdb024a)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1161f5)) (.fork (leaf 0x1a62cc4a893) (leaf 0x11e635468))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xc5d84306)) (leaf 0x1fe3045f8b7))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x9211404805)) (.fork (leaf 0x15a29451885) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x3c0400710dc1b034030) (leaf 0xf1ddc3b6)) (leaf 0x1f236464899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(low h 84 [83, 82, 88, 68, 116, 20] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 34 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 112] (by decide)),(prev h 9 7 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 2 7 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 15 3 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 25 2 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(inc h 12 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(prev h 31 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 6 2 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(prev h 18 6 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1f63746d8d3)) (.fork (leaf 0xf21d42a835) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x10613f) (leaf 0xb21240c809)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1a62cc49883) (leaf 0x11fe3846e))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x120810)) (leaf 0x17e2ec5b83f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1d2394718c5)) (.fork (leaf 0xfe1dc3785f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xe214426811) (leaf 0xb0559232)) (leaf 0x16e2cc51893))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x2023fc5f87f)) (.fork (leaf 0x1b62744d81b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe21a432829) (leaf 0xdd5b324a)) (leaf 0x19e32c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f23643c859)) (.fork (leaf 0x1762b4558a3) (leaf 0x181efc5f6)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x12c651278))) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0xd4da2246)) (leaf 0x19a31442845)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1922a448889) (leaf 0x11462126a))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xbbd702de)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x2023c4708c1)) (.fork (leaf 0x14227c4e899) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1de1c437867) (leaf 0x1298a2)) (leaf 0x1ee3646b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 31 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 0 1 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 127 [128, 95, 63] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 12 7 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [44, 60, 108, 124] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 3 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1fa3846e89d)) (.fork (leaf 0xfe1dc33837) (leaf 0xf85e93d0))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x15229c14827)) (.fork (leaf 0x1d22a453889) (leaf 0x173ee05be)))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1f23d4748d9)) (.fork (leaf 0x1aa2744a885) (leaf 0x126e46274))) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x122814)) (leaf 0x400608be1782e050040)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3105209411821441004) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb6d662ca)) (leaf 0x1ee2fc5b8b3))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x12789e)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x1c237468861)) (.fork (leaf 0xfa1ec3a86d) (leaf 0x131832))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x1c236450899)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0x2023f47d8dd)) (.fork (leaf 0x14226444819) (leaf 0x130e5a4b2))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd8daa352)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x19a2b446885) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x11e88c)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1c62ac538a3) (leaf 0x1576a754c))) (.fork (.fork (leaf 0xe21b434851) (leaf 0x12b826)) (leaf 0x1f23846c8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 20 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 1 7 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(up h 112 [110, 104, 48] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(prev h 36 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 11 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(prev h 47 6 (by decide))⟩⟩,⟨⟨(up h 56 [54, 52, 40] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1c23746d89d)) (.fork (leaf 0xfe1e43b867) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x3205c0a813)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x16a2744c895) (leaf 0x13a844))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x121812)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x1de39c718c7)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x11a884)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1422744d81d) (leaf 0x13be70280))) (.fork (.fork (leaf 0xde1b435863) (leaf 0xdf5b736c)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x1c237c6e861)) (.fork (leaf 0x1f61fc3e87b) (leaf 0x1005f925e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x19231444885)) (.fork (leaf 0x1d62ec578ab) (leaf 0x188f0a612)))) (.fork (.fork (.fork (leaf 0x1521a414809) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1b22644b889) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x124818)) (leaf 0x3a06c0d019231844048)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x15a23445885) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc216424819) (leaf 0xbe57523a)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x43)) (.fork (leaf 0x1822844c891) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xe21bc36851) (leaf 0x12a8a4)) (leaf 0x1c23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 8 0 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(prev h 13 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(up h 112 [111, 110, 48] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [4, 52, 84] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(inc h 4 1 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 80 [76, 72, 96] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 40] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x1fe3846f8db)) (.fork (leaf 0xf21dc3a859) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x107145) (leaf 0xe21a428849)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x16e2644b887) (leaf 0x12964b494))) (.fork (.fork (leaf 0x1c21842f85d) (leaf 0xd259d338)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1d2394648a9)) (.fork (leaf 0x15226444887) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xb956b2d4)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023f47c8e1)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1448d8))) (.fork (.fork (leaf 0x10616d) (leaf 0xe55c3250)) (leaf 0x1ba354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x20238450861)) (.fork (leaf 0x1fa1f43a85d) (leaf 0x107607262))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1f23a46c8c9)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x133e604be))) (.fork (.fork (leaf 0xee19c31827) (leaf 0xdb5af24a)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1a626c4a893) (leaf 0x11de34466))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xc4581300)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x10a20c02803)) (.fork (leaf 0x15229451885) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3c0400710dc1a028030) (leaf 0xf15db3b4)) (leaf 0x1f23846c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(prev h 34 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 112] (by decide)),(prev h 9 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(prev h 2 5 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(bitC h 53 0 2 (by decide)),(inc h 15 2 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 112 [128, 80, 48] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 12 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(prev h 31 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 5 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(prev h 18 5 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x1f636c698cb)) (.fork (leaf 0xfa1d42a835) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x12223c0880f)) (.fork (leaf 0x1ca2b452885) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x13a25449885) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0xca58d240)) (leaf 0x1fe2fc5b83f)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1de3a4738e3)) (.fork (leaf 0xfe1bc2f83f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xb255d2b8)) (leaf 0x10f1b3))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1d21e438869) (leaf 0xde5b524c)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1151df)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x1f23a43c869)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1520a412809) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x13225c4a819) (leaf 0x12d653278))) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0xd5da4246)) (leaf 0x1ce32463887)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d638c658ab)) (.fork (leaf 0x1922a444809) (leaf 0x11562326a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xbd5732e4)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x5602c)) (.fork (leaf 0x1422744c891) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0xea5cd252)) (leaf 0x1ee35c698c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 0 5 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(inc h 13 2 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(bitC h 46 1 4 (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(cycle h [52, 60, 116, 124] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 84] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 76 [75, 74, 12] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 10 6 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [78, 76, 72] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(inc h 16 5 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x1fa3746689d)) (.fork (leaf 0x105177) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0x18a15422805) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x15229444829) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2023e474879)) (.fork (leaf 0x13225c49887) (leaf 0x128649490))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xd159b244)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e23a4728c9)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xb7d68236)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x13a2544681d) (leaf 0x145683286))) (.fork (.fork (leaf 0xfa1c436865) (leaf 0xe35bf24e)) (leaf 0x1ae34c49853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x2023846c861)) (.fork (leaf 0x1fa1f43d86d) (leaf 0x105603404))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0xd9dac356)) (leaf 0x1ba3346588d)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1f23d4728d5)) (.fork (leaf 0x15e27c4780f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xc357f2fc)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1c62ac51883) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0xe21a428831) (leaf 0xf05d93b0)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 2, 98] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(up h 84 [82, 68, 20] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 124 [128, 116, 60] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(prev h 34 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 9 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 2 2 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 62] (by decide)),(inc h 14 5 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(up h 112 [108, 128, 48] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(prev h 24 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(prev h 11 7 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 5 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 56 [52, 40, 24] (by decide)),(prev h 18 3 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09404805) (leaf 0x1fa3846e8d5)) (.fork (leaf 0xf21dc33837) (leaf 0xf75e73cc))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x13a2540e815)) (.fork (leaf 0x1ce2a453827) (leaf 0x1706d95b0)))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1aa2644a885) (leaf 0x124e42482))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0xcdd94242)) (leaf 0x20230450841)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1ce38c638a7)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x10d613266))) (.fork (.fork (leaf 0xb215429815) (leaf 0xb4d622c2)) (leaf 0x1ea2d44a835))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1ba2744d88d) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xe05b9370)) (leaf 0x1e234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a04406805) (leaf 0x2023846f861)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1b23244c889)) (.fork (leaf 0x1131ab) (leaf 0x18c711620)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1141fb)) (.fork (leaf 0x1b22844c895) (leaf 0x12fe584ae))) (.fork (.fork (leaf 0xda19431825) (leaf 0xd7da834e)) (leaf 0x3a06c0d019231862088)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x15a2744888d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xf216424819) (leaf 0xc057923a)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x73)) (.fork (leaf 0x1c629c528a3) (leaf 0x1546a1540))) (.fork (.fork (leaf 0xe21bc34831) (leaf 0xed5d3254)) (leaf 0x1b235c64899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 18, 34] (by decide)),(up h 110 [112, 106, 126] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 20 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(prev h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(prev h 33 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(inc h 8 4 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 1 3 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(prev h 13 6 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 38] (by decide)),(up h 112 [111, 128, 48] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(prev h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(prev h 36 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(prev h 11 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(inc h 4 5 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 24] (by decide)),(inc h 17 4 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1fe3846f8cf)) (.fork (leaf 0xf21d434859) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0xe21b42884d)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x1ae2644b817) (leaf 0x12a64d498))) (.fork (.fork (leaf 0xc21742c851) (leaf 0x123896)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x1f23a4648a9)) (.fork (leaf 0x13222442809) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xf21842c857) (leaf 0x11c888)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023f4708c1)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14585a))) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0xe6dc6250)) (leaf 0x1aa34c62895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1d639c71863)) (.fork (leaf 0xfe1ec3b83f) (leaf 0x108e0a412))) (.fork (.fork (leaf 0xc214426849) (leaf 0x2023fc7c8f7)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x13a26c4981b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xdc5b124a)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1a625c49883) (leaf 0x11ee3646a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xc6d8630a)) (leaf 0x1fe3045f83f))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3a05406805)) (.fork (leaf 0x15a2a452885) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x2003886e0d81a028030) (leaf 0x12c828)) (leaf 0x1b23244c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 111 [112, 103, 127] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 40] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(pinD h 3 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(inc h 15 5 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(prev h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 12 5 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 31 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 6 4 (by decide))⟩,(up h 95 [96, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c3a076c09501db03b457f4095842a025604a8aec842b2b9410acae700cb019410ac9cd042b13b44e7406580ca08564e4821589d2273a007c1f9001f003c5e941f9978a07e60d98bc6801f003c0fccbb51785003e0d7800f801e2eca0d7cba5035f06bc5d3400f801e07e60d381f9803207e65d081f9974607e65c581f9971a07e60fc8215966208565a88215840208565c1820796e2081e5118b7284032d5c5b441f9971a07e65c581f9964e07e650f8b288033069c00cc019166d069e0d381f9841e2c820d3c1a703f3081458841a781da069e0fc8b00801f025400740ed812a03b60d38aee812b0254076c1a915b5025604a80ed803603b60fb80ed958a03b656380ed957a03b655f80ed955e03b654d80ed952a03b64fe8a96801f003c076c1a701db07e4076c01901db083c076c20501db2e24076cb5701db2da4076cb8701db2dcc076cb7101db2bbc076cb0101db2c44076cb2101db2cdc076cb5101db2cc4076cb3301db2c9c076cb2901db2c7c076cb0f01db2bfc076caed01db2b94076cae701db03b4100c5991399006600c8201841e2c8a00cc01904030814589401983f2006600c8b0283f3069c0fcc21515e5069e0d381f983522b720d3c095034f081c5654095803602561008ab080372aa400dc1a71555003e007801b96da2d5a007c01b001f0854007c019001f083c007c205001f06a4007c201001f2d4c007cb55001f2cf4007cb3f001f0254007cadd001f2bcc007cb03001f2c4c007cb23001f2cd4007cb37001f2ca4007cb21001f2c44007cb01001f2bbc007cadb001f003c0fccab103f32b140fccabf03f3152c4e5400f9552003e0078aaa812b081c04ac201012b2b2404acacb012b2afc04acab1012b0254555401b83f2006e107801b840a006e00c801b842a006e0d4801b840e006e100801b83ee006e59c801b9676006e593801b9646006e589801b9606006e578801b95e6006e572801b95ba006e564801b9596006e55e801b9566006e00d8221952a2a6a10ac1a9042b085456f41a995a606a60d48ad483f3083c0fcc1f91649083e58b820f80062c620fcc20503f307e458a4205960e08160d58b0883f300640fcc1f9160900661178019842a006657a801995ee0066572801995be0066569801980322b520fcc1f9040b08bc57c41f9840a07e60fc8ae2840b083c102c20515a1083e110820f841e2aea110c2310443088455342319ce208c67378a92845f07e4117c21515c107e610281f983f22b3a102c20f040b081455c420f8442083e1078aa4844339bc110ce6d152108560fc8215840e2b320fcc20503f307e455b4205841e08161028aa2841f39b4107ce6b151d081e0fc820784022ad20fcc20503f307e455042059cd608167348a8c840307e4100c1f7153d07e673481f99cce2a2a0fbce6703ef399454441f39c5a07ce4ef8e288017002c68a41f18016344a0f2c00b1a2107860058d0e83a7002c68641d19a16002e4eb8d0880130024005ca4d0015073600481cd9496002a003c009000f29240054005800a001e5228006836f00140dbca43000d06d600281b59482001a0d9c009036728940054003800a000e50d800680030004001ca15000506c600081b19426000a0d7c001035f284400141ab800206ae5078002835300040d4ca0b0005069e00081a7940a000a0d0c9e1034327644f8419393be064e4eb89ee831327640c4c9e113d906164eb818593be27aa0bfc8cf001505a6466800a82c723240054161913e002a0afc89d0015056644d800a82af22640054153912e002a0a8c8930015053e448800a829b223c00541479116002a0a2c8870015050e442800a8283002c0a0c87f001104fe005813f90fa002209ec00b027b21ec00441399022001a09bc80f000d04b640480068257201c00341238fa6001a089c7d1000d04463e78006821f1f34003410d8f92001a085c7c7000d04263e08006820f1efc00341058f7a001a081c7bb000d04063db800681f71ed400340ef8f66001a06dc00701b71ec400240d7800e035e3d7800481ab001c06ac7ad0009034e00380d38f560012068c00701a31ea400240cf800e033e3d38004819b1e2c00140cb8f12000a064c7870005031e3c28002818b1e0c00140c38ce2000a05fc5ed001502ee2f4800a8173179c00540b78bc2002a05ac5df001502ce2e180028163141c00340af8a02001a056c4ff000d02ae27e8006815313ec003409d89ee001a04dc4f5000d0266001809989de000204bc4d300050256258800281270e94004409187420022047c39f0011021e1ce8008810b0e6c004408386ee0022040c373001101fe1b8800880fb0dac004407b86ca002203cc35f001101de004807786ae002a03ac00900eb0d4c005407385ea0012038c2f3000901be178800480db0bbc002406b85d60012034c2e50009019e15b800480c30ad4002405f8566001202ec2af0009016e156800480b30aa400240578546001202ac29f0009014e14e800480a30014028c299000d013e002804f852e001a026c005009b0a54003404b800a012e149800680930014024c28f000d011e0af8000808b043c004403d821a002201dc10b001100e60848008806f0204002403580fe0012019c07d000900c603b8004805f01d4002402980e6001200fc001003f019c001401980a60002007c0310001) (q (ReplayFast.packedGroup 6 0x279412ac3cf08e1093616a89e2842b093410ac9fb04a906a60d4821488e3267c4f2446f85aa0d1a236c4bb0949090668b82418e8e346211ccd29047334ac11cc239048309044f3446982da066a233c9cd08cf0764233c18508cf022c07c4439887210ca02ec05d0379075e4e981d783b2075e0c281d782ee075a232c08b08cb02942114461939a11861da846181ee118605281d888af14c4223c53b0311110e23181848883018c220c09f076910f64d089e48873277421cca5d0ef910ce3bc89dc88630ed4217c09f139110b64e6842d811610b606f80f8881715bc4e542038406102a215c5d1139909de4ee827784e209de500827688531bcc214c6fb0853274c214c16d13a1109e1d9842785ba198a212c0a7084b0234211c31d08470c840c244158d8e2742172c38b05cb0b944ed41d981ba07660718184825f274c097c1d9025f00d40ee4129825e04a60948192882705b40cc44118ec210463b389e8840707f4101c6f513a507d60fa8203840610464ea840b8dfa2742200c7df08031fb40c443ff8ffe111a1fcc20b13a90f9e4de897881d70bdc075c31d069d03a607480eb81d606121f0c6f30e4d0f3e1e783e1922627421edc9cd07b7018c07a43d784da277209ac13503250f562de89cc87a725241e9c46513c90f4601483d193f600b21e7c42313c500a64e4802980520f3e019802481fb03f44e643cd8aee272a12bc02904af00cc12bc257139506f60de89d08797111c4f143c98bfa273a1e3c9cf078b17f433143c383b6274a1e0c9dd078308a413643bf80ca04821dec4bb0c690eee4ee83bb84fe0ee610e826c876f27941dbc1ed076f106c16243b581e627321d3c9d1074f19cc1d3c7070d8d0e960f683a583c60e960f783a593ca0e964e983a5928e267a1d1c9e50747251c1d1c6f3074726a44cf424b8496276a1d0c9cd074316ec1d0ca630b790e6e4e7839b939a0e6e1cd83a193d20e862db83a1812e19921cfc8d7073f234c0d041bb837627421cec8dd073b23840d042f38c260bca1cdc4db0737137c4f44399939e0e662758662872f27541cbc9c70e410e4e0f48210872307d41c8c1e907230d8c1c8c67313a5048633189ce822f045c090c12106c90b064e882c185821b1a1c3c9cf070f193c33241b983722742013c9c9004f2804013c02713910dfe417897886e70dcc6d7437186e237f21bec3731b610de61b98db286ef0dc46ff43758b0616e21b9cdab06e706dc6d643719bf20dc60e68dfa8657193c195436f83da0dbe4e8836f83da0dbe0f4836f83ea0dbe4e9836f8ce61b1219fc33f1b850db619f8dc486d70cfc6e343299ba60ca61948dd486d3385c1b4c3cd1c310d9e003836686cb0f041b2c3b903250d8e37289d2838307044e84361836a0d8620082a686bf198c4e7435d88060642043c9e5010f1254043c08706bb0f040c940eb8b0a03ae07589d286b727541adc5d10e410d66141834a84a309444ed43578cc6273a099c61d026704cc4e843558ba21c821a9c81506a7207c0c4435182da066a19fcdbf067f00146e0433d8bb61c8219bc1ed042d0cc610589d4810f1254043c08709310cbe4118978865b206c196c82b0311043e091810f8a76043e087832d93a20cb60f6832d933a2792195c64703410206040819285eb0e2c17a432587f60c9651f83f68623026c0c4430d906e062217ac28907ed0b0616082f38c360682178c9e505e3260c178c85313390bbe4a2899c85db078c176c1fd04b10bae32482eb8ca60682174c9d505d3059c10542e7895a2722172c38d05cb0e3c171c4c90c690b7e18782df86120b7e4e682dd89d6277216dc40305b710244c042d78c020b5e2f981a085a7115c169c95713c90b464e982d1929e0b462c586e4859b126c4f242c985960b2615f8184858f14742b642c589322792160c9d10583184c160c6750d8d0af639089d484ab09544ed42bb9cc639ca100c2011b150ae61008d88856f08046c342b5840236120d8c1b118ad0ace0d88c54856306c462942af83623142156c1b1189d0aae0d88c4c801f003c5f241f983f22f42154c1f9179d0a960fc8bcc854707e45e542a183f22f220d7c1af17610a7e0d78bae853b06bc5d6429b835e2eaa14cc1af1751006600c8b9e852f00645ce41a7834e2e0214ac1a716fd03b60768b48852703b45a3422f845e2cb2148c22f1655083e1078b1c851f083c58d4205840a2c32143c2051615025604a8afc842b08545754285842a2ba20d4c1a915b109ee0d48ad68037006c557427980362ab20fbc1f7153909d60fb8a9a84df3994543426993c2256a131c9e10d19097e4e4825f8046097e4f9802484bb0f5c12ec487069d096639489d484af12ec12bc4cb005b00b44e441bf837e2742129c5170ad9093e0f181be848f028c123c09f048f15b4123c4bd139108fe10889d484770d1c11dc059069508de30a82378c3e068211ac9db046b087411ac27f049508ce41389788463251c4be4221877e08861e3819284033604100c0011b0506c662481b18362312a00cc1a700332e1400cc0190401069e07681a7834e088200cc1a7003300645a840ed845e03b60768b2e834f03b40d3c1a7166508be593822f9652028e051822f939a08be28d89ca8147028c117c9c9045f14844e54221969a08865b28b5681db03b4110c20f163d03b60768221840a) (ReplayFast.packedGroup 6 0xdc21b6cdef0a950dae6f684c6867f0cfc2a642b38566153a158c2b1099d0cfe1b9836a85670acc1b642b185620cfa1b9c3731b790ace1598dba85630ac46dc437389820de2159c2b306f90ac615883728983367c2aa42b39b3a155a158cd9b09a1074667981d0855f158429c42ad8ac61562155c5650ab50a862c0857883d7161c0f542998aee0a6665e857e852332542c741b1836214f2147c2b30add0a1e1588570850b0abc2d0427b855a169213cc5ab04f330d4155422f976e0a82107cb8f0531025604a822e840b08141484095812a083a102c279051d025604a820484f30a1c13ccafb04f30a1413ccac104f509be13c826f84de2a621e9c3d309810b6616c85298a52276a056c0ad1395177e1d985de890b06d4242443189d610c2325c4c913950f861f089d4867b0cf44ea4445888a278a013c0270059077e0ef89d2892b12544f246498dd2274a319c72713a918c633589ce8c5f19a44e7462d8cca273a314c667139d187e39589d48c3b1c8c4ea46158dc2274a306c6e313a509ce13989dc8c1711144f14605933227922fdc99713c916ee2dd89cc804b00944e445f98d8227422fbc6e713a517d636489d08be31b1c4e845ef8d8627422dbc5b7139917b63bb89dc8bd71d644ed4497892e279224ec49d13c917a63be89dc8bcf001c446420d841a2752109c21313a9113622689e28897112c4f145b984162752108c21113a916d62dc89cc8aeb16d44e640f781ee27322b6c56d139515ce2ba89ca81f303e44e6427184e22772153c1b5054d03d607a89cc89e715cc4e5402b80562722011c023139106ae0d584f28bcb1d6c4ed45e38eae276a0b1c75513b5055e0b181568bc305cc2f0c68513a102ee4e980bb817202ee05d86e68bbf0c2423d45dd85060fd225fc4bf139517563ba89dc85a70f4c169c2d313a5173645b85cd915606822e2c1b50f85170e0f185c383da170e4e985c3928e27922e0c9e30b8327942e0c41b0b830b342e0c3df089516fe4f185bf883611220abc1570a1d1076179863c879f10741e745bd937608ca2d8c283068d09b6032826d89ce09b200dc01b158516ae62c8c5a8b4b316462e45a198b2317a2ccccab195d165e6558cb08b1f32ac656458799a6335a2c0ccd319b115fe6698cd483d707ac673457983d633a22bbc1eb19c913462688da4899f133c6e644c7898e37d2262c4c51c09130e2618e0c8ae33164630456f98b2318a2b5ccab196515a66558cb48acf32ac65b456599a6336a2b1ccd319b915866698cde8ab707ac675455983d633b22abc4d11b4d15562688da88a9f133c6e7454d899e37422a5c4c71bed151e2628e068a83130c707453d98b2319229cc1eb19dd12e625c8e4e803300645f144b7896e38d2250c4a11c79003e0078bfc8a5f1954297c64b0341107620e89e283b707640ed452d814a065a224c44913c514ae31b852b816a18d2294c7ff139514164e7850589be14163338505816e1412218c9cd08630194218c4e70861146e051851a8a4f207422b452589762722290c9cb0a4318dc290c6af0aed146e34d851b824e0642289c1570341093e12789d08a23078c109450f81720682283c58306c514160b181a08a071f6c1a9450188d614064f1850185c214061c5844489ff02ac27fc0af06c513f64e884fd8d0613f629886c489f7273c27dc5ff09f7138c26f44f986ba13e601e819689ef019426f44f581160612278c57d09e3160c0c444ef80ca13be27184ef89d613be1dd89c889db07bc276c70f13a113a64e884e9834213a617984e98d0e1b1a272c60309cb17f40c844df8cc6273a26dc9cf09b7191c33544d5939613562e984d38ada134e205842d8a32115a14bc9cd052f10b414bc0f904eb039c0c241f985e61b1a0fbc42313c906be5ab8b60801f003c00cc1f9003300640d7cbb51781006e00d81af83ee06be13781af950a06be54181af84ea06be54a81af93ee2a5a00cc1af0033006414bc295052f2dcc14bcb71052f0a5c269cb8b09a7288c5c641eb89a607ae4e981eb89aa07ae4ea81eb99c607ae0f58ce089a7134c26dc9e509b7338c26dc70d19c1135667184d584063382269cce309a707d467044d19b4213460da8da2899f133c268c9cd09a3372c268c3131b91133e6e584cf90663722263cdf1098f001c6f944c59c0613161c78e0089873824261c0091c1512e672484b99c9612e625c84c192a2274a25cce4b09730f4c72444b79c5e12de4f184b7881238c2250ce37094338e4250c4a1079f0f3c4f244a18942278a25ac16d032d12ce18784b3862625f2258c50b031112be1b282cc81e72734079c0f701e703cc257ca19095f0d1c257c34b095f08ec257c055095f01bc0c244ad9a2e12b639a8d1888cf17f431a404b80a2012e027804b8096119a255c5fd05c912a636289d0894f115c4e544a5878a273a249c9d50927059c24944a3800a06220bec67902fb05f44e844a19c6e128620e8e38893f396c72e449b81be126e07382c883bb07744e94499806a0612223c571139502b64e480ad895e02b62b880ad815a111a249c20b13a9124659e84918a7a2cfa242c0a7054d120e5f384838c3a2fa2240c61913d10e3e1c789e288ff277423fc77908ff29d43bb447985f611e6183818488ef12944e44473814611ce04f8473939611ce4e484738a6e11ce25a857084ab))) (q (q (ReplayFast.packedGroup 6 0x984121cd3104870614121cd2b0487090c69446c19ba61b066ea86c1863e1b06191818482e705cc360c16d06c51afe4f286bf83d2274a35ec28518e11aee2fc86bb815e17c221ec9e5087b20fc21ec8db08791ad668b86b5843e3462054c0a90d69120630b84808d6b026c25446b3939a1ace0ec80f88d170a34345421b84360d9a10cc219054d085610a89da8d632734358c4e30d6314542ba403f807e08d2356c9e50d5b07d424a46a783ea2792297cc190a5f14bc60b46a393b61a8e140824a8d2b386434ac2211c2d1a466ac86919aae1a4633786918ec627a2098cbe9026304c45f3430d90760c32060c4f3017b030405ec0bd030904d60998134873b06cc1ce46678c62199e26d8666835713840d5c79b03551a3e051868f813e1a3e292856c81cb2dcc072c0e516e119be6ac866f8ed2355a041c1bd0107020c0e043b987722772090c68f02430484337c9cf0cdf19bc348c9e30d231744348c9cd0d2317fc348c9c90d23027c1ae468f939e1a3e3018121939e04862ed81218ba204864e68121861e0486090868f93ba1a3e26f868f80ca1a3e14180f2824310c4090468d939e1a3632786288d0b1ccc342468b93b61a2e25e868b8e66058a344c43109bd1a1e1a3868786961a1e03682c88d0b028c342c09f08ed1a0e0db84b18a3e12c2335c2bf0cd519f639885e68ce30dec338c383032519be2ed866f8ba219be4e6866f861e19be33786718ce219f64e4867d813e19f61da867d80ca137a33dcdd30cf719946ea46799c3219e61ce8e168ceb17341714671939e19c64e68671861e19c6331867193ba19c6141867181e619c603284de8cc7139c331466590921992337c5fd139d19b606e866d83b219b6164866b869a19ae02f844c8cd30d34334ca350695089611283668ccf193c0d04665908e062232fc06d0309196e69d865b9a6e196e2cc865b9a9e196e6a5865b9aca196e6b0865b8ad219662b386599b2a19666c986598b4a19662bc86599bca15c22b1c28301e511be144846e80ff01fc0c944bf879e1122020c041097f12fc4e440898112158e05081848a23108422444d188461346164834c898f0b844f144c593961316264840a898735146af44b79a8a356a250cd1d1a5907460e88d328533347469941e185320782102c29904090a4663e84d084f709ec148437d98fa0a4213cc27918d90de66018c1c8547300c611422f97b62fb2107cbdb17e507ae107822e83a7158c0e8c1d103a7074c0f5c1eb0547131c13dc4c504f7130c13dc27b053712dc14dc4a105370df414dc37905370a8c14dc1af0535025628889d48037006c04a429380360a4a076c01b01d916ae00d85aa8ac7006c2b141d1803607420e9c01b03a507ae00d81ea898f006c26344c580361312261c01b098509ee00d827a896f006c25b44a1803612821bec01b06f90de600d83788547006c151429b80360a6a0d4c01b035106be00d81ae8b2321442c8465591c6197a0d3c95d0d1d03b607681a68b5703b45bd4293852616aa0d4c1a916ed025604a8b768b5702545be41af812a06ba25cc4b91ca907ce70f81f28aff38740f9436d86da38522b8c5711c290cfe19f857e8adf15bc2bf45a5867e37722d0c56f1bb908066b582008ad735ac2b545999ad215aa2cbcd3f1aa5163e69e8d528ac334fc6aa400b8016349a2a6c5611a4d0abe2a682ae8aab15342aa454b8a9615522c3cc771919160663b8c8e836330b40d84377985e06c2007c00f18290a7e0078c12852b0a5414f41a7834e0dda0d4c1a916b9025604a8b5c8aef396472e426f952e09ba1b8ca9706e10dae1b58e1285670acc2bb457f8566377a2bcc2b31bb10ac61588dd68aef0ac46ed4095812a2d0a076c09501d906a604a81a88973391425c41f39c4a07ca1b6cdeb06d915c66f4836c867f366419f456f9b2e0cfa100cd7f040115ae6be8200857335ec15c45699af20ae215bcd77056d159e6ba82b6856b35cc15a45659ae20ad22b1c5631a5d07460e88d1e8ac7074468d400b9a0e002a2b0cd05001507c668181f08ab734040f841e599fe07922acccfd03c9078667d81e08aaf33e40f041d38aae074a102ccf503a5074610281d08aaf081467b42af99a20aba2aacccf055d0ab666582ac85573324155454f998e0aaa150ccc3054107ae2a781ea853332fc0f54205840a0a622a7c2051981153665485668a97329c2b34547994a15a22a0cca30ad114f6650856a8a73327c2b544d1993a165a267cc9b0b2d131e26385988523325c2cc4205840a0a42263cc99040b081463d44c598fe08161028c6a8987081463741b1988e06c2147cc45051d1306621828e850f30fc143428598760a1213dc4c104f509e661b827a840b081413c44c1987208161028c1a896f307c102c205180112866028205840a2faa1becbef040b08145ec4379840a2f72154cbbf05510a965de82a485470de4151422f97720a8a102c205045d0de61028bba853f2e6c14f437797320a7a14ecb9705390dce5ca829c85370dcc14d420f97220a6a102c205041d0dce5c98205840a2dd20d7c20516f103b607681ae85270a4c0d7420596b608161028b40835308145a2401b803606a215dce61057509be541826e86e32a1413741f3894207ce0f984b686db0db42a0436b86d6130a1b6c36d0a8d0dae1b584c486db0db41bb436b86d6) (ReplayFast.packedGroup 6 0x1e9423bc42908ef11dc3d5c1710f571d5c3d5c0590cbd1ea605187a98a2e065a3d3c9e50f4f16fc4e847a593a21e9603b87a582de1e960df87a582661e9609486368f471bb43d1c6f30f4727443d0c41b13c91e7e27589ce8f3b028c3cec6030d5b1a6c0cd465b93a2196e0b7865b8336196e01c81be87eb0fdc1fac3f50cb70ec41b2465989da085a265c32d0b690206022808088ef10a423bc9e508ef0d943564377863a0d32159ce110567132c32c429b9c220a6e265865a8487132c121ce1104850a5626582b283a711dc0e9c29503a506c614a81b188ee0a6a007c00f03610aa6007837680370a5400d4293852a0a4a0d4c295035106be14a81ae841f11dc10740ed81da0aa22d5c2950b5515be265856e83a311dc0e8c29503a10cfe265833e86db38441b6422f88ee08ba2b8ce110ae10dae708836a8b43132c2d04579899615e2158c4cb056109ee23b827b852a09ea3cdc47717bd1e6623b8be0803300645fd40bb89da02ee17980bb81762742189c3130f330c3c4bc479588ca2792055c0ab0f2b04b40c442e185c214a23c9c40913c51e460fa879193ca1e4637d87918de61e464e8879185da274a3c7c9cd0f1f13c42dd464d8c9a1e3e32189e88e6f05e41b1472f88a611ea048c45301230c0423d4081812202022f0c9cb0bc314542f0472793a61c9e306872794da18522f0c4bb0ad90e1627589ce844b1034112c38504490b1e4e582c789760b1a25bc72f0b890a7e2b2829f856a086e35a84b6807700ec0c94207929e25f20bcc179040f17844e9400f8032003e14f800f97fe003e007820797ce081e5138be881db0a54076c0ed040f2e34103cb8b040f081c10d46b59ada1ad639b8d6e899736d4265c2d91b6d006600c847797aa11de3018bd6852b272c14acabf052b132c55e400f97f2003a10dc5ab0529040e35a81038e4e276a03fc21b00ff101403f41018206040608084768e030194380427384e627223c6c4c90ad91e2e25d878b8bfe18d23c4c0e70f1316243c4c1850f1306dc1a947878de61cb23c2ca39089509fe13f89da8dff065c37fc6ff02e510be59e842f817a2cfa10dc9dd04370b9410dc07f04371c3410dc63f0437276c10dc4bb0437086c4e443b9850209ce1dc89dc84a317fc128c42f09c9087668b821d844e3462047c12506cd01fe4ee807f85ca01fe386807f8c7e01fe4ed807f899601fe25d807f850201fe4e4807f87fa01fe031807f843a01fe139807f804601fe128807f811e01fe08c807e8d47276c351c4cb0d4712ec351c6a30f0b08744e441db83b6274a3c1c6e3037d1da60c187688773018c1dc47818c061e061e4819a8ed310143b4c1870ed306043b4c3d30ed30d443b4c19b0ed3274c3b4c9470ead0d7e4e9835f86560d7e1af87698ed21832257c4af13c91dfe04f819080471324011c9db004712ec011c9c90047027c011c4cb004712ec011c9c900470874011427f84fe1dfe18583468efb0b643bdc30b0b611de624483ca8eef1fe43bbc7f30eef182c3bbc38b13b5086e092821a8eeb115c22347738bc21dce339819a8ee3274c3b8c32b0bed1dbe22c81928edb17fc4e444ed83ea13b23b5c2f30ed71a042f8476980ca1bfa10fc21f13b51d9e1c786348ecb107c0df476182321d860b781948eb327943acc4050eb30d943ac475d82ea1d6a2e0c9e50b83106c2e0c2cd0b8317043aec4050ebb1d5c3aec3650eb704640cd470d8e1a18f23acc2cd0eb310d41fe475793ca1d5e20d875782de12ba1efc2cd07bf0f7c1e5409d8aea027604e85b48eab089c125475382ea06621c0c3810e8f105c1e5439d879e0f2a110ce190443088470b40bb8b8602ee0f180ba84430e741104513905e144e28989dc8e8734ac3a1ca331a511d0668b8741845a346239dc9d50e7707b4108470b83c608422c2cb730b0b16145b846bd85421af661086bd899e1af635e8c808a2709fc39c43a583220e9630583a58c061c2a05dc513017702ec1d2c3a50e77057c0d047398dce1ce641383468e6f356439bca3b1aad1cae08d81908e53234c12a47279a2e1c9e39e8d188e4b1cec2f342679ab2099e6ab826784ce1c9612d89e68e4710840de4721914a1c8645881a0846f2fa411bc23717cd08f6695823d847a34a238bc0650e2f1b9c38047158d66274a386ca610c7d1c2e1c786348e1334c46a34219880e0862383c1d90df901ae4e7806b8d9201ae26f806b873201ae07e806b80d610c2301c603139d1c0e364870389be1c062d983b48dff0ed437fca2301fd1bf607e86fd941a03e227bc4f7076901ae03584988df318fc37cc6350df322c417946f782ee065a37ac2ff0deb0c5c0c246f1929a1bc64a186be8ddf07a44f241ef8b8607be0f781728a2702ec28942659ab209961328d568dd3028c2db46e790661b9e41886e7939a1b9618589dc8dc708dc371c0090269196614c86599a9a19666b386598ad2196625086599a9219666b186588dc306dc0c446c3823e1b0e08d86c38d86137a36dc94713011b3e6e986cf90863752364c06509bd1b1e2e189808d8b0eac0c946c389c627222d2c28313b902c605884a889db13b44f242619ab209861308d56848734dc121cd4b0487359c121c56904873654121c5a5048715c4121cde5048715e4121cd930487159c121cd610487358c121cd590487355c121cd470487)) (q (ReplayFast.packedGroup 6 0x272a10cc2cf04310e061c089e28f9f138c4e746638cc6273a087c4ed021d181e30387ce8ef30ec43bc46fd8dfa273241cc421030920de4a383628943351c250cd49094312846a148358de6205a418c9a512f9203e0fd880e9043125c410ca2d09390e561ca882185aa182a3e7c7310f9d12b608184ad895a277240dc5d11037145c2ba4477806a0b22235c79308d711ac23bc3d3130110264e684098ba615d219dc2d906770cec204c4770813269c204ca79081321dc204c9bf081321cc204c9e308130b54204c4370813102440dc81b10432084418c40312f520864e8882193aa20864f2882187a6208616288218de220860f4882193a620864a78821904216e2083c9cb020f276c083c4c9020f1314083c5cd020f15b4083c457020f041c0b14821939620864ed882182ce20864e788218992208626288218ada208622b88218bde2086083882185ae2086455816290371cec4f24783879e127223bc47713c51c564ea87158bb60af223bc9cb08ef11dc38ac9d50e2b176c15e447788ee1c5638a878393ca1e0e0f6878383d21e0e4e8878393a61e0e201878393961e0e16a878393b61e0e204878385b21e0e16d878392f21e0e4a7878390d21e0e40f878388ae131238ac4090e2b100c38ac32f0e2b277438ac9cb0e2b0b5438ac9db0e2b0afc38ac0530e2b0b6438ac3410e2b1e0c38ac4410e2b1c5440dc9c910371b1c40dc2db103725e440dc0a3103712f440dc9d11037251440dc8691037207c40dc4570ae51e0e2018783881208ca23bc2d508ef276c23bc43708ef014c23bc2d908ef206c23bc82108ef101423bc9cb08ef084423bc21708ef176c23bc4c908ef102c23bc56d08ef1cb423bc0a308ef10a423bc4770f0722dc3c148218812208621b882186762086162882188d620861e9898090370cf44e5481793ca205e0fa82c48c672754319c6fb0c651c5611987158db61c52409c2d513b520460b382bc8e0f319c383c17918d10c4638389cc8247048c188c3110be9203e20d82cc804f12f4013c4cd004d158e18585629013027c40444a19a8212863a184a086430c84407c479101f0d1c407c34b101f0c74164480d89662036199880d87a60b12405c5eb101729d42f14563900e158a404c9c9101312f4340480780ca137a402c2f30c6d1a1640c897c8d03027c340c9c90d03139c342462d80ca18b213ac0df04e91836195860d8c1a1a063248681929a1a0634081a090070ae4401c7e31007364c08fc567023f0adc08fc6b51ab902e608d80b9823e02e633189c8816b02d405cc0b90c61199640c820686470c8c332c31f0ccb1994401c003030920064e98801928e17da220c44113991ffe0d087ff928626023fec5d10ffb14542b6403f807e276a170c9e305c30b8430547fb939a1fee2e886b086d70dac4f14159806206120a9c15302b3056423841238be2048e09185f48ff3209c4be47f793521b6a307c0650c1f018c307c4df0c1f183c4e447f5939a1fd61da87f581fa1fd618c81d88fe300240c9405b8c16016e02d844a8bdf1324287c50f0e1906b64e681ad8e2e137a036c3cf00db06b42f7405993ca016620d805982e201660b7805980da01660c2805980b2021a2ccc2810b330e2c1fe433f8b320cfe6b2833f8ad20cfe6ca833f9ac20cfe2b3833f9b260cfe19f87f19aba1fc62b287f19b221fc614a87f186da1fc66f387f186520ac2181c40706070b2c181c303090b08a424247ef96e61fbe5b887ef8b0a1fbe07489d28f77064c3ddc37b0f77105c2254015939200561378015802a0dc23cdc45f092d0a96152879a8e8f0dec3a3477987061de6202808e8c071de41fe422b8f762732047c22b011d0d9e30183678bfe0d9e1b387ef845627223abc3830eaf1014225406d82de01b64f2806d883601b63ab806d80da021a116c22d1391194660c86518ca2305a3f1cd950fc70cfc3f1c5790fc51d463a88d2a8fd714640c4448f891e0d223f3c15f05ad08361a4820d891e08323a8c7511a511d0608d877e82071d04081c10313911f9604681848fc737942b8409b8ada026e04d840a8fc330643f0cc170fbb19443eec15d13a51f664e887d98bea1f6653785ee8e47269c391c4ed0e47170c391c1e30e47043c391c9d30e4708c4391c4ff06a502f605e87228faf0dec3ebc41f08951f564e587d588161f5653284468fa70f243e4436b871a182a0f9cde503e707cc1b5cde306d5104630b84118c32104620882f28fa338843e8c3690afd1f3e45b87cf91ea179a3a6cd2b0e9b1d3469440c5818a17ea3e6c4810c7d143e31a850f8c62143e45b850f9156143e0b4850e8f9725f43e5c9790f971bc43e5c8f501751f260b38634894714cc25147c783c6085a3e2c06509bd1ed618387b586261ed60ec87b591ee1ed63e184568a3f147c3da47b18f6203f2190c2bf06430c841a447c393a61f0e33982d08f83123c1fb47bf93c61efe15f87bf88320f2a3dec3d312f51eee18580f28f7305c43dcc423010d1ede2c184008f6b115c20547b386160ed23d8c30703b11ebe3c987af880625e23d6c17903291eae05187ab8c061eae34d81908f4f1bb43d3c6f30f4d128e29f84a3894602f23c1c1670f0713b43c1c7810f071c343c1c6af0f071e0c4e847a58dda274a23bc4ed08ef059c23bc63708ef18d423bc6af08ef1e7423bc9d108ef) (ReplayFast.packedGroup 6 0x1dd242ac40110ab21540c4487b88ae1f52418c0e31063108c418c1850723106416240df89da037e18780df9062037e4f280df8722037e0f480df81be21ee168887b8dc211e235fc94f0d7f251435f48798a621002434c0a310d1091e2ed82478fe6091a27ac0a509e91cf625e87fc845b1cf4116487388461272420c3a910830ebc0c94077939a01de417884080eb01dc03ac07510e715dc439c4b910e71a542bf48719b1e21c61468d8c90db16e4436c21710db13b439642a7879e0f2a114c229054d1f9e31a87e78fce18da435c79310d7100c4bc48698a2e0642433c5df13b921961e78865871e112a387c6290e1f137c387c1470655049e09389ce874327341d0c57507431c3c1d048639a62218e2b388639a9a358242fc38f0c151c2e38589d490bb26fc4bc46bd93a61af665c86bd8ca21af242dc9cd10b720944204859894613ca42bc40313c5215619684b690a72744429c1c110a728b40dd47c18d4e1f02415c1ed0c3d1e7e22884ae8e1f20ac27844878f3e27720fec02d03fb27ec0124159890e0ff2030c06f00c301840ac41f583fa07d60fa870f93a21c3e38789e481832744060c1bd018121463738851861e25e2307c0650c1f183c428c32b0c51213e093884f8bfa066a3c8c2090f231e4412c46a784121a9e15e86a78c3e1a9e53986a6909b202c4ed4845939e21162ff8662908313ac2ba483f8ba21cb2419c365106712bc419c05f092d14b629684f490270b54409c9db102713244e543f587ea204e1b28813947e0fea32fc05f0cbd13fe27f81888f9b20743c747cb93961f2e22b84f281e3019407847a18dda2742159c9bf057909ee25181bc81e320cc078c0f10ae906be16f81af861e15d2049c1df0127024c1e1400f8206003e00781af81da06be14981af86e606be15281af97ee06be00c81af985206be26081af98ea06be2c081af8a9606be2a681af981606be61281af850e06be63981af991606be2a081af855a06be2ad81af9a4a06be5f881af980e06be61081af850a06be63881af990e06be29c81af8a9e06be2ac81af9a4606be69d81af8ac206be0d7827b83d609ee117827b86f209ee13c827b990609ee267827b854209ee2ab827b9a4209ee69b827b9aa209ee2b5827b8fde09ee0c2827b84f60ace13082b3840a0ace14d82b385661c8e6a187238e8635022b1c4570ac727442b1c4a30ac704a40e042e3826a0702160c45705831c8c4e84157902a055e4a2897c80ab055c02ac2e300ab277402ac9e300ab1a7402ac69700ab1e4c02ac8f500ab201c02ac56300ab275402ac5f500ab0154160c2e5139501564e6805593c6015622580558c16015602d8055879e0156253805593a60156160805580aa0d8a2b1c69d0ac70b8c2b1c9dd0ac7055c2b1c5630f43176c4e545638ac62732073c9d301cf0504073c94d0ee1015602a80e78dfa039e07b80e781161bd202ac9cd00ab037c02ac0e700ab1bd402ac18500ab01541da46538bb6272a253c9cd094f1184253c6f5094f0c5c253c08b0621055e4f18157894e055e34e81578d2e055e3c9815791ee055e47a81579396055e2e881578b9e055e2e3815793aa055e10881578726055e2fa815783c6055e249815782ae194e1e786538892194e225865385aa194e1c7884082af27440abc9e502af27540abc9cf02af17c40abc4a902af20fc0abc55102af115c0abc6f102af18c40abc1570ca7194c3d0c7cd0f4321142fd471b9026182a253c4a70e37275438dc5d1139517d638d85f589da0842253c4a70beb08442fac5d11395129e34b84a78d3a129e26f84a78b26129e2d384a7939e129e47b84a789da129e28384a786c6129e4b684a78b86129e4e884a7894e17d647a85f589da17d625485f58bea1e860af87a18ee21e864b287ca8a0f274c283c94f0a0d0b064a682c1928e0b063d082c090930b944e5476783b21d9e0c2876793a61d9e06f8767928e1d9e379836285c71e4c171c69705c71a74171c8f505c70b8c426451193c6144615f851085c72124171468988322792171c9e305c7213c171c2e30d13046c344c19d0d131a243b3c60b0ecf0b944e54689857e1a264e586898ba21a264e686898d121d9e26f876788f21d9e032885285c72144171c9db05c7278c171c76705c70afc171c9cb05c71744171c2e310ab273442ac8ab10ab273c42ac35710ab199c42ac06510ab10c442ac7b113a5214e01a80fc8ecf182c3b3c83b0ecd21464f1885185aa21464e5885185ca182a427c9e3109f213c428c9db10a30b54428c9cb10a30b94305484f909e214626489ca909f2754427c211109f13b4427c399109f1a24427c6c9109f2734427c307109f03f4427c493109f273c427c70d109f18d4427c50f109f0544427c38f109f1dc4427c05b03b1213634e884d8cc62722424c849109b198c4e44849813e21261cc89cc908f0d24423c05f08f1210e23c8460852f1acc14bc297108720dc4e9484185c6276a3f2c0a70fc905fe0bf847e907f0b0441fc4ed042120f603882708f33059c2dc46898d12273a2e0c5c113c519b633689e28e071b9c381401980323042308c019181d03b60768798824f1844093c12713911e2606f87888ccf199c4e7466b8cd6278a407c80f13c9206e40d89cc8eaf1d5c4f14393872627523fec7fd13951a8e26486a2844b0ebc112483b8992)))) (q (q (ReplayFast.packedGroup 6 0x36607e80d9876a036607180d9860e1132016c523005b1434016c0d9005b273c016c517005b1474016c0a3005b054c016c6e10059010659e80418a7e2cfa016c111005b0624016c1b7005b12ac016c9c9005b0ed4016c6e7005b11e4016c97b005b00cc016c94d005b0634016c361005b00b4020c9db00831334020c401008317f4020c4db008106364bd818d824e063608d818d831a07fe2f7871a82a7145c0a9c0a302a71b8407e404193b601063038040829b0bd40a6c2d5029b0a242474137895e04de20b8192822f155c44140e1929a1732020c5cd008301040d040dd945e127206cc51701b3053406cc50d01b3148c06cc9d501b3054c06cc9a901b326fc06cc51d01b3028c06cc9cf01b31b8406cc9d301b303f406cc0e301b3037406cc2c901b30364070c0e1022f272408bc3b5022f0c8408bc77b022f1b9c08bc479022f0a3408bc289022f0a2c08bc27d022f0cd408bc97b022f06dc08bc419022f276c08bc3d3022f062408bc391022f127408bc137022f07fc08bc5e9022f279c08bc735022f17f408bc25f022f045c2f7415390a20b420a6c9e3029b0dbc0a6c8f5029b1a640a6c9d5029b27940a6c9a9029b148c0a6c50d029b028c0a6c3bf029b0f840a6c947029b19940a6c231029b1bcc0a6c55f029b15740a6c5db029b12cc0a6c189029b1c5c0a6c62d029b11bc0a6c387029b06840a6c9db029b24340a6c153029b0e8c0a6c14d10150efe34c83bf85ca0efe3c983bf93a60efe28b83bf81460efe22283bf857e0efe16583bf83b20efe37080fc86df27541b7c9e506df26a41b7c31305a3145c168c0a305a31b841da425786f209e20afc9d102bf25142d04111929e044640c897a81bf274406fc45701bf245425440418e96202a014c5170053028c014c02900830c3c020c3b5008301941e240298a2e00a60518029805201061da804180ca0f12014c69b005300a4020c065078900a61df80298d7a00a6383802993ca00a6373802983d200a64e9802983da00a64e880298ce600a627680298a3a00a64e480298a2e00a629180298a1a00a6051802981fa00a606f802985a200a63788029831200a6091802988ae00a60db802986de00a623c8029879e00a6085802982be00a60888029806600a6333802984ae00a608d802986c200a60148041805a01064ed80418e8a010602087318f2e1cc6457875e84af278c12bc6f904af204c12bc2570e630634224470781461c1e4d287078e0e1cc64e9873184621cc638b83c48e0f1af4383c3bf0e0f145c383c0a30e0f078c383c7070e630ed4398c06507891c1e4e88707934a1c1e27687078a461c1e286870786261c1e25987078d261c1e35f85a18312168622b85a08d7b0efc35ec9d50d7b080c35ec9bd04b1058e3988162878b0f144e745a1922212a2250c7070d79040e08184a0854b2ed4152400f90e2003e5da800f8e0e003a19fc871067d0a6e438829a848721c412141d38e0e074e5da81d38206074a0d8cbb5036107ae5da81ea8017040c005456f90e215ba0e8c70703a32ed40e8429982060a622c3c8710b411536081854c84f31c1c13c421d843a161e38385868b031c1c2c0c21d0b0122163838c709107040c690488190e2364200cc019185103b60768bf690ff006461548638e0e31ca418c70718e920360818d228f6b040c692478590e2364a3b3c8711b291d3e0768bf4877f0efc3a7c9bd04210efe1df874f80ca0f1a1dfc517077f028c1dfc3bf0e9f0c3c1da43bf877e1d3e28b874f81461d3e3b3874f8dce0ed23a6cd4b0e9b34c43a6cd670e9d088e16782228e131d34384476787a625f21e8c78508910e464f28391860e0e461c8847883fb004c0fe436193920d8601983d08447088c1b046e180ca12921dfc517077f028c1dfc3bf0dc30c3c370c3b50dc301941e343bf84220efe05183bf877e1b8637386e18e020f1a1dfc9bd077f145c1dfc523077f14341dfc0a3077f25f41dfc979077f1e4c1dfc699077f1a4c1dfc3bf0dc3278c370c3b50dc303f4370c2fb0dc30c1c370c6e10ecf1ec43b3c9e50ecf1d9c3dac9d30f6b0f3c3dac41b0f6b10643dac7a30f6b27443dac7b509511ec64f287b181ba20c21c8c42307211d9e40684488dc32514370c6e10ecd08563d883b480cf019c10a47e390e21f8e69d87e39a6e1f8e6a887e39aca1f8e2b487e384021f8e3f188638536218e6c988638e46218a41bc41b037d14b629681969007080c30e474f9a8e184643886108c9b0b54326c2d90bc50a7e261829e8c23358c40144ad93a612b60bb84ad93a612b606e83c2894f2734253c4eb0b6d10be032842f89ce10be25389dc85531244154c42f13a107e60fc89d084830cac120c74f0c99087600c821d98620aa200cc0ed0033006410ecbf5043b0874120c9d104831844120c13117fd0876076821d803208762418bf4820712b4081c9db0207040c10ec21d13b906e625181b881db2ed4076421d8482087610e89c88fa30c3c07f47758fa212e22d2c82f0b4b169439c464793a6191e38288368c5b145c316c0a30c5b0ed4316c6470c59033e067877581aa1dd243ec6170c7d005e1378017802e0dc2323c647139d19f620b89e4889b0374226c1d9089b0b24226c419089918e631c867d8cfa0bca3a1cd3b0e87353c3a1cd510e8735043a1c7431a691dd64e587758802) (q (ReplayFast.packedGroup 6 0x20cc4f2426f84de278a217c7b31399036618780d8819f035c067413f89c610ba073c13f01cd0c5e31689ca84330c5c10c43d187a2278a380c82113c91b863c9885e8d7b1e644ea46b58e8e278a112c125044908f64ed823d9a8608f611e874c8d3711e435946998dda0962349cc810d27301c2b246858c5a1a162b686858fd2128a33ac6f304b10c8e6e9832386463752332c4bb0c7d18464e586118c5a18462b686118fd2115a154c611055119066a786418e86350a05ec04d017b080c05ec6fb017b10a405ec0bd13a10c3625181c085df2794177c53105df115c177c30d05dd18be0bc862f834a07e22b4c5690ecd156e2ad87b4866b351c19a426584ca1f8a316c4470c5b299c1e6460f8bb6183a094c9d1025304a4316c7650325086605282188c2b14fc0c444d789ae273a308c1b500832cf4020cb3f00830104308c5330311135e17584d789ae18ba307c6fb0e59181e2ed82108bd3027c2f4c11b08d116861df8378835306a45ab456b888227721b9c3730f69159e08a856782ea066a28ec6db13a508062b582018402147635a8d6484c32774130cd6f04c1047e33d851c8023047c008c1d300211596610814c8ab301942acc5a908c1155e4e785578c52155e52d86308373115c0dc454589be150e373870086e70ab42ad4285928625f2117c019045f1304117c831045f3224117c21d045f1504117c2af045f1534117c74f045f16ac117c373045f0a94117cbf1045f3034117cc25045f0a1c117c863045f3214117c539045f153c117c559045f2034117cd3b045f1584117cc07045f3084117c285045f2214117cc81045f133c117c2a1045f155c117c883045f34dc117c7e3045f3544117c361045f0814117c37d045f09e4117c379045f08bc2a1c1eb0a87006c2a1cb3d0a872cfc2a1c5430a8b151434842578036095a206c94313050a7e206819080231e14008c29f00211576286897880df01a4037c06f01f108c64a382318462157616d855d8e2e15762ae819084cf2774133cd6f04cf099c3f1455f86e60a92130c2610fc5157609384de867f351c19f452389622722016c02d045d1476308851d8e120622103c815040d1436373850d900e0ed2266c1450bd112ce0ad81928537165c14d448f876a123e359848f8c1e274a0afc32502bf057c4ee425783d6095a1bbc2fb06ed095e1028257845e095e12b837c889b0a94226c373089b0a74226cb8d089b161400d43e18ace1e121dfc1eb045d00a628e8029939200a601483bf93ba0efe03183bf8a2e0efe05183be877727741ddc06307770c2c1dd43c58bb616e21dfc30b07690e8e40a83a28773324c1dcc6b919210e8e4a28982872f0eac1fe42c38bb60b0a029c44b00a7014c1e5437186e227521c8c3b913b90e1e2ed82c286e3176c1cb41ad835a27521b7c1d907b5096e40986a2836308740d8c5ab03630dcc0d8c2a5036303b40d8cc0b036321fc0d8c4c1036320c40d8cc89036315540d8c54d036334ec0d8c5610363006c0d8c1eb0363083c0d8cc07036308bc0d8c2a303630a140d8c885036332040d8c4cf03630a840d8c5570363220c0d8cd3703631f8c0d8cd51036335640d8cd5703630d840d8c25b036308140d8c00d03630df40d8c1b104f10b0e4d9878684df1084137c2c30795019e4ed80678586019e03383ca83e70b641e54011910200462bc8011856207ca006c9c9001b0dc4006c26f001b0034008c01113cd0d8614c83619a9a0d8608183359ace0cd200bc01713910cd6100861085eb29cc30f42d18b422742159c38b13c500a601482b3861e0b42145c565110109f63ba849e84bf153c0ffc559101906b62ed82b2831b2dcc0c6c27516e105864b381618da609620afc82310b905361428884805b006c0f5402993c600a6014802d8956273a014c02d00531474014c5170053148c014c50d0053028c014c029029b0f240a6c167029b18c40a6c9cf029b1b240a6c0fd029b0ed40a6c307029b05340afc79302bf057c0b0c9d302c3136c0b0c64f02c319d40b0c9db02c30b54222415f80b607620a6c307029b1b240a6c703029b27240a6c97b029b03640a6c3d3029b17bc0a6c9db029b057c0a6c9d3029b04440a6c189029b06dc0a6c4790299057e4f2815f83d21ec20a6c18d06c100a601485b881b31b9c06cc31301b32a044bd4029805a00a601480d98d26036647a80d9829a03664f280d9866e03664e880d9939e036606c815f93a6057e376815f81ce057e4e8815f93a6057e376815f8a2e057e291815f8146057e370815f85e6057e07e815f8f86048a06cc79301b3145c06cc0a301b31b8406c414d8052053647a814d8d26053634c814d8f260536016814d8a460536286814d829a057e3e3815f888a057e0b089d2829b26a40a6c9d1029b1bec0a6c15f029b1a142d0402980520536016814d8a460536286814d83fe05364f2814d866e05364e8814d939e053612f814d93a60536088814d8dda0536339814d8312053622b814d89520536085814d8a2e0536051814d8bfa0536370814d876a05360d6814d8626053610b814d90ba053638f814d829a09f626289da84bf279412fc02d04bf07a410b41ff935207fe42882d0805b278c016c69f0059058616a816193b6058616c816190260586333816191560586320816182c2202a0a9c64902a718540a9c3d3102d) (ReplayFast.packedGroup 6 0x9be144826f80ce09be0ec826f81fa09be16a826f8042092a00ec9cb003b274c00ec84f003b0b9400ec197003b101c00ec19b003b15b400ec40b003b18fc00ec635003b14ec00ec2f3003b22dc00ec4b1003b276c00ec9c9003b0a2400ec067003b076400ec0fd003b008400ec01d04df0b5412540cb9976032e63c80cb97fe032e24180cb841e032e38780cb9912032e4e980cb81ca032e2d580cb96ae032e4e580cb8922032e00d80cb853a032e5f880cb980e032e61380cb850e032e64280cb8a8e032e15680cb8ab6032e10e80cb8aaa032e2a680cb83c6032e64880cb8a72032e2a780cb83fe032e69d80cb8ac2032e0fa80cb83d2032e4a180cb928a032e2e980cb971a032e1df80cb8546032e0a680cb9902032e26780cb8542032e08b80cb9a6e032e6a880cb8402032e21980cb832e032e3c080cb880e032e17280cb819609be409826f928609be31f826f8c6a09be179826f916e09be16a89da8197272c065c2a70197032c137c4bb04df1324137c55104df2724137c9db04df17e4137c04304df0bcc137c62704df0a24137c7550bcd032e4e580cb8ba6032e2e580cb8bb2032e4e980cb8c7e032e31a80cb85e6032e45b80cb828a032e4ed80cb84de032e22380cb81960c461408311862213360db84cd80ce148a065c14501972774065c861019721d4065c60501971754065c4cd01971374065c0cb090109be2a4826e8867174c219cc91086707d4219cbff086705e4219c1750867071c219c1c5086703f4219c0f908671bf4219cc1708670194219c379086709e4219c37d08670814219c2990867040c219cd4d0867359c219c3410867358c219c2b908671b3c219cd6d08670f84219c57908672774219c5cb08671764219ce2108671c6c219c40508671a54219c57f08670db4219c8750867379c219c4330a070ac4281c28b0a073574281cd570a0719bc281c7630a071204281c7d90a0717c4281c5510a070a9c281c38f0fcd0d9e17f823e84df171417740a985fe02a64ea80a993a602a626380a986ce02a64e580a98fe602a63bb80a993b602a620280a9880e02a61c580a9879602a6054826f93a209be0b6826f83c609be1a8826f84de00ee20f803b83b200ee049803b8076077a054c9cb01531fcc054c9db01530e2c054c7770153101c054c79301531f6c054c7e90153131c054c9d3015302a4281c6e70a07209c281c8150a07208c281c5030a172774285c6a30a170a0c285c6110a17142c294c9c906df019c1b740a9939602a617f80a993b602a61c580a9879602a61e780a9930602a629480a993ca02a64a280a9928602a60c480a988ae02a64e580a993b602a61c580a985fe02a64e980a9847e02a638580a983ea02a625480a9815215c635d857182f215c61e6857185e615c63c08571897615c63138571939215c62f38571808615c611385718512092a294c39313a50d9e53389ca85ff14a417fc2ff06cf0bb432942ff8a520bfe4e982ff93c60bfe2b882ff939e0bfe38f82ff93960bfe1b382ff8f260bfe0cb82ff89ca0bfe0bb82ff8e060bfe17282ff8d920bfe4be82ff80b60bfe2f782ff93b60bfe16782ff80d60bfe0ec82ff830a0bfe4ee82ff85fe03fa38fc5db139515c64e785718ae21c7e4e5871f8e361c7e3c983668e37278c38dc60b0e37139417245718bb6272a294c1350a53091c294c4c70a53278c294c9d30a5314a42b8c72d0ae31bec2b8c9e50ae3272c2b8c7f30ae31ddc2b8c9db0ae31e4c2b8c4070ae30e2c2b8c32f0ae30f2c2b8c9dd0ae310642b8c233062114a653389ca848f131c123c9e3048f028c123c09f048f0294123c08b048f2724123c9cb048f12ec123c5db048f091c294c7e90a531844294c3cd0a53276c294c0050a530e2c294c1850a530f2c294c3cf0a531064294c9e50a531bec17744c7898e14a21c3c1e9042d0d9e4e78367865e0d9e4ee836785da0d9e4bc836784660d9e38183678dce15c2176c68f139504d64e8813586ce04d60518135814a04d604f8135939604d64e481358bb604d625d8135848e04d634781358d0a04d64ed813585b204d64f18135871604d6305813583e604d61378135830604d62028135883604d64f28135870e04d64e9813583b204d64e7813593a604d64e881358bfe04d617681358c7e04d60e08135812604d21b3c9e306cf1c6c1b3c9cb06cf273c1b3c5db06cf0e1c1b3c1ad06cf1cb41b3c4ed06cf1e8c1b3c65b06cf0d9c38fc7930e3f139438fc6310e3f1c0c38fc6d312f90d9e4e78367865e0d9e4c0836793ba0d9e1e983678da60d9e25783678c620d9e1c1836787620d9e20283668e37274438dc9e30e37272c38dc9d30e3705b438dc1970e37101c38dc9cf0e37213c38dc2e50e37274c38dc2ed0e371e4c38dc9810e3711ac38dc5ef0e37076c38dc26f13b5161e381857188821db22b7c7930adf0e3c225436d8b0e0db215ac56f0ae10a9615a8880851f21fc147401980320a92387c87f054903b60768c0c898303b4605420f8e9e302a0f5c1eb041d07860f0888285730ae43b342b7856e1e120f8c1f10f6907960f2880c851f0a3c41842a5898220c2143c28710c50a7614e82a48e132734384c27501f11436413850c8cdb038c336469b8d36273205ec8431399012602480bc8c1f271c307406780ce278a06fc0d501bd1c1e38789ce8c5b))) (q (q (ReplayFast.packedGroup 6 0x74010c9d3004307a4010c1f5004304ec010c4bb00431324010c9c9004300840afc15f00cd00864ed80218086008601081ab9026092a0afc0e302bf03f40afc0ff02bf16f40afc39902bf1e4c0afc9dd02bf065c0afc1770de904ee205813b813604ee054813b8a760d4a056c01d015b273c056c127015b2754056c9d3015b174c056c5f5015b181c056c0ad02770e4c09dc0a9027712ec09dc4c90277272409dc9db0277019c09dc0430277038c09dc0fd0277008409dc8130495038e071813b838e04ee0ec813b880e14b2054c9e501531be4054c6350153234c054c40d01531bc4054c2550add007600e89e2812b1f1c4e9401d803a02560af809593a202564e98095812a02a608e80a9880a104a04ac01d012b0e3404ac9d3012b02a404ac9cb012b04ec04ac15f012b274404ac3c5012b02540d5c09f035727240d5c08b035702940d5c0a3035706ac0dfc7e9037f07cc0dfc421037f12ec0dfc1d9037f06140dfc005037f06fc0e2c1e3038b080c30e41bf93a606fe0b681bf939606fe04981bf8ac60c5a0d5c0a90357272c0d5c13b03570f140d5c09f035727240d5c0a3035712ec2b6415f8276057e054815f9396057e1e2815f82be06ae176824682bf16e409dc9cb0277007409dc167067901764e8805d93c60176210805d80ba0f2a01dc13b007502a64e580a98e2a02a6054815f82be06ae4e981ab8f8e27420afc01d02bf274c0afc0a902bf27440afc14b08d100ee4e8803b807606fa054c0a913c503764f280dd86ca037606e80868153272c054c9d301530074054c567015302a40afc15f035727540d5c5db035720440d5c38d03571ddc0d5c1c5035727540d5c5db035718cc4f2415f803a057e054815f93aa057e2ed815f9022057e4e9815f8356057e2b3815f871a057e0e2815f8e56057e0c8815f823a057e1fa815f86ca057e4ee815f87ee057e0af8219868a0866144821993920866370868a838b1e4c0e2c405038b0d940af41ab93aa06ae2ed81ab8c662792054c01d0153059c054c3c510d900764e9801d85fe007600e80a98e16274200ec9e3003b0074054c9cb0153027c054c9c9015312ec054c0a301530c5c054c53501530bfc054c9d50153274c054c1ab01531e4c054c77701530bb4054c5d90153181c054c3930153273c054c5ff01531e2c054c63f0153050c054c8650153186c054c2f3015302a40e2c6f1087906ae00e81ab939606ae04f81ab939206ae25d81ab814606ae18b81ab8a7606ae29881ab86a625e200ec01d13c5039615b80e5856a03966f280e5852a039614580e584360a92054c4bb0153135c054c4810c7d007617f801d93a6007600e80a98e16274201dc9d30077108401d401d93960076054801d939e00764e9801d803a039637380e5904e039640a80e59046039640f80e593ba039622b80e5815a039620580e5898a039625d80e593b603964e480e58716039610c80e585020dba056c823015b2774056c81f015b2054056c827015b1b9c056c9cb015b181c056c717015b012c056c0f9015b1104056c0e3015b071c056c9c9015b065c056c84f015b12ec056c407015b02b4072c6830309007617f801d93a6007600e80e587262792065c405019710dc257401d93960076054801d939e007617f801d93a6007600e80cb8f26032e0cb80cb89ca032e38d80cb82f2032e0b680cb85ca032e22580cb879e032e06580e59396039617f80e593a6039611f80e5872603960fa80e58952039617780e582120396409856c81971e4c065c197019705b4065c17901972754065c5d301971764065c5cb0197181c065c5f501970e4c065c1c7019712a4065c415019703f4065c6fd01970bbc065c06501972774065c105019723cc065c4110bd9007617f801d99e2007665d801d98f20076618801d97fe0076241801d841e0076387801d991200764e9801d81ca00762d5801d96ae00764e5801d8922007600d801d853a00765f8801d980e0076613801d850e0076642801d8a8e0076156801d8ab6007610e801d8aaa00762a6801d93aa00761b3801d83c60076648801d8a7200762a7801d83fe007669d801d8ac2007600e80cb838a032e60b80cb9842032e0a680cb9902032e26780cb8542032e08b80cb9a6e032e6a880cb8402032e0e380cb82ea032e0bc80cb82ee032e4e780cb8152032e4c180cb9ca2032e72080cb8576032e0f480cb8aee032e25c80cb819606ae0fa81ab928606ae36781ab9c4206ae11981ab971a06ae07c81ab8dfa06ae1df81ab93ba06ae6b681ab86f206ae13c81ab86fa06ae10281ab853206ae08181ab9a9a06ae6b181ab9ace06ae15c81ab87c206ae2bc81ab868206ae18381ab8d3606ae1a181ab8e3606ae20281ab8d2a06ae2bf81ab86da06ae6f381ab856206ae14581ab9aba06ae0d5826f897609be264826f939209be4ed826f8716019a0d5cd590357355c0d5c763035719bc0d5c9cb0357102c0d5c1ab04df14dc137c53504df1a44137c48104df21f4137c5f104df243c16b401d939600764e9801d85fe00764ea801d939e0076427801d85ca00760cb801d880e00760cd801d99e20076618801d815200764c1801d86ce0076728801d9c82007615d801d83d200762bb801d89720076065801d928600764a2801d8466007600e826f897609be264826f939209be4ed826f8086) (ReplayFast.packedGroup 6 0x2ee0c480bb871e02ee47980bb817618ea0aec9cb02bb278c0aec01d02bb100c0aec9cf02bb09440aec5d302bb065c0aec1ab02bb27740aec15d035b0b9402d415d82ba137a0d5c31b03570ed40d5c06509bd057e2ed85b882bb10c40aec31902bb13ac0aec06502bb10c40aec0fd02bb0c0424c415b80ca137a09dc5ff0277139c26f413593a204d63b581a082530c6c094c3b308f5047e36189ce8153043c27f401d8152007600e811f823e04a64e581298bb604a6396812989da04a60b38216823f1c544e5411d821217aa081c2990205042612081098e920caa056c09f07b502a600e80a993aa02a60b385b8803b00744f1403b84fa279200ec03b003b04d400e4095897602562648095939202561c889da80a3014404ac1710a59007600e89ca800734ec001cd3700073544001cd4b0007359c001c69500070804001c083000715fc001c2430007000c08f40838d2a020e0c9808384ca15fa00ec03b003b274400ec01d0107081c041c9d5010708fc041c73b0107170c041c9e5010725f4041c2310107207c041c0a30107027c041c2c1015100ee00e803b8076020e37680838e5a020e2ed89ca8077020c01dc9cb0077007401dc9cf0077081c01dc09500771dfc01dc2510077272401dc6c9007718c401dc64f0075025600e8095840e02564358095903e025622b8095812a02b605180ad813e02a62928316812b21ac04ac793012b0cbc04ac9dd012b08cc04ac6e7012b161c4e740839396020e0938082812712fc2544083803a020e4e78083840e020e36480838c62020e32780838076020e4e48083813e020e26f808385ca020e041809393aa024e0cb809382f2024e11f80938e2e024e2768093834a024e4bc80938896024e1e780938c5e024e254809391e6115a041c09f01071c0c435403b939e00ee27d803b897600ee3c5803b8c7e00ee179803b828600ee4bc803b8dce00ee40f803b88ae00ee1da803b81460c5a010c39f0043250c238401d939600764f1801d81260076010801d93a60076041801d93a200762f4801d9392007600e803b821200ee052803b807602564e88095812a0dc201dc5db0077274c01dc9d1007717a401dc9c9007705b401dc0ad007700ec054c41301531014054c9d3015311ac054c55701530774054c15b015104264e8810993a604260b681098ace042625a81098f260426202810986e2042623581098d8e04260ee81098aae02a60ae81288127020c049c9d101271c2c4e9403b93a200ee4e9803b82da00ee08e803a8107272c041c0830127274c049c02101270074049c60f01270dc4049c9e50127059c1c340838b72020e010808382ce2752022c7bf008b076407e4021939600860d68021808a00860108216808b0114041c02101070f14041c2030e5901162dc802193c6008605480219396008604f80219392008625d8021814a0086051802193a60086010804593a201160b68045810601162ed80458d0a01160568045837a0116210804583b201160498045808a077a041c9d301070084041c70b13a101164e5804593a201162b680458d0a011626380458fe601160418045838201164ed8045808a04260c9810987120426202860a8153274c054c02101532744054c16d0153065c054c7930153066c054c127015302a400e40ad83c6200a010c021015b272c056c0ad0213176c084c2470d1d02b601080ad939e02b64ea80ad939602b605180ad813e02b64e480ad897602b618b80ad8a7602b629880ad86a602b600e80ad93a602b63c580ad8bfe02b637c80ad821202b64c180ad8ade02b6056823e82132754084c6f1047d00864f180219396008600e802187e200860848021804204ee09d815f8f26057e409860a8277007409dc9cf0277057c0544109803a04261f881098042042600e8109821204ee0c8813b8f2604ee09d81ab917a06ae31a81ab82be273a09dc1090277064409dc7930277008409dc01d0277276c09dc13b0151057e1f3815f8b7a057e2ff815f8dce057e411815f8ad6272209dc3f302770fb409dc9cf02770f9c09dc5ff02771b9c09dc82304e5042601081098bb6042600e810993a6042609381098c6a042609d81098dc204262638109917a04264ed81098f2604263708109832e042602d8109859e04260bb8109830a04262b681098816042600281098212115a09dc12702770074054c5bd0ab9008611f8021803a00861f8802193a6008600e8021804202a60cd80a9832202a620380a98f2602a60bb80a9815204ee25d813b899204ee4e4813b87e604ee033813b8b7a1a6a054c9d301530084054c19101531e4c054c9d5015307a4054c19b0153071c054c1f5015305e4054c35101530074054c9cf01532794054c5bd015303e4054c6e7015302a409dc40d0277180409dc2d70277243c0fc4021824e00861728020815b07a4056c1f5015b1bc4056c72913c90086093802193aa008600e802193a6008601080ad898e02b60f980ad8c1602b61e780ad8f2602b611f80ad8fe602b64ed80ad8fb602b63f480ad898e02b60f180ad83d202b60fa80ad93ca02b617780ad874602b62fc80ad85e202b60c480ad8c2602b630d80ad8de202b627480ad8df202b639080ad897602b62f380ad939202b611380ad808602b61f9824a80432754010c01d00430fcc010c0ad004308fc010c1270043)) (q (ReplayFast.packedGroup 6 0x8be3c9822f93a208be103822f813e08be1f4822f8d4608be031822f89aa10ba112c01d044b26fc112c9e3044b269c112c9e5044b0e4c112c73b044b00dc112c9cf044b274c112c1bf044b2744112c3e9044b272c112ca79044b1e4c112c97b044b2534112c1c1044b276c112c2d50795086e1cc821b8d9203f20d6c1ad139d08666b6821993ba08666188219939e086632882198032086664482198a82086615682198ab608661cc821989be08663188219971a086627082198c8608ba0f9c01d03e721bc0f94207929e25ea0f9c01d03e713ec0f9c9cf03e717fc0f9c6c903e721140f9c9dd03e721dc0f9c2ed085d071669c81c58a9e071615081c59a9e07160ff81c5822e071610081c59a6a1d320dfc01d037f26fc0dfc9d5037f059c1fc4037803a00de01b81bf934e2792048c4c90c7100de4f18037843200de103803787a200de20c8037837e00de0488037871600de3058037859e00de0c28037811600de0e28037939e00de1288037883600de4e88037939600de20b8037803a00de4dd80378d9200de3188037859e00de1c58037939e00de128803786ba00de0cb803789f200de01b81f388f607ce22a81f388a207ce4e981f3832607ce32781f2806f0c6c01bc301006f277401bc185006f211401bc0370437272410dc22504370d9410dc3fd0437091410dc249005508661038219838a086610c821b939e086e128821b93b6086e4e5821b8992086e31a821b939e086e128821b916e086e455821b8cce086e1c989d2843326fc00e41c5840e071600e81c5937e07164dd81c593c607164ea81c5871a07160b381c5838a112a103c1bf040f100c4f141f5830a07d60ba862c81cb130c07241bf83ea06fe4f181bf837e081e1c5820793b6081e1c68207871e081e4e7820784a2081e4e58207899218d20fac01d03eb06fc0fac9bf03eb269c0faca7903eb16e40efc9e303bf10d40efc43f03bf1e4c0efc38b03bf276c0efc38d03bf27540efc9e503bf077c0fac39313a5077e4e781df93ca077e4bd81df87a6077e4a681df87be077e0f681df93a2077e0e089ca837f00740dfc9bf037f269c0dfc9e5037f26ec0dfc1bf03bf112c0efc1c503bf00740efc9a703bf27940efc9bf03bf077c0fac39313a5077e00e81df937e077e4f181df934e077e4f281df837e077e22581df8c16077e0ef81f585aa276a0f9c00703e704940f9c2f303e719944e441df93aa077e4e781df84a2077e31881df8c9e077e0b381df8836077e4e881df8382272a0dfc01d037f26fc0dfc5b9037f06fc0efc9cb03bf00740efc9cf03bf1e4c0efc9bf03bf269c0efc9e503bf077c0f9c1f303eb0e4c4e941f3803a07ce4f181f3934e07ce4f281f3883607ce4e881f3937e07ce4ea81f3937607ce0b381f394f207ce4bd81f3929a07ce0e081f393b607ce0f981f5813e07d64e481f5908a07d64ee81f5847e07d6244859883e700740f9c9bf03e727540f9c9bb03e7059c0f9c9e303e7269c0f9c9e503e7106c0f9c9d103e725340f9c1c103e7276c0f9c3cf03e707cc0fac4ed03eb12240fac59903eb27740fac43103eb137c0fac60103eb18bc3c041f3803a07ce4df823e83bf0cec1e541c58426071624483fa837f00740dfc9bf037f278c0dfc9a7037f27940dfc1bf038b26ec0e2c437038b08fc0e2c3430c05070626481ac837f0d041e541ad81ea06ae30081ab8be60576179815d8b9a18da07ac63501eb136c2e6409593ba025640484f8803b273c00ec9cb003b007404ac9e3012b100c04ac09501eb094417240bb82e220e204ac0bb012b007404ac9e3012b100c04ac60b012b131c04ac2ed012b06ac04ac01d012b278c04ac403012b065c04ac9cf012b094404ac60b012b131c04ac0bb012b272c04ac15d012b00d404ac4df012b019404ac0f5012b13ac04ac5af012b109c04ac0950ad9057600e815d93c60576201815d8c160576165815d939e05764f1815d803a0576201815d80b60576305815d835605760ae81ad835a06fe1d981bf93ba06fe12881bf87321aca0d6c01d035b278c0d6c403035b11ec0d6c45d059105760ae81ad93a206b60d581ad803a06b64f181ad880606b60cb81ad82f206b627c81ad939e06b612881ad8c1606b626381ad80b606b622581ad89be06b616581ad80ca06b64e581ad93c606b600e81ad830a06b600281ad835a06fe27581bf89aa06fe2138094835b100c0d6c0f5035b01cc0d6c275035b11ec0d6c647035b19f4420415d803a05764f1815d880605760cb815d889605760d1815d939605760ae823e83570c3c00e415f8992057e45e863482bb106c0aec16d02bb27940aec2c313a504a63d182588177273c05dc15d0177027c05dc9c9017702ec094c13b13b902ee4e580bb82ba02ee04f80bb939202ee00e80bb93c602ee20180bb939e02ee12880bb82be02ee2e980bb863602ee05d8129833204a60a58129825206ae0d581ad8a5a06b602d81ad871e0ef20d5c0730357056c07b40bb803a02ee18d80bb939602ee0ae80bb813e02ee4e480bb897602ee05280bb8bb602ee4f180bb93aa02ee11f80bb880602ee4e780bb84a202ee2fa80bb8ba602ee0bc80bb8d7a02ee09480bb85a602ee0e480bb93a602ee26f80bb80ca02ee1b180bb81ce02ee07b80bb8b1602ee2c480bb8f1202ee13a80bb930a02ee0db80bb80b6) (ReplayFast.packedGroup 6 0x278c03fc01d00ff1e4c03fc85100ff11bc03fc9db00ff100c03fc79100ff01fc095c8450257019c095c9c9025717044e841298f2604a64f1812988061fda03fc9e300ff007403fc9dd00ff1dec03fc43700ff1e4c03fc9cf00ff214403fc28300ff08ec03fc09500ff272c03fc79100ff101c03fc9e500ff032c03fc2cd00ff0c8403fc17b00ff196c03fc3e500ff0f6403fc84f00ff1bb403fc07f025320fc094c61b091d048e1e5812386720fda08fc3dd093902c616089e2812b278c04ac38d012b100c04ac407012b1e4c04ac01d012b273c04ac851012b11bc04ac9db012b0254058c9cb0163047c058c1230163028c058c08b0163027c058c18301632724058c2b5016312f4058c259016320fc058c0cf01630b0c058c29901632604058c97901632514058c12901632774058c431016320a4058c2a501631ccc058c2e70163115c058c18901630f3c0584129803a04a6141812981e604a62ff87c48247278c091c79302472144091c0950247274c091c9cb0247047c091c4030247101c091c2b10247059c091c217024704ec091c979024703e4091c5430247071c091c22509bd047e4f1811f871a047e04a811f93a6047e203811f93a2047e161811f82da047e12c811f8406047e02e81da812b278c04ac01d012b1e4c04ac851012b11bc04ac9db012b0e3404ac403012b272c04ac095023f1bb408fc699023f059c08fc2c3023f04ec08fc4c9023f25e408fc981023f1b6c08fc12b023f279408fc11f0247028c091c08b02471194091c1f702470d64091c43702470a944ee411f93c6047e00e811f871a047e4f2811f8f7e047e237811f93b6047e264811f880e047e3c9811f854e047e08f812381f2048e2a1812382f2048e0378123806a048e26f8123869a048e1ac8123886e048e4ee8123854a048e41481238c4a048a04ac9e3012b101404ac9d1012b0b0c04ac675012b096404ac129012b080c04ac2b701290b0e4f182c388060b0e3c982c382ce0b0e363821685830afc160c3cb0583017c1a642a593c60a961e582a587fe0a9616482a5888e0a9600282a485770e544f1428f93c60a3e4f2828f88ca0a3a15cc9cf0573064415cc0b905731b9408f42b793c60ade12c82b78cea0ade3d182b78f2a20d214cc9d30533278c14cc9e5053307a414c42b593a60ad64f182b584060ad637d82988563278c158c35b05630964158c0f90563080c158c6fb0f610a3e4f2828f88360a3e1db828e854f047c0cd42a588ae0a9641484b68547274c151c16d0547278c151c9e5054707ec14cc7b107850a562a985c4851f20d412c411f824e047e08f84f682c70d2c0b1c66902c70a340b1c9db02c713240b1428b8b3a1c22115c807045509d6101827484fb275413ec6a704fb187c13ac6ed095903764e980dd82ee03760ba80dc84e70624139c51910a909be2d1829680df066c037c0f900df01bc24c403b80760aea03ac0750575099624f82ba84ab15dc15d424b8d56092e07382f2849318344e942478d6e1f52122c127048b1b24122c0b9048b1b0c122c42f13b9090e211878281bb108c06e41f7880e07de3c981f7803a07de18981f785b607de1a681f7928e07da112c127033504ee41f813b8cb20d5204ac65b095d019e4e780678992019e0e08067835a019e2a1868c806f275401bc16707f1007600e8037806e019e4d389e4806f273c01bc9e3006f089401bc067006f00dc04ac0950277276c09dc3d10277105c09dc2430277277409dc13b048b2724122c09f048b13e4420424380ce090e1d98036812b272c04ac225012b019c04ac9cf012b278c04ac251012b00dc04ac3b3012b0ea404ac3af012b02540df4241984a0a3a117cbf101d90896033822588ea00da033c01d00cf26fc033c06707f106fe3dd89e280cf0074033c9bf00cf269c033c9e500cf019c0dfc39313a5019e00e806793c6019e03381bf806e06fe1f481bf8c1606fe4e781bf837e08964d3822593ca089612882258896089620d822593a208964e582258c62089632782258382089616a89da83e7039c0e04067803a019e4df806787f2019e00e806790de019a0d6c1ad03a325344bd40679396019e0f980679392019e04f8067806e019e00e80679376019e6188067939e019e1f5806787d2019e4f18067880e019e3c98067937e019e4ea80678576019e7288067934e019e72080678076019e678806793ca019e53c8067837e019e5ff806798f2019e10e80678726019e11f80678e76019e4e980679972019e276806793a2019e648806792f6019e32880678a96019e24180678922019e4a680678032019e2a68067841e019e0e080679912019e61280679a86019e03381d18a82074614381d1831a074615681d1990a07462d581d18ab6074629c81d18b2e07462a781d183fe074669d81d19a9e07465ab81d1889a07465f881d1980e074625081d1822e074669b81d19a96074611281d1879e074611781d193ba07466b681d18462074626f81d18c6207461cc81d189c2074621881d18db2074632181d1971a074623c81d1882a074625481d1802a074630c81d18a6a07460e882418d220cfa118c9d10463049c118c60104631dcc0fc422f803a08be4f1822f844a08be21b822f937e08be01b822f83e608be4e4822f939608be4d3822f93ca08be39d822f872608be4e9822f94f2))))) (q (q (q (ReplayFast.packedGroup 6 0x2e1be800b8016012e29a804b8a6e012e29c804b83c2012e348804b8a9e012e0f8804b83ca0a6a01cc127027500c64e5803181c200c60c08031824e00c64f18031880e00c620280318f2600c60268031935200c64f28031803a00c60a98031809e00c601880398072012e1b2804b809602461c78091871a02461c58091887e0246338809193b602463bd80918012024604889dc80970134025c9a900971274025c9bd00970f2c025c15d0097048c025c3330097274c025c299009709f4025c5d1009500e60708039824e00e64f18039880e00e600e8039822a00e608c8039939e00e64e48039897600e642280398f1600e631f803993ba00e60a88039861600e63be80398ffa123a018c04d006326a4018c9e300631014018c40700630384018c1530063272c018c18100632794018c9d100630584018c03900630464018c65b0063214c018c9c90063080c018c1ed006300c40b1c84502c7187c0b1c9dd02c7174437e4161809a05864d4816193c605862038161854605864e5816181c205860938161880a05864f28161937a05861b28161893a0586172815d824e05764f1815d87960576091815d85aa0576409815d829605764ed815d8c6a0576455815d916e199a0a9c12702a727940a9c9e302a700740a9c42302a70c840a9c49d02a70a0c0a9c36502a7277409dc1190277198c4e440e1809a03864d480e193c603860cd80e1880e038620280e193ca038600e80e181c204ee1e7813b886e04ee20d813b883204ee20b813b8ef604ee1bb813b93a204ee0c2813b93ba04ee13a813b82f604ee0c9813b801204ee0bb813b93a604ee4e7813b846201aa08fc5490529038602680e1935203864e580e193c603860cd80e1880e038620280e181c2047e1c7811f871a047e1c5811f93b6047e325811f817a047e4e8811f820e047e0bb811f84ea047e0bd811f93a6047e338811f8012047e4e7811f8fce047e11882e4820f2794083c9e3020f0074083c423020f047c19040bd93ca02f60b880bd82de02f2070c04d01c326a4070c9bd01c3272c070c9e301c3066c070c17901c3101c070c40501c31e4c070c9e501c30074070c7bf01c30f2c070c2d901c30b54070c81301c30384083c9db020f06cc083c17b020f05d4083c16f020f11e4083c423020f0614083c321020f274c083c9d1020f0d64083c817020f0014083c28d020f2774083c2a5020f273c083c28b020f039c083c153020f1734083c1070277193409dc1630277172409dc5d7021103864f280e186ca038625780e1893a038619c80e18666038603780e18ba21f0205ec36510e502564e5809585b2025616480958ada0256002851e809b013404ac095017b274c05ec0e1017b027c05ec9c9017b273c05ec5ff017b278c05ec9cb017b0b9405ec09f017b272405ec4bb017b022c05ec05b017b182c05ec2d9017b1ff405ec8070179038602680e193c60386070813b832204ee093884881c30134070c09501c3274c070c12b01c30644070c12701c3272c070c9e301c3065c070c60b01c305b4070c17701c30b64070c81301c3038409dc9d1027718fc09dc83f02771abc3ea412b93c604ae15d812b871a04ae3a0812b939604ae0cb812b85c204ae305812b93b604ae4e4812b897a04ae0bb812b8ffa0382094c01d0253211c1a340e1857e0386165869a812b278c04ac09501c3027c070c9cb01c32724070c9cf01c30384094c38f02530e343c540e193c603864e780e1812a038604f80e1939203864e580e1809a038600e80e18c16038616c80e185aa03864ed80e1897a038612880e18ffa038634080e193ba0386141822a812b013404ac9e3012b064404ac127012b212404ac04d012b273c04ac9e3012b182c04ac2d5012b276c04ac191012b049c04ac631012b0ae404ac4db012b193c04ac5cd012b204c31a404d93c601363c9804d803a01360268095813e02564e580959392025604a80e193a603864e780e190a203862ff80e185ca038605880e1827e137a04ac09501c30134070c9cb01c3027c070c9c901c312ec070c9e301c3100c070c79301c30074070c9cf01c32144070c12901c317fc070c78b01c311bc070c28f01c318fc070c9db01c32744070c61301c303844c0407f93b601fe4f2807f883601fe380807f86ca01fe1ee807f836601fe1ff807f8b9a1a2a02ec5ef13b5013604a804d93c60136201804d880e01363c9804d803a013603f804d93a6013602e804d939601364e7804d90a2013609d804d88de0136025804d8d6601364ed804d809a04ae15f812b82560576058815d89920576268815d93a205761c7815d85ca0576295815d93ca057631b815d8c02057630d87fe80bb01fc02ec09500bb278c02ec40300bb1e4c02ec01d00bb272c02ec9cf00bb214402ec79100bb11bc02ec9db00bb132402ec05d02bb26040aec97902bb143c0aec54302bb18040aec5f302bb18a40aec16902b901764e9805d93c60176203805d93a201761a8805d82da0176093805d83b60176172805c8257278c095c35102571084095c12702570b941e5407f812a01fe4f1807f880601fe3c9807f803a01fe428807f939601fe237807f93b601fe094807f93ca01fe03f812b827604ae1da812b80ca04ae4bc812b930204ae033812b8c5204ae4e8812b866e058203fc09500ff272c03fc12900ff) (q (ReplayFast.packedGroup 6 0x19e185806793ba019e39d806793a2019e01b8067880e019e11f806789da019e2dc80678336019e4e5806783be019e0e080678f7e019e4ed806780d6019e16a8067873a08c2028c7e7046100de0058036809f1bb430f404582f2039a01ac637006b18d401ac6010dc5002e01a800b9396002e0058045808a013e04f804f9392013e1c7804f8f16273a022c00b008b0e344f1400b808a002e01a800b813e002e4e4800b8116002e005804f93c6013e00e804f80b6013e23c804f8d0e013e422804f85062772022c035008b002c022c3d3008b027c022c9c9008b022c022c9cf008b17fc022c045009f26a4027c9e5009f1efc027c479009b0074026c465009b272c026c9e3009b11bc026c359009b276c026c80913b901164f18045880601163c98980807b1efc2214035806a00f6026803d824e00f6028803d803a00f6027803d8cd600f64e5803d93c600f60cb803d8c1600f60bc803d859600f601e804593ca01164d480458852011641f8296807b007401ec9e3007b00d401ec9cf007b013401ec127007b014401ec60b007b0b2c01ec44b007b065c01ec04f007b11bc01ec9db007b011401ec9cb007b132401ec635007b22ac01ec8b7007b002c01ec3d3007b00f4033c41b00cf274c033c7a106bd01164f18045803a011601a8045809a0116093804580a20116027804588de01164ed80458cd601164e58045801601161e98045825601163a08045889601164e98045939201163d18045897a0112028c84913c5013e185804f93ba013e17d804f809a013e093804f806a013e1cc804f89be013e032804f81fa013e4f1804f832e013e23b860a809b00d40c8404b8382276a022c9e3008b065c022c60b008b05e4022c2d9008b0b2c022c363008b1ff4384403d82ee00f623184d0806b002c01ac9e3006b1e4c01ac403006b0f4c01ac035007b049c01ec54512f500d60cd803582f200d6005803593c600d6201803587a600d620380358f2600d600e8035807a00d64d48035806a279201ec46b001500e645e8634806b25ec01ac6e7006b00e401ac177006b00d401ec171007b274c01ec0f9007b274401ec6ed007b168c1b140398dce00e6343803989a200e6141803980e600e64ee8039905e03e2018c60b006301f4224400b801600c60458031814a00c60268031935200c64f2803193c600c600e8031806200e60838039887600e620c803880630134018c9a90063002c018c0a50063022c018c031007b00f4022c9d1008b027c022c9c9008b0074022c9e3008b2794022c321008b0a24022c9db008b0a0c022c9dd008b1ccc022c28d008b272c022c4bb008b028c022c05b008b182c022c44b008b13d4022c479008b0b64022c095008b0f3c022c005008b1ff4022c68b008b1794022c447008b11cc022c719008b1724022c5d7008b22dc022c8ab008b115c022c829008b047c022c965008b1754022c439008b0194022c559008b1364022c0c9008b03dc022c9d3008b27a4022c49b008b04d4022c6570e4d00f64f2803d93c600f620d803d820e112a018c00b00630134018c9a90063272c018c09f00632724018c4bb00630074018c9e500631194018c08b00630294018c0a30063278c018c32100630a24018c2830063276c018c9dd006300c401ec9d1007b00f4022c435020d00f64f1803d8f2600f64e5803d811600f6051803d803a00f6152803d8f7e00f621b803986ee13d2018c01d0063278c018c9e500630c84018c2890063276c018c28300632774018c73300630a34018c40300631014018c7930063272c018c4bb0063106c018c2a3006301fc018c81700630b14018c10700632534018c1fb00630ffc018c97b00630444018c5e50063111c018c8290063044c27f400b8062002e093800b93c6002e424800b8072002e4e8800b801600f6018803d824e00f64f1803d809600f61e7803d809e00f6409803d832e00f60bc803d807a011631f80458be2011609587a4807b278c01ec04d007b26a401ec9e5007b012c01ec417007b002c01ec031007b00e401ec9d1007b011401ec04f007b065c01ec03d00a3064c028c00900a30b54028c9db00a3204c028c12700a3184c028c5cd00a30ae431a404f8016182a025c00b08950116093804580f2011603d8045824a01164e7804593920116422804593ba011626f804586160116141826c807300c401cc00b0073013401cc9a90073279401cc9e30073106c01cc5110073014401cc44900731d5c01cc2cb02a500c60c8800b93c6002e203800b809a002e4d4800b93ca002e018800b8832002e0c6800b8b56002e20d800b93a2002e241800b9922002e20b800b886a002e21b800b879e002e070800b824e002e4de800b9c82002e201800b9ca2002e01d800b880a002e3c9800b803a002e194800b9bc2002e63c800b843a002e3bd800b86ee002e4ee800b9ada002e0c2800b84ea002e01c800b8326002e4e5800b939e002e618800b8cc6002e05c800b8fc2002e00a800b8732002e318800b89be002e5ff800b8032002e0d4800b971a002e3ee800b80ca002e2a1800b89c2002e107800b9912002e14e800b877e002e0f5800b83ae002e022800b92f6002e612800b8a82002e1bc800b980e002e033800b8c86002e65c800b8942002e36c800b850e002e157800b84f2002e6a1800b855a002e254800b990a) (ReplayFast.packedGroup 6 0x48403fc06b088901ce4f18073939e01ce005807380e601fe1c7807f871601fe1c6807f93b601fe233864a80fb133c03ec29100fb324c03ec27900fb120c2d0407380e6278a03dc4f300f71a9c13d4073939e01ce03d807380e601f64e9807d80fa01fe1e5807f801601fe2fe807f8ef601fe4ee807f8cc601fe1cc807f894a01fe4e4807f80ca01fe218807f813e01fe06c807f8d120852039c9d300e7002c039c5fd00e7272c039c02900e70afc039c2cb00e701ac039c1d900e71744039c4df00e70194039c13f00e701cc4e4407b939601ee4e7807b80fa01ee005807b8bfa01ee014807b8d4201ee339807b93a201ee03d807f889601fe0c7807f801601fe252807f8c6201fe2a1807f8db225ea03ec00b00fb272c03ec02900fb015403ec06b006d01ee20d807b8fee279203cc159069101ce07b807381fa01ce17d808880df0b64037c813088d01ae16c806b902615b2025c04b1395019e1a987ae80c71a84031c6cd0c610136059804d93a601360be804d8d4a0136057804d8e220136131804d834e1c4a01cc2d50073204c01cc03913b5012e279804b94be0f3201bc7930c1500ce0be89d2805702bc0c4401d8892007632f834c8017278c005c00b003b0b5400ec9db003b00cc00ec01d005700dc015c9cf0057027c015c9c90057272c015c02b009712f4025c251009713ec025c68100972774025c283009703cc025c06509bd002e01b800b8056002e005804b803a012e2dc804b8c16012e1f78346806f00cc01bc08b006f00ac01bc9e3006f002c01bc5b9006f0bec01bc479006f0b2401bc05b006f112401bc3ef025100ce00e803393c600ce01b80338066012e23789da8067278c019c01d006700cc025c9cb00970b2c025c9cf009700dc025c00b00972754025c02b0097065c025c17900970644025c127009708fc025c4ed0097012c026c813009b0134031c9d100c718d4031c06700c70e3c031c9d300c719b4031c6c901fd013601b804d801601364ea804d805601360c8804d824e013611f804d89da01362e1804d82b61bfa025c9cf009700ac025c245032100ce0058033805600ce0c880338b7200ce3058033829200ca01bc9e3006f002c01bc02b006f064401bc197006f049c01bc5b9006f0c1c01bc30b006f277401bc0370097182c025c149009700cc025c38b13b500de15f806a806700ac019c64b074900ae4f1802b803a00ae019802b805600de23789da805700ac01bc9cb006f027c01bc9c9006f273c01bc5ff006f00cc01bc01d006f202401bc9dd006f0a0c01bc4fb006f03cc01bc06509bd00ae019802b93c600ae00e802b805600de23789da805700cc015c9e30057002c015c9d50057273c015c0370057101c015c793005708fc015c4ed0057012c015c2d900570afc015c8130057272c015c04d00572744015c02b00c7213c031c5ff00c705e4031c9c900c7019c031c9d300c71acc031c0e300c705dc031c7d500c703fc031c2c900c714ec031c53100c7018c037c00500df09cc4ee4067839607ca015c0370057278c015c04b00570134015c9d100571e4c015c403005700ac033c81300cf18d4033c70d00cf137c033c8b700cf0bcc033c54300cf250c4bd404d801601364ea804d93c6013611f804d8f260136203804d880601364e7804d80560136019804d8096013615f804d89da01362e1804d92f60136381804d909e01360bc804d84de05ca025c033009700ac025c9e30097100c025c00b00972754025c01d0097273c025c40700971e4c025c23f009713b4025c5b900970d34025c34700971dec025c3ef00972774025c0b100970f2c025c43100970f3c025c04b009b2744026c4df009b049c026c84f009b1804026c06f009b18bc026c82f009b250c4bd404b8346012e42784de806700ac019c79301b100ae4e7802b806e00ae4f2802b805600ce0458033813e00ce4e58033939200ce3c580338bfe00ce1c780338f7e00ce23c804c8057002c015c01d0057278c015c9e500570e4c015c9d30057273c015c037005700ac019c0330097049c025c4df009718c4025c4310097193c025c9dd0097012c033c0f500cf11bc4ed404b93c6012e00e804b9026012e325827e8067002c019c9d500670074019c9e300671cec019c9d100670e4c019c9d30067273c019c037006708fc019c4ed00671dcc019c0e70067272c019c46f009500ae01b802b801600ae00e802b93c600ae4f2802b8e7600ae4e8802b890600ae648802b872600ae65c802b93a600ae201802b865200ae5ff802b9ca200ae3c9802b99e200ae720802b9bc200ae63c802b8dce00ae185802b92f600ae033802b824e00ae318802b8dbe00ae5b9802b805600ce01d803384322d5a015c0670057278c015c00b00572754015c5b90057100c015c30b00572774015c12700572794015c66300572724015c79300571b9c015c97b00570e4c015c9d3005718c4015c6d90057136c015c21b00571b24015c94d00570f4c015c20700571cec015c9d1005700dc015c407005708fc015c4ed00571c84015c6350057192c015c9db0057272c015c043005718f4015c2f30057179c015c73f0057089c015c45700570f94015c02b006712a4019c0330485019e4f180678806019e005806793aa019e4f280678726019e4e980678f26019e4e780678dce019e4bd8067929a))) (q (q (ReplayFast.packedGroup 6 0x164013c9cb004f0b54013c9db004f0b64013c049004f2734013c73d004f2724013c5d1004f1a9c013c437004f26a4013c407004f1014013c793004f004c013c0cb004f0f4c013c97b004f20b4013c81d004f03e4013c07b0221004e04680139396004e0bd80138026009e0cd8027804e094a07ac9dd01eb0a0c07ac9e501eb0b2407ac42301eb0bdc07ac2c501eb125407ac07101eb0f64138407981a6009602c8025879600964de8025935200964f280258d6a00960328025937e00963df8025809200964e68025880e00962028025939e0096275802589c600964ee80259392009614180258b62009607580258fca009603c802584d600960c28025875600960c9802582320096009802481a70124069c9cd01a7034c07ac5d11395034e08980d393a6034e06980f5939603d602c80f5935203d64f280f5879603d620d80f593a203d63d180f5879e03d607a811f8092047e4e6811f822a047e22b811f81c6047e254811f8aea047e05187728227034c089c04902272734089c2d902270b54089c9cb0227276c089c5d102270454089c0f902270124089c9cd0227272c089c5d10227044c08ac9cd022b20b408ac5190ae9044e0248113939a044e02c81139396044e2e8811385b2044e21b8113816e044e07a81139352044e2038113880a044e03d811193a204464e5811193ca0446353811181ae04460cd8111837a0446051885880f7274403dc9cb00f7174403dc2d900f7061c03dc51700f503e64e580f988ae131207ac12709bd034e20180d393a6034e02480d3939a034e3c980d3903a034e4a7897a816f274c05bc0f5016f273c05bc0f9016f100c05bc059016f26a405bc9e5016f02dc069c3cb01a70124069c9cd01a726fc069c9bd01a7041c069c7a301a71e4c069c1d101a725ec069c0d30223180426f41078dce041e417810793ba041e192810784ba177207cc12709bd02de02480b7939a02de16c80b785aa02de4e580b793b602de2e880b7899202de07b80b781c202de07c80b7905e02de05b89dc81f3100c07cc04901f3273407cc05901f3272c07cc5d101f315d407cc0a301f3206c07cc9d101f310dc07cc9a901f3101c07cc40501f31e4c07cc97b01f30f4c07cc0bd01f3066c07cc12709bd03de4e680f7903a0dd207ac9d301eb100c07ac05901eb26f407ac9bf01eb26a407ac9e501eb012407ac9cd01eb101c07ac40501eb1e4c07ac06501eb037407ac9cf01eb13ac07ac4e301eb277407ac32501eb0fd407ac0e901eb0b6407ac2d501eb272c07ac9db01eb174407ac4c901eb02dc07ac56d01eb038407ac5ad040d02de02480b7939a02de02c80b7939602de2e880b7886e02de4d480b793ca02de4de80b7880a02de1fa80b7880e02de4e880b782de02da074c9c901d30464074c28301d31efc074c0eb01d30f2c074c18501d31f94074c25d01d3004c074c26b004903864e580e18ba2134a06ec5dd01bb0e144ee40bf885202fe4f280bf81ae02fe4e880bf8dda037202cc0e100b3012402cc9cd00b303a402cc0f500b31b9c02cc82d00b3209c02cc81d00b311bc02cc9db00b30b6402cc9cb00b3016405fc217017f132405fc2db017f170c05fc87b13a101660748059809201664e6805981ea01664e5805985b2016640e8059905a016621b8059817e01660708059880e016620280598412016640980598136016620580598e5a01660c4805988ae016629f805993a201660de80598852016207ac40301eb1e4c4bc40e9880603a602480e9939a03a63c980e992f2038e37380e3904e038e41780e38b622772070c0bf0579035e0b787b881a70f3c069c41b01a707e4069c9d101a71b74069c6e90ee502de06180b7811606f204ec0b3013b02dc1cc4099939a0266069809981ae0266284878e812f05a404bc9cd012f027404bc5b5012f04e404bc6df012f025c04cc9d3013309a404cc0e90133257c04cc9610133195404cc5910133197404cc0990b19032641685268187272c061c5d101870b64061c813018701ac061c7d50187146425140bf809202fe4e680bf8ba2272a05cc4e3017314541ea40b3939e02ce2758628816320bc058c9dd01630a0c39c40af8afa02be2cd80af880215ca056cd3b0c81029641b89d08143274c050c1dd014304bc0fa409583b21f42048c2f50579022e101882a805b2d5c016c9cb005b133c016c291005b324c016c279005b1244016c02d06f1010e25d80438992010e4e4804393b6010e021823480ff02841114073840601ce0f4861e80c71f74259404d8dce0136411804d904e013605689dc8093278c024c00b0093272c024c07300930f24024c9bf00930244024c049009b1ddc026c403009b063c026c2330ab901260058049811601264e5804980e6012601480498bb601264df80498e5a01261e48049812201264e7804980c601264e980498d4201263188049817e01260618049878e0126364804980fe01264ed80498f2201262798049858e01263478049809a01264e480498a1a0126024809592f202563fa8095884e025627583ba8123272c048c00b012301cc048c9cf012312ac048c5db012300a4048c06b006d022e4e5808b80e6022e4df808b867a022e2ed886c811311b44e4407f939601fe3f9878c80e7278c039c07300ff002c03fc9cb00ff00a403fc40300ff273c03fc4ab00ff) (ReplayFast.packedGroup 6 0x24620d809180f6024622480918eae0246338809185960246164809188be02f2039c04900e72734039c9cb00e71bb4039c50700e7115c039c18900e70384039c10b0d95013e004804f9396013e024804f939a013e2e8804f8026013e055804f8122013e30f804f809e01ce165807393ca01ce4e8807380e602c61c1807a8157272c055c04901572734055c5d10157004c055c61f01571e8c22440a58c022012043c049010f2734043c7d5010f0384043c6a90a0d01ee20d844a807b272c01ec049007b273401ec5d1007b004c01ec2e5007b00f402c4073802601ce10180738f4601ce05f8194807b012401ec9cd007b272c01ec009007b004c43440398fbe00e629d87d48013273c004c1270013272c004c2e5001300f4004c1270013002401cc03900e7004c305400993960026093800985ca00260248009939a0026004807384b601ce1cc89dc801300f4004c127001318fc004c05100132724004c11900130494004c9cb00130b94004c01300130124004c9cd00131744004c63500130164004c4df001313ac004c9dd001302d4004c3030013145c004ca0300130024039c72d00e7065c039c20300e70a0c039c42900e702fc039c9e500e70d94039c41700e71b141fe400980260026305800985aa00264ed80098b9a00260048073837e01ce4d489e480b301ac30540358b3600d61e68035806a15b2028c9cb00a30124028c9cd00a31744028c7fb00a3138c028c51500a312ec028c5e100a30f54028c3cd006b03bc01a403d824e00f64e5803d809200f64e6803d8ba200f608d803d939e00f64e4803d8d6200f6271803d8a2a00f61ea803d897600f61e6803d8ada00f60808035821a02aa013ca03032d009614189dc80270124009c9cd002700d4009c013004b0e644ee40138806004e02c8013804a004e4e5801385b2004e0248013939a004e16a801393b6004e39e80139392004e21b8013887e004e0288013806a004e01380139352004e4f28013880e004e20280138f26004e0398013807a004a039c05900e70144039c02700e726a4039c07313c9004e4f28013895e004e16280138232004e0098422807b012401ec9cd007b0f4c01eca2f007b118c01ec03d00f725ec03dc17700f720b403dc81d00f701ec043c5ad09bd01ee3e580c0804b009403dc0351091009601a8025804a137a028c04900a32734028c5d1139500d60248035939a00d601a80518ba2272a025c1270097028c3564035804e00d602c8035937a00d64df8035935200d64f28035809200d601a804b80a2012e039804b80f6012e0bb804b8096273a03dc9e500f7101c03dc03d00f7108c03dc9cd00f7101403dc2c500f7125c03dc43700f7041c03dc36500f705d403dc79d00f7273c03dc57500f717fc03dc07700f7019403dc0dd00f703a44ee4051806a0146013805180b201464df8051935201464f28051880e0146353805180a201ee211807b807a01ee162807b892e01ee21b807b87c60d22028c02700a305dc028c9cf009717fc025c84f009702344e4403580b200d61c5803593b600d64e58035871a00d62648035886a00d61c78035935200d62038035880a00d601a804b8c3e012e101804b817e012e3ce804b809601462b680518a4201463f6805193a201462518078806b10d401ac027006b100c01ac059006b26a401ac049006b101401ac793006b0e2c01ac9db006b272c01ac9cd006b00d4028c9c900a31f3c028c5e100a31454028c3d500a30454028c7df00a3012c028c0ab0ae900d64e68035939e00d64f2803583d200d61c78035871a00d61c5803593b600d64e58035899200d631b80358c0200d62fe803580a200d64e8803582da00d601a824e80a30e2c028c9db00a3272c028c4c900a32794028c2f300a30024028c67100a31d74028c0a300a31094028c04b00a315b4028c0cf00a30b14028c53100a31fb4028c3d300a30624028c81d12f5009e0248027939a009e4e98027804e01461c78051871a01461c5805193b60146043805193a20146376805180a201ee4e7807b814a01ee3ce807b8c0201ee03d80b1939602c630d80b18c4202c612580b18ba202c612480b18ada02c627e87b6814b21240134051939e01460bc8051830601460138051810e01464e8805193a60146376805181ce01461c5805193b601461c68051871e014641d805180a22122043c027010f10d4043c43f010f100c043c059010f26a4043c049010f2734043c407010f1014043c793010f021c052c0bd014b0f4c052c0b112f5021e04380a580b2029601380a5871602964ed80a5871a02961c780a5935202964f280a5809202964e680a5939602962e880a58992029617280a58116029631b80a58f3a029605280b78d72012a043c027010f0e34043c38b010f276c043c38f010f1014043c9cf010f00d4043c4c9139501ee31b807b8992272a03cc9d100f3279403cc0d70379009e4e980278092009e4e68027816e009e069802780f2009e013807b93ba01ee27589ce804f1014013c403004f0124013c9cd004f0164013c9a9004f26f4013c437004f272c013c5d1004f1a9c013c2d5004f276c013c2d9004f1cf4013c9c9004f01ec013c065004f2794013c407004f1e4c013c027010f108c043c0f5010f0b14043c82f0f7901ee4f2807b823201ee1b2807b82ba021a013c403004f)) (q (ReplayFast.packedGroup 6 0xce06b803393ca00ce4f18033950200ce364803389be00ce019804d86260136218804d93ba0136026805d827e0176230805d939201762d9805d813e0176181805d812a25e2026c12f009b0c4c026c283047500ce4e78033801600ce2fe8033825e00ce01480338d4200ce09a8033826600ce024803393aa00ce4e9803393c600ce06b803393ca00ce540803383c600ce4e880338cee00ce019804d9092019a019c9cf0067002c019c5fd006704dc019c4df006704bc019c02900671a84019c135006704cc019c04900672754019c9d30067278c019c0d700672794019ca81006700cc026c13f009b2724026c09f009b013402ec0ed00bb03f402ec19d00bb076402ec14b00bb01fc02e4137809216e2026c7af009b101c026c1d90099019e4f18067836e019e033805a826b1b64318413380920842097c00b025f04bc099c05502671a74099c9e302671e4c099c84900b104be005812f8052272a096c5330c2904ae22e812b8766022a054c4ed015104a62098129940612d205cc0b91399048e20981238332048e0bc85f082433024090c483077d047e07f811f93ca047e0f6821082370b6408dc8130fa9044e4e781138be6136a088c56d022321e41e6410d8ce601e201cc0391395037e06f834682171324233410781fe0842080c6e7035d0086108802189da00860f480218e1600864f2802193a200864d28020806719fc01940ff8012278a06bc1ed01af07a406b40fd80ca03f607f80fd81fa040618d82dc80ff0c6403f40f980521a8206bc9cf01af012406bc5b901af012406bc9d501af059c06bc00b01af274406bc0f901af274c06bc63101af193c06bc10101af23d406bc32b01af107406bc0d7047d040607c810193a60406005810193a2040633981018d42040601489ca81f3002c07cc5fd139d03d601489ca81df2f9c077c13317d102ae69b80aa81db03842ae40e98382273a057c595015d0386413897881bf1b9c06fc30912f102be09680ae81bb04dc4f2407b80f6278a01ac5950069035e0a880d7829e0e9a069c4ed01a71bcc109402380ca008e37380238016008e21880238a86008e4ee80238316008e01189ca8043184c010c02105e502c6280847a8053145c014407d939a01f64138408805300a44e6401f8032007e2c0801f83d6007e076801f984a007e143801f9916007e2aa801f8a9a007e603801f9842007e0a6801f990e007e2a3801f855a007e2ad801f8b2e007e03e801f9902007e150801f8a7a007e08b801f8a9e007e0ff801f9a6e007e133801f8156007e00f80b1847202c203ec1eb00fb1a4c03e40cf9396033e30880cf89aa033e3ed804e8197091c31b40c38192030e103845681832734060c82f018325ec060c4a701831b7c05940bf850a068205ec31d017b0be41a540b7939602de024842a808b120c022cbff008902c669c80b19a6202c66a7833481573534055cd4b01571c8c698409b8652026e19189e4812325541b1408b85fa11ea043c3b3090d01e60bc819880a30614028c7e500a101ce3468073939e01ce16b835680a305ec3ad404f8a121faa009c0131399011614980458abe01162608045984a01161438045990a011629c80458a9e01160ff804597e201166038045984201160a680459902011626780458542011608b80459a6e011600c8045991201162a08045855a01162ad8045843a01162aa80458a9a011669d80458ac2011605680458402011611e804586c201163f78256807b03443e6401389e2132a004c0450013273c004c05100132724004c03d001317f4004c0090027272c009c04900272734009c5d10027004c027c869009f1394027c199009f01ac027c077009f05d4027c9dd009f0a0c027c04f00e71cb4039c42900e72794039c42500e7080c039c0a700e71de4039c0bf00e71064039c41700e70d94039c7e500e71e6c0c9404f8026013e4d4804f937e013e224804f93ca013e20c804f81d61f92022c03d008b273c022c5fd008b272c022c049008b2734022c5d1008b274c022c045009f013c039c0ab00e7028c035404593a6011605b8045939e011602880459392011601e80458c0201162fe8045801201164e58045809201164e680458ba2011600980458e3a0116022807393ba01ce03b8073905e01ce059807389d601ce05180738a1201ce28c8073865601ce07b80738b6a01ce0ca8073831201ce36b807381be01ce3b08090808b274c022c0b7008b1c74022c9cf008b26fc022c9cb008b0124022c9cd008b1744022c0b1008b2794022c051008b2724022c03d008b17f4022c009008b004c022c283008b01e4022c073008b1124022c60b008b0dac022c0eb008b1064022c38b008b1f94022c9db008b0654022c045038101ce4e98073816e01ce38e8073807a01ce4e780738bfa01ce0048073939601ce0248073939a01ce2e88073802601ce16c8073902601ce0358073810e01ce04d8073814601ce28c80738f5a01ca03cc9cf00f3014403cc9c900f31de403cc30300f3272c03cc04900f3273403cc5d100f302c403cc9e500f3004c03cc9d100f3022c03cc41b00f316fc03cc0c300f102de4e780b780a202de4e480b7807a02de00980b78a3602de4e580b7809202de4e680b78ba202de39680b7802602de03587a681631bcc058c9a90e5902460b88091802602464d4809193ca) (ReplayFast.packedGroup 6 0x6ce0f081b3819206ce4ee81b3850606ce03781b282d3278c0b4c38f02d3182c0b4c2d502d3046c0b4c9db02d303240b4c50f12f9055e09f8157819e055e4d38156800f188c003c9e3000f04ac003c627000f0e3c003c00702d31ae40b4c1d302d30b640b4c6e102d311140b4c3cb02d3106c0b4c9e502d303740b4c14b09bd03763d780a1950225ea031c94b00c705844bd40078c46001e4f180078256001e0148007825e001e4e4800782a2001e31380078c56001e1c780078312001e26f800793ba001e0a58007800e018e4ed8063916e018e01c80638a1e018e3338063809e018e4bd806393a6018e00280638f26018e02d80638606088a003c623000f278c003c029000f04bc003c9c9000f0544003c627000f0e3c003c00700c71e4c031c14300c71b84031c05b00c7199c031c2d900c70b3c031c9d300c7074c031c22300c700140fa400793c6001e31580078c46001e31380078256001e26f80078296001e0c4800793ba001e31880078436001e1c7800792f2001e4bd80079502001e0b4800793ca001e37c800785e6001e00380638502018e16a80638c16018e1e580638702018e1e780638052018e203806393ca018e1e98063825e018e4e480638146018e06e80638142018e0bc80638db2018e4e9806380c607a60f481dc81bb0f4c06ec4ed01bb1b4c06ec9d301bb1d7406ec0dd044b0eac3ac40a187a602860a480a1895202860fa80a18186028600280a183ae028635f80a180c60282095c9e302570e3c095c12b044b22dc112c9db044b100c112c2d50c15086e00489d48257278c095c4030257278c095c21b025705f4095c9dd02570564095c9c902570c0c095c38f025703d4095c60b02570b64095c05b0257086c095c17d02572774095c15902572724095c1510257188c095c627025704ac112c66713a504ae0e9812b939604ae0958225806e089601482258d42089635482258e162742095c12b04470614111c7e50ded086e31184de8433274410cc6e3043305b410cc1e30619085e4e7821782b2137a07cc67301f3024407c421582c208560768180840f058410342139baa084e18f8dd284130ca4104c67b13c90806032820182b208060be8201939208064ee820185060f020cec17d033b27740cec2df033b0ecc0ca40df8506037a07ac00913c5031e07a806a818b031c06240e5803603960f980e586f2039613c80e586fa039610080e5840a039608180e586c203966b180e581ca0676360819d802a0672101c9cf040717f40c441fb85be07ee0ca89da805b301c016c565005900de01b89e2812300dc4f1405593a601560768090806f015401bc69f006f01ac01bc9cb006f1a7401bc2e5006d07e60cc81f9832e07e650181f98336272203ec02700fb066c4e4404d82b22722013c793004f1a5c013c079004f05e4013402d809a00b2024c5a50091002e005807c8237046c0244045809201160268044824301340904011809a004201cc039009102e600580b88197032c02440cf819e0122064c0c9009107de28980488183002c060401f809a007a070c0e10091030e0618048809f013c0244087810e01220fac42d009102660058098822b002c08a409d813a0122059c0b30091038e07180488027002c00940f7801603da057c0af009100d601a8048812f002c04b41f3809a0efa0f5c04d03d507c6026855e836301340d841e58ff201220f0c37f009101de005807683bf21a402441db8016216a0ecc00b074103c60788048801f0124007c04d001d075e283804883a71f5402441d18f5201220e3c7ef00910716005878e8383002c2ba41bf8b0a01220dec4fb009106ce39c8048835f144c02441a780161ac20cec04d03a5066e27d8048832b13bc024418f89e201220c6c4270091062e005839a83130e640244187801616ea0c1c32d0091060600585b682fb13ac024417b905a01220b1c8250091058640e804882bb20bc024415b904e01220acc4e30091054e2e78048829f171c024414b8b5a01220a4c519009104fe2e980488277169c02441378ba2012209aca65009104ce2848048825f145402441118af60122087c593009103f62cf804881e7166c02440ed8b06012206cc00b07a9035e00585b4813f209c0244095939602562648110807b012401ec00b007b035401e407f8daa01fe36e84a880bb05e402e406782e2065a02ec673032d01360058b8a8093002c4e6402d841e00b6387802d984a00b6143802d991600b6643802d8a8e00b6156802d8ab600b62c0802d8aaa00b62a6802d8b1e00b6640802d8a7a00b601681c48067078c08340178a6e17e2008c36900231a54008c2550023005c008c011097100ae1e4802b82ce1c32005c00b1395008e1d6847a8017278c005c03300170124005c9d5001704bc005c00b0047273c011c5fd004700a4011c6a100470134011c05d00472614011c81f00472054011c2110047137c011c02300570c5c015c10f00550176005805d80520176026805d809201764ea805d934e01764f2805d81ae0842026c049009b2754026c00b009b04bc026c9cf009b17f4026c211009b1b24026c0d7009b137c026c9e5009b0364026c431009b2774026c77b009b0a0c026c06b009b16a40794033809200ce4ea8033825e00ce0058033939e00ce2fe8033805200ce3508033826a00ce4e980338266)))) (q (q (ReplayFast.packedGroup 6 0x4a082cc07020b3024082cbff020b04c40f9401382fa004e06a801381b6004e0c1801381a2004e0098105826a060207fc40313c5038e32780e281f704dc2dc40e389da038e37580e38c92038e4a986ee81c300dc63c40df93b6037e07d80df820a037e479811c818f274c063c64f018f25343934043934e0792000c001008703d4021c3930085000600080c781ea124a000c9e5000300dc000c02b00030004063c009018f2a04063c04912f500060638001939e00062fe800189be00064e78001833a00064ed8001939e00062fe80018e1a000600080df907618d206ec9a50011031e4e880c781ea031e3858043806e010a00bc9d1002f120400bc01713d102fe007863e80d7301c61340438056010e021806b871e01ae03580bf90ae182a035c9d300d7273c035c5fd00d701ac05fc6a1017f00a44e5406b939e01ae2fe806b805601ae318806b8db201ae071897a8087274c021c9cb008700a4021c9cf008717f4021c6a1008700ac021c06b00871f4c021c1670087080c021c10b00872774021c9db0087010c05fc3e9017f02fc063c19d078d02fe4e780bf878e02fe31880bf832a02fe36c80bf8dce25ea035c0f50b7100ae4f1802b85aa00ae035802b93b600ae4ea802b817e00ae4e7802b801e00ae015820a817f01ac05fc9d5017f204c05fc7d30b71020604081c2816f04e40c340918992024205ac561016b165c05ac7231a7100264f1800981c200264bc800982f60022050c4c90c6d024604a80918072013a004c9cb00130784004c9dd001325e4004c0df00130584004c00901232744048c45702350026004809193aa024608f80918e161472020c041139501ee051807b89ca137a037c22d043d004e0be801280d702dc063406382fa018e0b180d680b30e3c02cc8ab00b3276c029c9e300a70b54305403582ba00d605081e0801f02d4007c9e3001f0004007c9d1001f04ac007c38f001f003c01ac053006b279401aca81006b00d402cc9db00b30b5402cc60b00b30124006403593a200d6029803593ca00d64e5803593c600d6004803593aa00d60a880358c4600d61c78035916e00d62e68035806a01663058059880a01662038059801a01660bd805989be01663338059829601664e98059843201ba01ac9e3006b274401ac151006b188c01ac627006b0b6401ac2cb006b074c01ac03500b310dc02cc05900c725ec031c09100c706f4031c66700c72724031c12913a5016626f8059827601660a5806a806b272c01ac9e3006b002401ac9d5006b274401ac627006b0e3c01ac44b006b15bc01ac757006b003401ac063006b1b8c01ac17b006b00d402cc4a300b306e402cc1ef0375014e4e5805393c6014e004805393aa014e31180538c4e014e3158053871e014e20d805383da014e1e580538ade014e3ab805380a6016616c805985aa01660e9805993b6016645b80598b9a01662f780598dc60166031805992f601660bd81b8801f278c007c009001f2754007c001001f2744007c12b001f003c02cc1e100b325e402cc98100b31b1c02cc9dd00b305ec02cc16100b31b9c02cc9cb00b3278c02cc00100b3274402cc62300b3189c02cc62b00b30e3c02cc4df00b306f402cc5ef00b304ec02cc14b00b3272402cc9db00b30f3402cc05900f71de403dc19500f704b403dc76900f70eac171400f8c4e003e095800f8002003e4e8800f82a2003e311800f871e003e3c9800f8286003e370800f80f6003e16c800f93ca003e05f800f89be003e09d800f829615b2000c001139500363c980dc800f2724003c11903f9000609580018c56000631380018c4600064f18001843600060038001800200364f2800d801e0036064800d8d5e0036354800d87720036004800d96ae0036248800d9c8200361c9800d93a6003665c800d81ce00360eb800d8ca2003607c800d8df20036179800d88ae003663c800d828a00360a1800d836a00362e2800d85b200363f4800d9bc20032007c9e3001f0024007c9e5001f2d5c007c491001f3904007c38f001f074c007c317001f0b64007cde1001f182c007c6e1001f0e4c007c11f001f101c007c9d3001f32e4007cc91001f1944007c0f9001f31e4007c00d001f057c007c6f9001f276c007c94d001f07dc4bd400d93ca0036194800d80120036678800d9ca2003601d800d81c600360d6800d98620112000c001001b04ac006c151001b278c006c0ff001b001c006c169001b261c006ca81001b01bc006c6a9001b0324006c97b001b050c006c3930ee100063138001825600060a880018c2600060ab80019bc20006311800193c6000610d800181fe00066788001800e00065ab80018922000630c80018c2e000624180019ca2000672080018c5600065ff8001871e000612a8001897200060b48001934a000654080019c42000603780018772000635480018d5e000629a8001819200064bd80018f2600060a1800181220006370800180b2000602d80018a5e000633c80018ee20006165800182a600062bf8001820e00062dc8001986200060c48001837a00060c580018cce0006023800183ce00060b5800183f200064ee80019ade0006000800d997600360bb800d801a003e360800e80df01bc0d9c0e303671b844bd416993c605a60958169800e05a631381698c4605a6315816982d206ce3c981b38f5e) (q (ReplayFast.packedGroup 6 0x21e4e8808788ea021e04380f58c5203d626f80f58c9e03d600080f5824e03d616b80f5833203d60e680f582de2102009c01301eb0ecc4ee40cb879e032e1e880cb8896032e22480cb93b6032e1c780cb85b2032e26480cb8ada032e06580f582aa03ea06cc1eb01b31b4406c4013939e004e23a8013802603d608680f5824e03d62fe80f4821b06344e7401381c6004e4e7801382fa004e31480138c9e004e23a8013831a004e09380138bfa004e3008013821a004e0cc801385e6004e009817f837205fe1f4844a81eb066407ac1a5036901b630d806d824e01b6086806d833201b62248013879e004e0368013882a004e29d801383d6004a049c2d90127154c04940e393a6038e1d980e393ba038e4e780a181c602864ed80a18002028607f80a1834202860d980a193a202860be80a19396028626480a18072028607a80a1824e02862f980a18c0202863d580a1833202860ba80a1814a028616c80a183a602862b680a18a62028629a80a182a602860c180a1836a02860e480a18bbe028623f80a18822028605980a1814205fe0bf85cc814b182c052c031014b0e3c052c145014b1fc405240f581c603d64ed80f5834203d64e580f5899202fa071c0ff01c70acc02940d382ea034e08c8198805b034c016402181ea0082068c0e301a102a605480d080030004068404581a60112008ce410023034c008401f81a6007a01dce410075045e06981168363034c0d840759c8201d20f6c6bf01a107ae2fa80d083d303d41c941e781ea08320f2c4ed01a1078e37880d083c3170c06841dd9c8212e20ecc0d30409075e07a833082d705ac068416582ca03420e2c1e301a1070e0f380d0837707b406841b981ea16e20dac0f50421059e0b380d0836703d438540bf817e18d201fc9db007f093401f41ad810216fa011c45b0045068607a82e8833b05a4224418b880e278a0b8c40513c505b620f89e282d310644f14163857e278a0afc41b13c505661c489e282af0dec4f14151871a278a0a6c2cb13c505161c189e2812f0f4c04b40c18182273a030c061139d050e3eb89e2815f02bc4e54107862a041a09cc0d302730abc2a6413781a604de2aa854c8263034c098c54b0a9904b62d581f08257034c1b9412581a6097a08fc9bb0011047636884a88237049414f40e581a603966b780e5820a03962d580e583e2039626080e5984a039614380e5990a039629c80e597e2039660380e5984203960a680e59902039626780e5855603960ff80e5815a039605580e59ace03962b480e59a6e039600c80e59912039610e80e58a8e039615780e58a9a039605a80e581ca046e154811b84260982083c40f090904160688105800231e206dc1eb0209035600080d081a703d467840d181ea2752016c5ab005b07c4016c237005b0684016cbf1005b1d4401640bd82b625ea035c4c100d71c3c035cc8900d71504035c54700d7324c035cc8500d7120c035c28700d72fc4035408b93ba022e04580bd85fa20f2026c179009b1b5c026402193aa008601081228103020405ec40313c5020604089e281770be4397408181ea02064ea80818d7a020616c8081902602062dc8081857e020603080819392020604080bb817e1f22040c9cb01031eac040c4e5010315b4040c7e5010304fc040c2f90103114c040c0bd01030fac23d406182b201862ff84de8027004c030c04f00c305f40ec4055851a09da006c00d00ab03d44ea400d80020032019c9a512f9003607a800d801a00ce38589d2801b00cc006c00d00ab05c402ac9cf00ab0154030c16100c303b4030c94f00c325ec030c793009900ce07a80338e1600ce4e98033939e00ce0198061939201860ac806182c201860838061825e272a019c9e30067036c019c30313b9003607a800d93aa00364f1800d80aa00360b0800d800a00360c2800d806600364e4800d80c200360f6800d93ca003600685108067273c019c0f500672754019c15900670344019c03313a501864f180618842018602a806182c2018607a806193aa018605d806193a601860b68061825201863c98061880a0186006806192f601861e9806183ba01861e18061876e0186407806180c20202068c0ed01a30584068c10701a3035c068c135139502ee02a80bb82c202ee4a780bb92f602ee3c9851080ab273c02ac9e300ab100c02ac11b00ab274c02ac0ed00ab03d402ac9d500ab058402ac04d00ab05bc02ac17900ab034402ac0d500ab272c02ac0bb00ab0e3c02ac38b00ab276c02ac11f00ab132402ac1c500ab1eac02ac11d00ab0154069c7c901a504761c1811d86f604760c9811d93ca047620d811d83da1e7a05dc9e30177100c05dc11d0177065c05dc1790177047c05dc9cf0177046c05dc9d3017703b405dc0b90177272405dc1710177036c05dc9dd0177001405dc12b01770c0c05d412b800a04ae164844e823f046c08fc0f5023f275408fc5f5023f015408f411d939e047608d811d93a604764f1811d88060476002811d8146047610a811d82b204764e4811d8fca0476210811d857e113a08dc0f5023700cc4ea404d832e01360cc804d81460136501804d809a0602083c0ed0301036e07a80db93aa036e06d810781da041e4e9810783c6041a06dc9cf01b705f406dc0d501b7036c08dc1830237035c08dc181023704d44e5401381da) (ReplayFast.packedGroup 6 0x1364f2804d950201360d7897a8063002c018c02500631e4c018c009006300c4026c9e5009b2a04026c1af12f500c61448031856600c60f383f6804b0acc029402382c2008e05b897a8027259c009c6df01ad002e005801393a6004e4e7801381fe004e012801393b6004e06a80138142004e4ee8013849a004e18480138026008e30580238062008e011804d939201360ac804d81a6064a009c9cf0027002c009c9d300270284009c9dd0027004c026c025009b276c026c309009b0654026c5ff09bd00ae09f8346804b0004012c1b5004b03fc012c00b004b274c012c1a1004b004c012c01d004b049c012c199004b0724012c47b004b0c24012c9dd004b02844e7401d8992007605f89ce80170074005c00b004b03ec012c0ff004b004c012c02b004b182c012c38f004b0554012c9cf004b17f4012c10b004b07ec26f401d801600760da801d83d6007609f801d81fe0076009801d939e00760cd801d80ae00760fc801d810e00764e4801d8c9e00760bc801d804a007623d801d87a600761b1801d821e007626f801d8c02007616b801d89ca007602c801c804b066c012c9c9004b273c012c0ff004b0c24012c2f9004b0b7c012c9dd004b137c012c073004b0154272400b939e002e012800b8dce002e07f800b8002002e0ae800b93ba002e005804d93ca0136036804d809a016e4e8805b8a22016e02d805d80ce017607e805d850601764ee805d802601761eb805d81160176037805d80ba01c64e480718bfe0222033c0ff00cf0094033c00100cf1b9c033c01300cf002c033c9e500cf0134033c9d100cf1444033c15d00cf2774033c06d00cf02e4033c9c900cf0a0c033c08b00bb0f04033405b829601ea026c6e7009b03fc026c013009b05ec026c161009b25bc026c705009b0324026c04d00b7074402dc0f300b705cc02dc9d100b71c1402dc0a300b704cc02dc05d05a1013604a804d80e213ca012c0ff004b015c012c001004b0134012c1a7004b2724012c00b004b2794012c013004b009402dc47b00b7020402dc05b011b182c046c44b011b014c046c14d011b276c046c08d0133028c04cc1490133077c04cc1d10133046c04cc1190133075404cc4c90133026404fc9d1013f191c04fc039031d02660b680998ede019a046c0ff011b0204046c053011b276c046c60b011b0534046c05b011b004c046c001011b069c046c9c9011b01b4046c187011b01dc046c0ed011b2774046c283011b0254046c08b011b019c4e84081801602064f2808180ae020601280818c9e020607f8081800202060268081802602060d380819392020604c808180da0206040808d8382023603b808d832a02364ee808d93b602360a8808d81d202364e8808d8a220236100808d8506023604580668103004c040c0ff010311ec040c0010103028c040c1490103077c040c1d10103146c040c11b01030464040c1d501030234040c081013f274404fc647013f1c1404fc0ed05a1020600080818a2202060408066811b1164046c157032502060a68081820e02060c489dc804b03fc012c001004b0134012c1a7004b2724012c099004b0b7c012c2f9004b0c14012c101004b035c012c115004b03dc012c04f004b1b44012c1b7004b019c168400b81fe002e009800b835a002e040800b93a2002e224800b8062002e0ce800b879e002e005802581f2009602b802581760096012808d834e0236026808d939202363f2808d8322023608d808d823202360c9808d88a2023623d808d85be0236080808d81ee023606b808d83ea0472012c081004b1b9c012c47b004b056c012c15d004b11f4012c34f004b0a0c4ee400b81fe002e040800b8892002e009800b824e002e02b800b83be002e330800b8202002e0e0800b88f6002e005802582ba009623e8025804a0d3a036c06d139d01c605889da80db03fc036c06d00e3028c038c4e50d9101b6032806d81fe01b6009806d81b201b60368071838201c6078807188f601c603b807182f601c64ee8071831e01c60db8071811a01c62ff807189ca01c64e480718fca01c6038809f850609da046c06509bd01b6032806d81b201b6032806d80ae01b6000806d8c9e01b604f806d81fe01b6364806d833601b6300806d89ca01b616b806d939201b602c806d803a01b6184806d85f201b64ee80558fca0156288805582c6015603689d0803b015c00ec0a7003b023400ec153003b044400ec0ff003b004c00ec47b003b007402ac2d900ab093402ac16300ab276c02ac7e500ab132402ac10900ab01c402ac84d00ab01542f140d980ae036606c80f581fe03d600980f5830203d637380f592de03d60da80f588f603d60e780f5800203d639b81f8813f03fc04fc9cf013f027c07ac0a301eb139426f40678fca019e0338184813f04fc04fc09f0381039616c80e5814615b202bc63100af17f402bc1b500af03fc02bc05701cb072c072c19701cb0664072ca0301cb049c072c2171391015e009805780ae0396093863080af079402bc0ff00af064402bc19900af01e402bc02f00af17dc02bc80100af0f4c02bc9e500af11ec02bc08100af02ec02bc05701cb06740c240e39972038e09680e38982038e12080e39912038e2a080e38256038e5f880e3980e038e25080e3822e0392043c0a1010f073c433401381c6004e4e780138026))) (q (q (ReplayFast.packedGroup 6 0x260b78009834600260cf800981ce00263ab8009889200265f380098b9a00260c98009829a00265ab800980ea0026004801782fa038a00ac793002b00dc0fc400f83c2003e0dd800f80862792002c005001f001c4ed4005802e0016007800580160016048800582c20016002801593a6005601e8015929e00563d580158f2625ea002c00f000b005c002c127000b1324002c013000b001400ac793002b00dc00ac191002b066400ac0e5002b05d400ac0a5139d00160058005801e00160488005802e00160118005801600160b08005800a00563d58015809600560c5801582e200560bb801582ea00560c2801592f600561e98015928a005600a862c802f004c00e400f827e003e0da800f8002003e003800f93b6003e009800f81f6003e00e800f824e003e00b800f8f26003e0cc800f834a003e648800f8322003e017800f80f2003e0a3800f97fe003e241800f841e003e0078021821e00865b98021825a00865f88021980e0086613802189920086023802183d6008608280219bc2008609a80218922008600580219ca200860b58021939e0086618802180c200860d5802182fa0086063802181a200860358021850e00864e4802193ba00866b7802183d200860e180218ea600865ab80218196008665d8021825600866428021814e008600f802184aa008634a8021804200a629c80298d8200a60ee80299c4200a60928029836215fa00bc00f002f04ec00bc007002f276c00bc4c9002f004c00bc01d002f06d400bc00b002f273c00bc1ab002f078c4bd400f939e003e003800f93b6003e009800f803a003e093800f8992003e0f5800f836a003e000800f829e003e0a9800f826a003e005800f8c02003e2ff800f9392003e0d5800f8282003e0f1800f8052003e4e9800f83d2003e0e2800f8c52003e282800f85d6003e322800f8056003e4bd800f8f26003e013800f8196003e091800f8126003e00b800f8bf6003e007802d818a00b606685e280570324015c04900570b640e94029802600a6003802993b600a631480298c9e03a2012c213004b026c012c7e5004b0534114401f828a0092004c1050013276c004c4c900133504004c9cf00131944004c1bf001330c4004c00b0013010c004c62900131c1c004c11300133784004c64f0013007c004c13d001319e400440258762023a00fcdd3003f375400fc09b003f212c00fc115003f054c06f4019810600460778011803600460f9801186f2004613c8011803200462c08011825a00462608011984a004614380119916004609b801180d600460958011816a00461be801183b200461b08011820600462bf80119ac6004611080118022007e304801f916e1c9200ac9cb002b07b400ac1e1002b02444e8401382ce075a004c02d0afd001e0058007804a001e3c98007800e002608f8009849a002606e800993ca00261598009851200261e580098692002624581b4800f0934003c9cf000f002c003c025000f1e4c003c009000f001c009c9e500272a04009c1af12f5001e15980078016001e01280078f26001e01580078512001e6f08007803e001e01480078796001e1e7800798f2001e10e800782e2001e0c580078266001e0a480078412001e09780079392001e09a80078146001e72880078702001e0af800782d2001e4e880079922001e0e380078922001e2418007825a001e117800797e2001e61880078e1e001e64480078a82001e09c80078062001e4e980079972001e3288007840e001e06180078256001e6128007809e001e05a8007850e001e64280078a72001e09280078026001e4ee80079ade001e351800781d6001e0c28007802a001e0d480078242001e2508007822e001e00380358dce00d61a7803596ae00d601c8035891a00d601f8035808a00ea003ce21000f0024003ce51000f25ec003ca81000f01fc003c265000f035c003c1dd000f0194003c0070105004e004801382ba004e0be801392f6004e009862880631d74018c19300630d94018c3fd00630eac018c08500632774018c15d006302cc018c09d006300d4018c17d0063025c4bd402b804a00ae005802b8f2600ae004802b934e00ae4f2802b805600c60f489d280570094015c7930057002c015c01f00570acc015c3cb00570f3c015c0090057269c015c9e50057057c015c9d10057273c015c0bd00570524015c1350057081c015c0c3005701fc015c06300572774015c6a3019d007e4e7801f8016007e012801f8f26007e004801f803e00ae4d3802b93ca00ae09f802b856600ae0ed802b804600ae1e5802b93ba00ae0af802b8d4600ae4e880ce803f0acc00fc00b003f009400fc793003f002400fce51003f378400fc105003f0a2400fc031003f059400fc16b003f059c00fc1bd003f273c00fcc31003f2ffc00fc18b003f0f2c00fc04d003f00ac00fc1af003f0d2400fc97b003f01a400fc05f003f2a0400fc185003f071c00fc9e5003f00ec00fc015003f04b400fc329003f057c00fc1e9003f0c9c00fc1a9003f274400fc9d3003f32e400fc651003f030400fc94d003f007c028c0e91a850136012804d8f2601364e7804d82e201360c5804d85660136005804d851201360de804d80ee01364ee804d809a01461c080518f7e0146075805180a2014e0c9805386ca0e5a028c9c900a30004028404d8012) (ReplayFast.packedGroup 4 0xe0058003800e000e4ed80038012000e0ae80039ade000e002800393a2000e0e280039972000e0ad8003820a000e61880038026000e5ff800393a6000e0df8003825a000e03580038256000e6498003939e000e32880038982000e6128003850e000e64280038a72000e0928003815a000e006800382f6000e020800393ba000e00080038376000e4f2800381ba000e5ab80038036000e06d80038942000e08b80038156000e6b380038ad2000e69b8003843a000e0988003816a000e71080039ca2000e12a800383ba000e6f080039a82000e0c5800382e2000e04d80038022000a007c19b13910006003800193b6000600480018002003e0cd89c8800325ac000c97100031e4c000c001001f05ec007c007001f276c007c4c9001f0014007c9d1001f0034007c027001f04a4007c9d3001f06d4007c1e5001f02a4007c0af06c500260da800980160026002800993a200260f08009837600264f2800980660026710800992f600260058009800a00264e88009939e002600780099bc200263c980098286002672880098376002612a800983ba00260708009838a00264e980098ca200260df800993ca002665c800983c200260f28009800e00266a0800998620026006800999260026009800997fe002600a800980fa002608980098336)) (q (ReplayFast.packedGroup 3 0x6d4000c00f00030004001c00b0007001c001c9db00070024001c15b00070414001c21d00070574001cd6f00072774001c00500072744001c00d000705ec001c04100073784001c6e700073504001cc310007273c001cc9300073944001c01300072ffc001c1c5000706ec001c9d3000732e4001c9e500070954001c1bf00071944001c13100070374001c1dd000704b4001ce2100071304001c06b00073094001c12b00070a1c001c0b500072d5c001cc850007006c001c5390007036c001c12500071284001c0ad0007045c001c0ab000734dc001cd67000715a4001c00300231444008c14300230094008c01f0031) (ReplayFast.packedGroup 0 0x9cb0003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2100100000000000110102000000000100020002000000001120100101000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2100100000000000110102000000000100020002000000001120100101000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2100100000000000110102000000000100020002000000001120100101000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 32, 44, 53, 56, 60, 97, 113, 128, 169, 176, 184, 188, 236, 248, 253] 0x2100100000000000110102000000000100020002000000001120100101000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 88 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 23) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 23 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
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
    exact (j6.mp hpred)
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 118 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 53) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 53 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 124 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 59 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
