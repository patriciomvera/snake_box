import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x10e1c5)) (.fork (leaf 0x1aa1642a853) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x10f1f5)) (.fork (leaf 0x2022043e871) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be36c6b89f)) (.fork (leaf 0xde1b435863) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xb1d5c2b6)) (leaf 0x1c629c51883)))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ea3646a895)) (.fork (leaf 0xd219431825) (leaf 0x105603262))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x4207c0e81b)) (.fork (leaf 0x1aa2744c895) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1e61ec39853) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xd613425843) (leaf 0xd1d9c244)) (leaf 0x1ea2d459835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1de3446788f)) (.fork (leaf 0xba1542681d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x6a054)) (.fork (leaf 0x10f18d) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xde1ac3384f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xca13424845) (leaf 0xc2d7e23c)) (leaf 0x1622b45588d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x1ce1dc33827) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xd219c32863)) (.fork (leaf 0x17e2844f897) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ee3d4798e3)) (.fork (leaf 0xfe1dc39867) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xdfdb824c)) (leaf 0x1822f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 42 [41, 44, 106] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 0 4 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 9 5 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(filled h 41 (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 5 3 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b234464889)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023f4768dd)) (.fork (leaf 0x1922a444809) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ce394718a3)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x12363f272))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xb9d6c236)) (leaf 0x1111a7)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x390360680ca18822024) (leaf 0x133836))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1622b41882d)) (.fork (leaf 0x1b22644a889) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f23a472869)) (.fork (leaf 0xfa1d439835) (leaf 0x13d673282))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xd95ab248)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1a233c66891)) (.fork (leaf 0xce19431823) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1322240c809)) (.fork (leaf 0x16224446889) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0xc9d8c240)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xf21a433829) (leaf 0x115623444))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1ea3945a8a5)) (leaf 0x1c22844f89d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23d4798d5)) (.fork (leaf 0xfe1ec3583b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x128820)) (leaf 0x2023045c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 2 6 (by decide))⟩,(bitC h 18 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 11 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1aa1742a815) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x14624c41803) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1fe37c6789f)) (.fork (leaf 0xf61bc3582b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xb5d64234)) (leaf 0x1ca2d4528a3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ea3544a855)) (.fork (leaf 0x1ca1a432825) (leaf 0x10960b264))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ae27c4c897) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xd5da4246)) (leaf 0x3703e0600b916c2a04c038))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1de33c4784f)) (.fork (leaf 0x1021842f821) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x640a813024043084)) (.fork (leaf 0x11018f) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xde19c2782f) (leaf 0x12de54278))) (.fork (.fork (leaf 0x107145) (leaf 0xc658523e)) (leaf 0x3b05e0ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xe21a433865) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2023fc4087f)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1021e43a869) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe25bd24e)) (leaf 0x37c3005f8ba16c2b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 1 5 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 10 6 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(inc h 6 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 14 3 (by decide))⟩,(low h 95 [96, 93, 91, 87, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1b633c658c3)) (.fork (leaf 0xf21642a819) (leaf 0x12d82a))) (.fork (.fork (leaf 0x760d419823) (leaf 0x7)) (.fork (leaf 0x15a2744688b) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1131e3)) (.fork (leaf 0xda1ac2682d) (leaf 0x126645274))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x11d88a)) (leaf 0x1d22c454889)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1ce1bc34867) (leaf 0x10de14426))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xba15426845)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1131ed)) (.fork (leaf 0xfa1d432855) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xdcdb224a)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1a233c48851)) (.fork (leaf 0xd619c31843) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1ce38c63867)) (.fork (leaf 0xf61dc39853) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xb212422809) (leaf 0xcdd94242)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x10e1dd)) (.fork (leaf 0x1d21e434865) (leaf 0x11862926c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1a233c668cb)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1021f43685d) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xe75c738c)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(bitC h 48 1 3 (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1aa15429815) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x20220438841) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xf61b43582b) (leaf 0x1388c0))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x11a804)) (leaf 0x15a2a4528a3)))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ba35462855)) (.fork (leaf 0xda1a432845) (leaf 0x106e06262))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x14227c1081f)) (.fork (leaf 0x3283505a09c13025442014) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1d239c72869)) (.fork (leaf 0x1e61cc31833) (leaf 0x140850))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x123896)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1de33c6588f)) (.fork (leaf 0xfa1742681d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x720d419825) (leaf 0x79072)) (.fork (leaf 0x19e27c4788b) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ea3b472865)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12be50278))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xc4581300)) (leaf 0x1da2f4588ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1be3746d8cb)) (.fork (leaf 0x398370680ce18823026) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xf61cc35863)) (.fork (leaf 0x13e25c4781f) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ee3cc718b3)) (.fork (leaf 0xfe1dc33837) (leaf 0x144e82286))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xe0dba24c)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 74 [76, 78, 66, 90, 106, 10] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 5 6 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1b633c668cb)) (.fork (leaf 0xc21642a819) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19623c45883) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e639471863)) (.fork (leaf 0xda1ac3284d) (leaf 0x125643274))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xbcd722e2)) (leaf 0x1722a453889)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xee1a433863) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ba2844e895) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xea1cc2a835) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xdbdb024a)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1a233c64851)) (.fork (leaf 0x1c61ac32863) (leaf 0x1308b0))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xba1340e80d)) (.fork (leaf 0x1a22c448889) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ee3a473867)) (.fork (leaf 0xf61d439853) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xa212423809) (leaf 0xcbd9031e)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ba36c4e85d)) (.fork (leaf 0xe21a432849) (leaf 0x11762726c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ea3946a8c5)) (leaf 0x1c22844f891))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x104a07) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xe65c5388)) (leaf 0x1c631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(prev h 3 5 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 12 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(prev h 15 4 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x19231c62889)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x2023e47a8d9)) (.fork (leaf 0x15224444809) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x2023846e8a1)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xb7d68236)) (leaf 0x1ca2b452825)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ca19422825) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xda1ac1682b)) (.fork (leaf 0x1422644b889) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x124898)) (leaf 0x17a2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x720d412815) (leaf 0x12620c09803)) (.fork (leaf 0x14224447889) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1021c436869) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xc7d8830e)) (leaf 0x2f0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1d21a433865) (leaf 0x114621440))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x17a2d44e895)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x144858))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe35bf37c)) (leaf 0x2023045f8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(inc h 2 2 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 6 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 14 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1a233c658c7)) (.fork (leaf 0x104159) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x5602c)) (.fork (leaf 0x15a2744680d) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1da39471865)) (.fork (leaf 0x1da1b42682d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xc0d7a2f2)) (leaf 0x1762b45588b)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b235c64859)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xde1ac2784b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x114a27)) (.fork (leaf 0x1ea1d432835) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x12689c)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ba3646a855)) (.fork (leaf 0xe619c31823) (leaf 0x103e00260))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x13a2540e815)) (.fork (leaf 0x16a2744a893) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1e61dc39853) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x122814)) (leaf 0x10d1b3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x13783e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ea3cc728e3)) (leaf 0x14e29451883))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x108153) (leaf 0x1298a2)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(bitC h 43 0 1 (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 4 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 9 0 (by decide))⟩,(bitC h 24 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ae324638c3)) (.fork (leaf 0xaa14c22815) (leaf 0x12a824))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23dc798d7)) (.fork (leaf 0x2022043c861) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xf61b435863) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xb2d5e2ba)) (leaf 0x1c62cc51883)))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1b23544a855)) (.fork (leaf 0xca18c22825) (leaf 0x105e04406))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1d239c728c9)) (.fork (leaf 0xe618c29833) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xd2d9e33a)) (leaf 0x1ea2e45a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x19e32c6384f)) (.fork (leaf 0xfa1742a81d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x73066)) (.fork (leaf 0x13e2444788b) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1d2394628a5)) (.fork (leaf 0x1de1bc35867) (leaf 0x13c848))) (.fork (.fork (leaf 0xca15426845) (leaf 0xc357f2fc)) (leaf 0x1da2b45588d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1101d9)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xde1ac33863)) (.fork (leaf 0x17e2844f81f) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1ea3cc71873)) (.fork (leaf 0xee1cc33837) (leaf 0x143856))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xe05b924c)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 42 [41, 34, 10] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 0 6 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(prev h 9 7 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 5 4 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x107131) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x19623445883) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e6394718c3)) (.fork (leaf 0xe21b43584d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xa611421803) (leaf 0xbbd702de)) (leaf 0x15229c52889)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1b22844c889) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d239454869)) (.fork (leaf 0xea1cc32835) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x12589a)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1c2344678c9)) (.fork (leaf 0xd619431843) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x19222424809)) (.fork (leaf 0x16228448889) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xee1d439863) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x104147) (leaf 0xcad8e240)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1d21a433849) (leaf 0x1368bc))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x17a2ec5a8b3)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xe5dc4250)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 3 3 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 15 3 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ae33c63847)) (.fork (leaf 0x1aa1d42a845) (leaf 0x12b826))) (.fork (.fork (leaf 0x820c417811) (leaf 0x112a23)) (.fork (leaf 0x18628c41803) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x2023846e8d9)) (.fork (leaf 0xf61ac2582b) (leaf 0x139842))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xb6d66234)) (leaf 0x1ca2d4548a5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ca1b432825) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xee19c1b827)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d239c64869)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xda14426845) (leaf 0xd65a5348)) (leaf 0x17e2f45d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021842c851) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x11518f) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x108a0f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xce12423843) (leaf 0xc758723e)) (leaf 0x3b0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xd219c32849) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1021e434839) (leaf 0x146685286))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xe2dbe37a)) (leaf 0x1161bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 1 7 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 6 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 14 4 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b633c6584b)) (.fork (leaf 0x1b21642a819) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x4e01c)) (.fork (leaf 0x15a2744888d) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1d239471865)) (.fork (leaf 0xda1942682d) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xbfd782ee)) (leaf 0x3a05c0b015229852028)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1b235c6a899)) (.fork (leaf 0x1ce1a433827) (leaf 0x10e615428))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xde19c27847)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fe3bc738cf)) (.fork (leaf 0xea1942a835) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xdd5b324a)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1c61ac33863) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x7a0d40e815)) (.fork (leaf 0x16a2644a893) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xee1cc31853) (leaf 0x13f84e))) (.fork (.fork (leaf 0xb214424809) (leaf 0xced96242)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1181dd)) (.fork (leaf 0x1d21a432829) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1be36c678cb)) (leaf 0x340380600a113c26048020))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1021fc3d877) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x101153) (leaf 0xe7dc838e)) (leaf 0x1ca31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 4 4 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(bitC h 45 1 5 (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 80 [79, 76, 72, 96, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ae33c638c3)) (.fork (leaf 0xb215422815) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x14622c41803) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1be35c6785f)) (.fork (leaf 0xde1ac3182b) (leaf 0x11e635270))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xb4d62234)) (leaf 0x16a2b4528a3)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ea3746a855)) (.fork (leaf 0xd219422825) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x15a29416825)) (.fork (leaf 0x13e2644b893) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e23a473869)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xd4da2246)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x19e32c4784f)) (.fork (leaf 0xfe17c2781f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x610a212422843084)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ea39452865)) (.fork (leaf 0x1de1bc3582f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x102145) (leaf 0x11f80e)) (leaf 0x1da2f45688d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x13583a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023e440879)) (.fork (leaf 0x17e27c4781f) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1021e43b869) (leaf 0x145683286))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x12781e)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 1 3 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(pinD h 6 0 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1b6334658c3)) (.fork (leaf 0xf21642a849) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e639c718a3)) (.fork (leaf 0x1da1b435865) (leaf 0x125e44274))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xbdd742e6)) (leaf 0x1622a452889)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xee1bc34867) (leaf 0x10d613424))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1422744681d) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1da3945686d)) (.fork (leaf 0xf21d432835) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xdc5b124a)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1c234467851)) (.fork (leaf 0xe619431823) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0xda1341680d)) (.fork (leaf 0x16625449883) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1de39c71867)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13466127c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x121892)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ba3544e85d)) (.fork (leaf 0xf21a432849) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1de39c678c7)) (leaf 0x1822844f821))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1021f43d86d) (leaf 0x14585a))) (.fork (.fork (leaf 0xe615429843) (leaf 0xe6dc638a)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(prev h 3 7 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 12 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 15 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b232462889)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x110a1f)) (.fork (leaf 0x15226444809) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e639c728e3)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xb8d6a236)) (leaf 0x34c2d8570a814e28843026)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xde1ac1782b)) (.fork (leaf 0x1422644a889) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e23a472869)) (.fork (leaf 0xf21d439835) (leaf 0x13be704de))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xd85a9248)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe619c32863) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x18620c21803)) (.fork (leaf 0x1a224447889) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1d239c718c7)) (.fork (leaf 0x1021c436831) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x120810)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xe21a433829) (leaf 0x114e22442))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1be35c4f897)) (leaf 0x14227c4e891))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xfa1ec3583b) (leaf 0x148689288))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe45c124e)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(inc h 2 4 (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 11 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 14 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1a233c6588f)) (.fork (leaf 0xc21742681d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x5b036)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1da3a4728c5)) (.fork (leaf 0xe21bc3582f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xca15422843) (leaf 0x11e80c)) (leaf 0x3543a8570ac1562884502a)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b235464859)) (.fork (leaf 0x1ce19c31827) (leaf 0x110619268))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xea1cc2a853)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023c4768e9)) (.fork (leaf 0xf21dc39837) (leaf 0x14267d284))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xdf5b724c)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1b235462895)) (.fork (leaf 0xe61ac31823) (leaf 0x131832))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1aa2d44a893) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1e61ec39863) (leaf 0x13766727e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xd0d9a244)) (leaf 0x1ea2d459895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x104169) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xb0d5a2b2)) (leaf 0x15629c51883))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x2022043f871) (leaf 0x14685c))) (.fork (.fork (leaf 0xb215429845) (leaf 0xe9dcc252)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 85 [86, 87, 81, 69, 117, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 9 3 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 0 2 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x19e324638c3)) (.fork (leaf 0xba15429815) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f23dc798e7)) (.fork (leaf 0x2022043c871) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be36c6b85f)) (.fork (leaf 0xf61bc3686b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xb255d2b8)) (leaf 0x1662ac51883)))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ea3646a855)) (.fork (leaf 0xea19431845) (leaf 0x105e04262))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1e61ec39833) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xd259d338)) (leaf 0x1722d44a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x19e32c6388f)) (.fork (leaf 0x1ba1742a84d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x72064)) (.fork (leaf 0x11318d) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ea3a472865)) (.fork (leaf 0xde1ac3382f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xca15424845) (leaf 0xc357f23c)) (leaf 0x15a2ac5288d)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x10e1d9)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xda1ac32863)) (.fork (leaf 0x17e2844f88f) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee3d479873)) (.fork (leaf 0xfe1dc39837) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xdfdb836e)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 42 [41, 46, 10] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 0 5 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 9 6 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(filled h 49 (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 5 4 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d236464889)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12c828))) (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x11e23445883) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ce39471863)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13a844))) (.fork (.fork (leaf 0x9611421803) (leaf 0xba56d236)) (leaf 0x1131a7)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1338b6))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x720dc1a833)) (.fork (leaf 0x1722844c889) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d239464869)) (.fork (leaf 0xea1cc32855) (leaf 0x13de74282))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xd9dac248)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1a233c66851)) (.fork (leaf 0xe61ac32863) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x15222414809)) (.fork (leaf 0x1a224446889) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1de3a473867)) (.fork (leaf 0xf61dc3a873) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x101147) (leaf 0xca58d240)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1d21e434867) (leaf 0x13683c))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x17a2ec568ab)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fa3d4798e5)) (.fork (leaf 0xf61cc3583b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1288a0)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 2 7 (by decide))⟩,(bitC h 18 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 11 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ce35c678c7)) (.fork (leaf 0xea15422815) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ee39c6b877)) (.fork (leaf 0x18624c41803) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x116a2b)) (.fork (leaf 0xf61ac3182b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xb6565234)) (leaf 0x1ca2b4548a5)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1ca1b432845) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xde19c17827)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23a473869)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xba14426845) (leaf 0xd5da4346)) (leaf 0x1101b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1021842e859) (leaf 0x12f82e))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x11218f) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfe1bc2782f) (leaf 0x13d84a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xc6d8623e)) (leaf 0x3b05e0b015a2a84602c)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf21a433865) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1021e434859) (leaf 0x145e84506))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe2dbe24e)) (leaf 0x1141bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 42 [34, 58, 10] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 1 6 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 10 6 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 6 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 14 4 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b633c6588b)) (.fork (leaf 0x1b21e42c855) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x760d419813) (leaf 0x87)) (.fork (leaf 0x19a2b44688b) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1d2394718c5)) (.fork (leaf 0x1da1b43584d) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xbf57723a)) (leaf 0x1d22e454889)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1f23646b8d5)) (.fork (leaf 0xee1a433847) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xda19426845)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e23bc738cf)) (.fork (leaf 0xfa1d42a835) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xdcdb2362)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xd619c31823) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xde13c1780f)) (.fork (leaf 0x13a2644a893) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1e61ec3b873) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xd212422809) (leaf 0xce595242)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1141dd)) (.fork (leaf 0x1d21a432849) (leaf 0x118629450))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ba36c668cb)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14c691520))) (.fork (.fork (leaf 0x2a43483905a0ac15029842) (leaf 0xe7dc8250)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 4 3 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 57, 105] (by decide)),(inc h 15 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ce35c648c7)) (.fork (leaf 0xba1642a815) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x12622c41803) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1be35c6789f)) (.fork (leaf 0xde1ac3184b) (leaf 0x11de34270))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xb4561234)) (leaf 0x1ca2a4528a3)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ea3746a895)) (.fork (leaf 0x1ca1d434865) (leaf 0x107607262))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x7a0d416825)) (.fork (leaf 0x117195) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1e61cc29833) (leaf 0x1408d0))) (.fork (.fork (leaf 0xa213425845) (leaf 0xd45a1246)) (leaf 0x1f22e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1de33c6584f)) (.fork (leaf 0xc217c2781f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x2102202402803004)) (.fork (leaf 0x19e27c4780f) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1da39462865)) (.fork (leaf 0xde1ac2782f) (leaf 0x12c651278))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xc4d82302)) (leaf 0x17a2b45288d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023c440871)) (.fork (leaf 0x17e27c4b81f) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ee1dc33837) (leaf 0x144e82502))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xe0dba372)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 1 2 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(prev h 5 7 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x19e3346588b)) (.fork (leaf 0x1b21842c855) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2023c470881)) (.fork (leaf 0x1962ac45883) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e639c718c3)) (.fork (leaf 0xda1ac3282d) (leaf 0x125643484))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xbd5732e4)) (leaf 0x1d22a453889)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xd219c31847) (leaf 0x10d613266))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1722d41c835)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1da394668ad)) (.fork (leaf 0x1ea1d439835) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xdbdb035e)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1c234467891)) (.fork (leaf 0xe619431843) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x13a2340e80d)) (.fork (leaf 0x12e25449883) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1d239c63867)) (.fork (leaf 0xf61d439833) (leaf 0x133e604be))) (.fork (.fork (leaf 0xb212423809) (leaf 0x121812)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ba3546689d)) (.fork (leaf 0x1d21c434865) (leaf 0x11762744c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1be35c678c7)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x10817b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x104151) (leaf 0xe6dc6250)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 3 6 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 12 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(inc h 15 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b232463889)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x10ea1b)) (.fork (leaf 0x19224444809) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x202384688a1)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1021041e821) (leaf 0xb8569236)) (leaf 0x1ce2a4538a3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1b22644b889) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e23a4728a9)) (.fork (leaf 0xf21d439855) (leaf 0x13be70280))) (.fork (.fork (leaf 0xda17426845) (leaf 0xd7da8248)) (leaf 0x17e2ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xd619c32863) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x14620c11803)) (.fork (leaf 0x16224447889) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021c436851) (leaf 0x13065927a))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xc8589310)) (leaf 0x1822c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1c23746d89d)) (.fork (leaf 0xe21a433849) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ba3544e895)) (leaf 0x14227c4e899))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1448d8))) (.fork (.fork (leaf 0xe214426849) (leaf 0xe3dc037e)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(inc h 2 3 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 11 3 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 14 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1de344678cb)) (.fork (leaf 0xc21742a84d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x5702e)) (.fork (leaf 0x19a2744680d) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ea394718c5)) (.fork (leaf 0xe21bc35867) (leaf 0x128649276))) (.fork (.fork (leaf 0xca13422843) (leaf 0xc157b2f4)) (leaf 0x1762b45582b)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b235c4c859)) (.fork (leaf 0x1ce1dc33863) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1a233c2884f)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x2023c4778d1)) (.fork (leaf 0xf21dc39867) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xdedb624c)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xe61ac31843) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xea1541a815)) (.fork (leaf 0x1aa2744a893) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xf61cc31853) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x122894)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1c237c6d89f)) (.fork (leaf 0x102169) (leaf 0x1378be))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ee3cc738e3)) (leaf 0x16629451883))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x2022043f879) (leaf 0x14d693524))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xe95cb252)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 4 7 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1aa15429845) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x20220438861) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1be36c6789f)) (.fork (leaf 0xda1ac3182b) (leaf 0x138840))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xb355f2bc)) (leaf 0x388590aa14c29051822)))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ba35462895)) (.fork (leaf 0x1ca19431825) (leaf 0x106605262))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1422741081d)) (.fork (leaf 0x1aa2744a815) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1d239c728a9)) (.fork (leaf 0x1e61cc31853) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x123816)) (leaf 0x1ea2d44a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1be33c6584f)) (.fork (leaf 0x1ba1742a81d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x7506a)) (.fork (leaf 0x19e27c4888f) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1d239462865)) (.fork (leaf 0xfe1bc3584f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xc3d802fe)) (leaf 0x1da2b45582d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1141d9)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xee1cc33863)) (.fork (leaf 0x17e27c4b88f) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ee1dc39837) (leaf 0x144681286))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xe05b9370)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 0 7 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 5 5 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x19e334658c3)) (.fork (leaf 0xc21642a849) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x15623c45883) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e6394718a3)) (.fork (leaf 0xfa1b435865) (leaf 0x124e42274))) (.fork (.fork (leaf 0xc611421803) (leaf 0xbc5712e0)) (leaf 0x1622a453889)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xea1cc1a833)) (.fork (leaf 0x1b22e44c889) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ea1d439865) (leaf 0x13e675282))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xdb5af24a)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e2344678c9)) (.fork (leaf 0xd619431823) (leaf 0x130830))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1a228448889) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xcb58f240)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1d21a433829) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea3cc5a8b3)) (leaf 0x1822844f891))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x102a03) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xe65c5250)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 3 4 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 12 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 15 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ce35c63847)) (.fork (leaf 0x1aa15422815) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x2023e47b8e9)) (.fork (leaf 0x13224444809) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x2023846e8d1)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x11b806)) (leaf 0x1ca2d4568a5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ca1d432845) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x620bc1682b)) (.fork (leaf 0x13225c4a889) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1d239c54869)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x124818)) (leaf 0x17e2f45d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1021842c821) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x11620c05803)) (.fork (leaf 0x12223c46889) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1021c437851) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xc758730c)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xd219c32829) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1be33c4f88f)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1021e42c839) (leaf 0x146685508))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe35bf24e)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 6 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 14 5 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x19a3144684d)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x4f01e)) (.fork (leaf 0x19a2b44e88d) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ea3b4728e3)) (.fork (leaf 0xfa1b42682d) (leaf 0x13b846))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xc05792f0)) (leaf 0x1762b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1b235c6a859)) (.fork (leaf 0xee1bc33863) (leaf 0x134838))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xda1ac2684b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ea1d432855) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x12681c)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ba3646a895)) (.fork (leaf 0xe619c31843) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xba1540e815)) (.fork (leaf 0x1aa2644a893) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1e61dc39863) (leaf 0x13666527e))) (.fork (.fork (leaf 0xd214424809) (leaf 0xcf597242)) (leaf 0x3643c85b0b416628849032)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x118e2a452))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1d239c728e3)) (leaf 0x1141a1))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1021fc3b85f) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x103153) (leaf 0x129822)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 4 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 8 7 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(bitC h 15 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1aa1642a845) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x18622c41803) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf61bc3584b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xb5563234)) (leaf 0x1ca2b4528a3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ba3544a855)) (.fork (leaf 0x1ca1a432845) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xea1941a825)) (.fork (leaf 0x1ae2644b893) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xba1342580d) (leaf 0xd55a3246)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1de37c6784f)) (.fork (leaf 0x1be17c2781f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x2402803004003004)) (.fork (leaf 0x10d18f) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12d653278))) (.fork (.fork (leaf 0x103145) (leaf 0x11f88e)) (leaf 0x3b05e0b015a2904602c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1358ba))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023f44087d)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e638c59873)) (.fork (leaf 0x1021e43b839) (leaf 0x145683504))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x12789e)) (leaf 0x37c3f8600bf16c2b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 1 4 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(pinD h 6 1 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1b63346588b)) (.fork (leaf 0x1b21642a849) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x85)) (.fork (leaf 0x15a2444688b) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3c43c8750e61c630851062)) (.fork (leaf 0xfa1b43584d) (leaf 0x125e44486))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x11d80a)) (leaf 0x1722c454889)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1c23646b8d5)) (.fork (leaf 0xde1a433827) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x20230440841)) (.fork (leaf 0x1ba2844e81d) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3d83f0780ed1d43906606c)) (.fork (leaf 0xf21d42a835) (leaf 0x142854))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xdc5b1360)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1e234467851)) (.fork (leaf 0xe61ac33863) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16625c49883) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1ee39c71867)) (.fork (leaf 0x1e61d439863) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xa212422809) (leaf 0xcd593242)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0xf21a432829) (leaf 0x117e2844e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ee39c6b8c7)) (leaf 0x1c22844f821))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1021f43d83d) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xe615429813) (leaf 0xe75c7250)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 113 [115, 117, 121, 97, 81, 49] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 12 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 15 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d232462889)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023f47a8dd)) (.fork (leaf 0x19226444809) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ce394718c3)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xb956b236)) (leaf 0x1101a7)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ee3646b897)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x820e41b829) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1722644a889) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f23a4728a9)) (.fork (leaf 0xfa1d439855) (leaf 0x1418d2))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xd8daa248)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1a233c668c9)) (.fork (leaf 0xce19431843) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x12222408809)) (.fork (leaf 0x14224446889) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1021c434851) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x120890)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1d21c434867) (leaf 0x11562326a))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1da394568a5)) (leaf 0x1822844f89d))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f23d4798e5)) (.fork (leaf 0xfe1ec3986b) (leaf 0x148689510))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe45c1380)) (leaf 0x2023045e8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 2 5 (by decide))⟩,(bitC h 18 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 14 7 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1a233c6584f)) (.fork (leaf 0xfa1742a84d) (leaf 0x12e82c))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x5d03a)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1da3a472865)) (.fork (leaf 0xfe1bc35867) (leaf 0x12964b276))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x11e88c)) (leaf 0x1161ab)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b23544c859)) (.fork (leaf 0x1ce1bc33827) (leaf 0x110619430))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x20238440861)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x2023c4768b1)) (.fork (leaf 0xf21dc33837) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xdf5b736c)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1b235462855)) (.fork (leaf 0x1c61cc35863) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x13e25c0f817)) (.fork (leaf 0x16a2744c895) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xf61cc29833) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xd159b244)) (leaf 0x16a2cc4a835)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x107169) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xb155b2b4)) (leaf 0x16629c51883))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3e83f07c0f51e43505a074)) (.fork (leaf 0x2022043f861) (leaf 0x1468dc))) (.fork (.fork (leaf 0xb215429815) (leaf 0xea5cd252)) (leaf 0x388350660c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 5 1 (by decide))⟩,(bitC h 20 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 9 4 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 0 3 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 122 [121, 124, 126, 106, 90, 58] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 16 5 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11ae46f88d914a911a622b889708cf22d418c44658d7a28d2231c38105fd1186522847f148627f422d445f824a049c18b445d95561e2222dc7f9130a254a22bca41112609fc44b445587de0fb417f4453879e0f5418b44519d923b621b4c3691a41113e1b48d1e88730da468e443786d2346a218c3691a310cc61988c2e88270cc46164411866230aa202c3311851100e1988c2686930d2461044018692307a1fcc34918390fce1a48c1a87d70d2460c434f869e300a1f4c34f18010f1e1a78bfe878b0d3c5fe43c3869e2fea1dfc00b17e50d761ae8ba087730d745cf43b786ba2e721d1c35d17350d161a28b8086a30d445b8439d86a22dba1aac35516c50d061aa8b6086772d4c19d834116890e6e19d8b40872728cc326438f945e18fa1a5ca2d069505be516816e816328c405840639462018a1bcc7fd14850dde4668af511a10dd6342878886e723a447e88d086e32914506881312e90dbe47e88ca86db1b9c3748a5486d70c7433e867086d334540008d1686cf07dc51d4365812a022a1b1c3ab00960eca1b0ca390eae2b4c3aa435f96f22dec1abc687014a29021a7cbf706422fe21a4cc15182e061e51d818714790d0e6028a8d180d0cf66188c33037706ec51d433198460c94612432f97c62f845db8a871771041e5e68107179d002e5d2800b06b20d745ee832f17222e845d8800b06ba0d145ee832f17be2f145e38bb717722eb45cf835f171d0cbe5e78bcd170e29fc5c4400b86c20d8c1ae8ba306b22e541ab8b8506a22ddc1a78331067a0d0c1a4832f00163b5c76a8b068017002c58a432f865e2c8a1a4c34916590d0e1a18b3a867b0cf45a5433186622d6a1a7c34f16d10d8e5d28bb486c30d741ac834517922f2c5db8bb9174a2ec45d08b9306bf2e045bc8a7916f50cee19d8b2f06362cc219dc33b16650d765cb832317310d661a2835717050d161ac835d068a0d0419d8b5516ae2d3c5a18b45167e2ccc0bb8b3086bb0d545b2435986a22dca1abc35706aa0d3c5b3435786a22dd21aacb5d00062d7a1a8cb6b063a2db21a7c331068a2d62198c33d06622d2219ec343067a2ce21a1c34906862caa1a4c349069e3b547698b04869f002c5894349865e2c821a2c33106822d1a198c33d06622cda19ec343067a2ca21a1c343068a3b4c7688b02868b002c5884343865e2c7a1a0c33106762cd2198c33d06622c9a19ec33d06823b447678b008683002c587433d865e2c7219dc331164a0cec19e8ecd1d962bf219ec00b16150cee1978b1886630cc419d8ecf1d9a2bfa19dc00b16190cc658d832f94622c5a005ca2d161100260048ad100150cb60048acf00150cae0048acd00150ca60048acb00150c9e0048abf0015001e0048aaf001500160028a65000d0c960028a63000d0c8e0028a61000d000e0028a5f000d00060008a5d00050c860008a5b00050c760008a5900050c6e0008a5700050c665198a2f14a10c5e5188a2d149d0c565178a3314990bfe5168a3114950bee513800a85f3289400542e79442002a171ca1700150b6e4de800a858326ec00542bd9236002a15cc91700150abe48a800a8547208c003429f9042001a144c81f000d09fe40e800684df206c003426d9032001a135c7e50005098e3f0800a84c31f7c005425f8fba002a127c7db001509363ec800a84971ccc00342418e62001a119c72f000d08c6396800684431cac003421f8e52001a108c727000d080e392800683eb1bfc00141f18dfa000a0f6c6f900050766353800683af1a9400341d38d46001a0e8c6a1000d071634f800683571a7400341a38d36001a0cdc699000d06663378002832f19ac00141958cd2001a0c9c667000d06463328006831f198c003418d8cc2001a0c5c65f000d062632e8006830b196c00341838cb2001a0c0c657000d05f6314800282f7189c00141778c46000a0bac0070c4200120b9c0070c3e00120b6c0070c3a00120b4c0070c3600120b3c0070c3200120b2c0070c2e00120b0c0030c2a00020aec0030c2600020acc0030c2200020a8c0030c1e00020a7c0030c1a00020a6c0030c1600020a5c0090c12002a090c5f7001104762f88008822f175c00441158b9e0022089c55d001104462ad8008821f115c004410d88aa0022085c45300110426228800881ff0dd400240f786e6001207ac371000903ce1b7800481df0dac00240ed86d20012075c331000103a6197800081cf0cb400040e586520002071c32700010386192800081bf0c8400040dd863a0022065c31b0011032618c8008818f0c5c00440c5862a0022061c197000903060c98004817f064400240bd831a001205dc18b000902e60c48004811f0534000408982960002043c0cb0009021606380048107031400240818186001203fc0c1000901f605f800480f702f400240798176001203bc0b9000901d6044800080e7021c0004071810a0002037c083000101b603f800080d701e4002406980ee0012033c0750009012e0398004809301c4002403180da0012017c06b000900b60338004805700c40004029805a0002013c029000100960028025000d008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x18963688a368bf31e9c51f43c78f4628fa1dbc0090bf10d561e383b717d62fb45f18be1065e18941db8beb065e2f845f18bed0dc62f3c5e98bbd174a0d52312ca35025a2f345e98bbd174a0d521dbc3b70c4a189c1db8ba506aa2efc5d383a30bd20cf41ce83410bee0e6c59e8a6b167d189e1db8bb9177a2e941aa4625976e2ef45d283548c470c1416b46219bb213ec6ed461f947e1eec28a41db83b628e230ec8e106ed0e1e1c3838905fd186e3b284668c33204c2424617947606d40bf83668c2b232c57988d08bfb291c2fe851c8c2728ec0bc82050401047e08f8a368bef17dc5a843b987723a72308c3b91d350ede1db8bd8867b0cf45be45e98bd22e2a307c04100d60eb21ebcd8907ae362a306cdd9116e376a305c3ab01e60eb2304c005062d181e67d830719f118166638ca31955180e6c488631b15180651a80fb150203e22ffc7b50f4917f641a88ca8bf726dc5224517876629a41d7408f811e02241b3406180c2192c51b4447888e0dda0ffc1ff147512fe28f8ab70a2d126e45988af14a90efe5078359947a0a54147434f947e06b416e82d28627152c0d28522860f0c1c1a7831314750d3e3e68a36860f28fc1838a3c869328fc17284ea868b12fc5244343885e22dc5204331863618b20b5c16b093628e2005c3430bf60cc41a4835118260d3c0058ba5068a2eb41df832f1781002e1df832f06b22f145ed800b17e917ee0d88c3c8687314462785fb187e0d0c62045fb86a2303c200841307d306c461d435187d217ec1db8bdb06a20d645e345fb97e20edc5eb8bcd179e2fbc5f18a8917c10ede1a88bc3174a0d5619d8ba886a30cec1a28bae86770edc2fd85fd06a20d542fb833a8bfb0cf45bf45fb8bd22e322fbc5f7146e2d343258b4e8bef2d340308b4e8beb341c0038d088be335140028d468bdf354c41a8d548b57382c4818e088a7314e45218e6d135a39ba29cca391cda14e473743b994863a642d58e9686bf3ae41968eba86bb3b040048ec286b30d145d9835d0bd20d645c8434587720d7c19e834486bf17a45c7433d96f20d7c51a80a116f506c661881b118620cf451f873b186506c651c8c330362291a2f6cd37102a34e2143c287147917ae18a88311195014e51d820900a612022f4cb87015e2e222f2cbe117c61bcc378831883f7360c6cb8d991b12362c6be8abb1ae907de31886b4817728ec0fb80bb03f5176618c8323062d175e31a87588bab219443583188ba718c431645d1830e02bc14345cf9486255457489568b9b0f9c1ee83168b9714e41b145c980820f9c1d64291852228f22e2c5ab1485164e2c98a488b831d4c51c41bb83761cec51f45ab93da16ac52445bf946e1b442ad85bb8dba0c622bfc295052e0a6c18b83d90afe294a2dcc22904560bfa2dbc9e9123a276a2dac7bf05e228e22d8c0ed062d16be292852f14a516b640988aa8b4f1aec51a45a594f609ea0f0ca3902c608140f045a3852e058c13e45918b5e0a6c13c457f8a4a0f6c1d9457b8456022a030c0611475159e06a80d705fd157e23e847b05fd1576520889715d222622adca370da2066c367455988a60eb2166c2cd05ae2ab43d74557912629022a8c95114850a8e45582a31141153e14b828e8a9b0a1c14680bd0a8b0a6418b454385be0bd43d245419ca22624729453f84ee29d413d453b948e147c55c85188a6b28f42c58579050d0aa665b82a9197114b66d788791b6114ae33d86b48a531d8c3af8a548a4f1d843b38a548a2b28fc39b87730f49144e5068a448a1b20b418a44ff905a233227ec7bb0f4913ee45d88b90631120e51d84830a9a13e654881fc89ef28340d188aa89eb31b464144f3996e0a7465c44f191562b7445244ef91362902276c693090d13ae1668a3e89d31b7c3ad87e289cf25e4576897c83db07c40f64123946e0c2409144e58e6e138e387870689c3145c52344df9d020ca474144c991ca1322151c1a30545137651f83030951136e41488d289b339447298995132e0c6226bc813141a228226aca370616048a269c123146d12963dd84a489a3240424340af815e1a5451b44cf9b563702266ce15064e385a262cea30989132e55e8594899320a446944c78f5228fa195c32b1d5913161958eaa8987260c4c08a54898328245018a54897f165c553858c897b25ec52242cf947e0b3c55282ca897728243e58a28897328e43a982310ea112be2578a388963283425844b78e260c6225ac5a9045a164a259ca3b0a961202258c81311410cae753832b1d5112be10182110e9d02d63ba87730629006600c80b4895b20a424f44ab91fa22a2254ca3f047e0b2a0f6c1ed0ea108061008a3a894f241c46744a5947e1f1c11a82cc894728145058a548943203442942a385460c62150ccb7054232e2249ca350f76124a234c46914810b2e1658a3e893f23f446a449d8656176224dc719148502be0578a3c85ab28fc18482d4893324741b8449785aa28fa24ac5911491124e51a88e50d690dee1bf837b05fd118e1c184628923228413788a6891f28f40bc8290891b089c16a448b847e28f2244c8111141121e4548aef114d121650688a0890726dc240c1fb147511fe00489b5141228a223cc85715da216a23bc9d5149111d6495892d062911ce5068a4888e31ae451a446f91ee23fc52a446d8b8e28f2233c8b108cd) (ReplayFast.packedGroup 6 0x1c8e6c78da28e430e746bc471f9aca35e22facd651afd17be2fa85ee8e3b32f46694719997a3362383c5d9194d1c166488ca68e07324465644038806320a0d8c1b118bd1c066228c5e8dff06c462c4607988a31622f8c5f10e3e377a2f8c5ed0e3a372a2f6c5ed0e3236da2f6c4310e0e3692218c3f30c0e36421f9c39d0be235ea1cec5ed073a0fcc2188d2a8bdb17b46b3439d8dfa0e743828cea8dfb1bec3818cd48df719543808cbe8cab176437f8ca88bb3176437e8c928bb3100c37d8c8488070fac2018c6e87d706c41f58c5a86cb0c74009845506c906c61e181b1188d13a60dc8a3f034a06fc2ff8a38800f1f0c00384e881170c7406a8095047a022a1f3c3e710d221c41ee85d889cb0c84493877309c9194648986548bcf26e43914555942a1c8229cca1d0ca1137e50d88c288a3286c40042258aaa08921a6c5e7069905c62f3817086770cec396434186762f4c1a0853917d10f0e19d83c308a22f521dcc4df07711c9639283b88e53137c39447998e4a1ca23c9ce4f1cbd1e467268e5e8ef7393c72e47799c9a39723bbce2b1c791d8e7158e3a8ebf37e4227475b9bae37aa3accdd51bd51d5e6eb8de88eab37546f447539b56370a3a8cdad1b811d3e6c28d9a8e9b361c6cd474b9b0e36723a4c4111ae10da666f83688e7733841b4473599663322399ccb519951cc66458c9c8017002c63d472f801631e2396cbd307850cee396833b17551cb65d38bbe86bb3ac41ae44139d5e0d72200ceb11d690fa67578eb486a30d44631439b86a23182005c351001631921aac39b18910d4639683e9082610041aa835118211cb61cd8c4c8e570e6c625435d9d660d72195cea506550ee674a83b88e533a4c1dc46119d221842393ce8f0c21137e73584de8e4b39a426f45f79cce17da2f4ce650bed16ae73185e8889f381c22744399c0a10e2266ce03099a16ac70744cd899a386a38fcdc70e3b36cc38ccda10e0f3634303cd770be317b46b144119a661042202cd3108090fe669683f88bdf34a41f945ed886217bc2f88d270bda34ea2f8c5f11a9117be2f78d5686d333d41b443c599e20f121d1cced074517d6674839c88631c1421885f519ce181c67e45f58bea342a382ccd10e0732ec380cca50dff323c37ecc810df731ac201cc5707d706c462143c397ce0d020d8c5390362100c1f58c0917ca0f0a0d8c1b1186914e65e88451974e2eea19ecb3f06790d7e59e833c86bb11441ae835f1d7d0d761ae8ec688a3114429c835f1d7914e61ae8ec489bf137c73f85391ce9137e26f8e888bef17dc73e85391ce517de26f8e868bd317a473d85391ce117a626f8e84889f113c2d58e12889f133470f4439887216ac7084439899a387221bc4370b56383221bc4cd1c31104620884370bda350a21bc5f11aa110462f78d5e880b101420885ed1a8110462f88d4e880b17bc6ae43f987f210142f68d3e880b17c46a643f98bde356a1f9c3f307f217b469e43f98be2352a1f9c5ef1ab10da61b483f30c0e34121f9c5f51a250f1622783c50c0e340a1e2c5f51a210e8e21c83a30c0e34021d1c5f51a1d0e7621b839d0c0e33fa1cec5f51a190e6e1cd841106aa30341fc439b836230e21a0c341080a0fcc1e28c0a868306c461b433d874617a419e839d06820e6c2fb46398c72011451a46f9948a248c52146f79cee17ec73c45b19bfe37f42d88dfd088637fa2d8c8e3148115fe14c857e866700041d983630b620cca2e3c5c70b5a29122a6c54d147915ee18e80ad0af5054e19081b502fe054a33bc0011062203c3f64349947e06b41a44671863a19dc33846f5863a024c04546e9863a033c056808a8b4b0a5c0b185a50b45174e18d85d289c70c8427145b78b6e29222a7ca3d02f2153a295c52b14691b9e18e8670897728345224009801212ea1c2c38506dd1b5e18387ce891b28fc16f848c897f12fc52342d1946a1adc56d846483bf28fc2758a9b05a102c603880af0161077651c81dd1516077a0f6c1ed14711b563d38a3e819b0c8c06645958b2a29222c6c58d1491165e2cb8a488da7001c3f146d18eb228e220dc41b14811b3e00087ec8d7b254c52146bb92ee291235cc97f14891ac64bc8a448d57001441246a792ea29122f9c97d14890cb619685f28d4b1ad451a46a38d6e28d2350c7a9147d1a7e3d28a3e8d3b2264520469b912a290223fc90508fd1a660c38a330e391a5e05780b08d2b0004199468b912e290222cc32102a5106620c8a40883b1074520441f883e2902211c42314810c9e1938458884310845204689864a1cd22b0c31d011503e607c8a348207040c51a40fb81f628d207ec0fd146904060808a3480670c6c01941fd83fa28ea0cec32503390ca6194856083f307e451d468783ba28e2337c1df1471147e28f8a468a331464523451d8a3a291a28dc51b148d19b6190870685170a2c51e428d851a28f218fc007063d0a3e1478a3c8a431484523466b92aa290a334c9571485199e3aa8a388ccb1d3c51c46638eae28e2330c7511471197e4ac8a428cbb0cb4511465b801228a232cc9d11491195e3d58a3e8c9b253c521464b93b62922322c9d71491190e4e98a488237046c51b4119823228da2c7c58f149118fe1688a3e85a70b4c51f463d8da628da317c31d0ce118b636b8a368c571b3c51b46298daa28da313c7ad147d))) (q (q (ReplayFast.packedGroup 6 0x25c19c82fe93af28344ee49d59aea364c6ca86031ac21c7a2ddc6db0b75274e4f58a4293a3076c05f868690af14c442b48cf9052239446749cd84ea030413c49cb867e0eca4e4c1290256294a4e2ca3914861c5c4d68660938326b41be851a937f29244e0847d137e157a4e0ca490b5216542cb823708a926fe22a87e6937b0cbc1e1805b17990ea61d48ab7076126ee2d4841a92d3241c4654917864a0c62277ca4109de1a6a37bca430dee392c3c9897b122d0d561af8c55147628e4620894706aa3174638475f8dee245a392c6f70e4916c62d8875e886f25a42d884368b571bdc2d544cd8b621332395c35f0e5517be49385ee873b0d7c493833d073a35fa1fcc92707f11bee1af833d0df63362202c92708091d26493874887370d7c1cd49b986be0d520d8c33d06be06c21a8c35f06a117b619e892706be17b46e443f386be249c19e83f28e430cf41af89270e411c1e1af833d0e0d19561af833d0ca910c619e835f124e10c46d146ff867a0d7c37f46fd86be0cf437e49b7867a0d7c37d8cd288070d7c19e840287d70d7c19e83ea87870d7c19e83c2865f0d7c19e832e8bb30d7c19e85d919591cc600587308f331bdc3cc43b98dee0ee2394c6f70e5117de37b85f68bd31bdc2f4477792d21dda3b1c9690ec510e62d88438889f16c46fd844e936325a4713448d92d238a20dbca3f060a12320d9c1b3036e0bfa0e0c1c103860bfa3c7c4f319891e363c7878d063126be2ab832714a526964db84e0934703d418b49a194721b4456f85c083f307e454e8200933b36241f38d8a932b291c2a581bd09c1264e1ea803f0761077e51f82df03bd263e5f186e317c1263640e891d09cd09f60b5871704f9262e09e813b0b5d25fe48e881d0cd125f651f81b906060b4a4bdce591cb615047208e4492f328e431889778f8a198231fca3f060a034c31f4975867a0d7c62a840291af0eb42abc3d107a6294a20bc8fd11ad0d5e1bc841706ae155a4b8c82f11ba233207eca3501fa29d4080496f948e14c40d2851c892f0c0c24b476198ce251c3b08a3892db0cac39384c512c520ae52284e71026130c4da86a6904f209c41583148e5f2624522427f8f76027c51a400b86be1cbc4b68c5312d609fc005496d8736002a4b5c947187d25a671086f91c450d7e602816b180d0cf64b4833d0c720d7a4b4ca3906be011c19e49639d6e0d7213fc35506a101460288035006509b613f826d1151016e5f1812d17c100de02d803692bb09fc13688aa806f00dc01949598c7a060c315495795b21a8a370c6df0dc22952277cadb09dd255651b83190c8e16fa027c035009e00ca4a9ca3f03720c2416748ed888623b45204951807600ca492c0a90119201e51f83031249068e45088071156068c18c494f98ce086c634434198aa181a19dc20b14a50cbe19d832f0681026e04d87de929b35a46be494b98ce1d7463449499ca22694729494798ce083463449438d260c5249fc8b50d22229a49ece331c8907661f48412838b07640e2868a847b050418b423b847608f417f493b8156033249ccdb11b7124d645581a311411c26384866c827f2f8c5f0813f028a0c5a498c931146d24ce0dd8a3892630c2408c492f9b7a24ae6e88de4811b02342b049299bca37d2493cd23068e3492492c1b905950d6e1ad8694900f201c455829f10b912a618284a8831b19840c68662924738dc48dce491cb124661a18316922f1e642f4832b0e4e0fa42628412922b325465549138eca19923f6c7ed148d241621788a89207119c18c8807115523fe33c862e91f328dc36d86910c7923de524823511eb16a42c748c7918e291a479c6930c5d23c651a88eb0c6e23be51a86850f8a1a92474ca4703721382463c1b9118b152c27048c3830e1a9a45fc193031e1a8a45ec86f10da295244eca350db619fc238489b948614c451c8717135a19a244cc5fb0a350d1e1bc83471481225e46d88e709851fd62fd854b10a519de3fa8676912b290c334881d0316064433248938a62010c1d5489185162a44146488b9472182c3ef868682931be443e41478292051c52943c7878e2b8c35048818b6a0b74350487d8fda28ea43dc1a905fd21ae5218a550986269c33548038fde200c36748678f921f2c26148658ab618940c9881c89cf139c522486386060b5a42fc7390e6e0c520cfc15b033e11622e5c3630b96215e4d68a38907f1cdc27148398e2a0c62144c6690512154241bc91f12420c52412c7f10d9d208e0dc81a514721ed40dd86269043247c3fe40678092019c080481f85fe16e40a9481d930a261c18c46718d1a19c240dc1b9034a28e40dd84fc8147028c40cc3571469205e18383030d41200651c82090082077227cca3b09f212023fec7f30ced1fb628c8a9d0a411fae17e830d14a51b563e487b30da91fa619c86948fcf29242d482390b251f9652085a9012e106a25ac4b514911f8e122824305fd03ee51a82ed012603ea3d8c7c90f621a823f0c17f08b11f7e1028209062d1f7604f841a8fb70c0c17281a105ad1f6651c82ed02b6076a3ebc91d14851f3e01c81bd00651f3604f8a408f87249449383148f5b238c2218a408f57238c46e88e1146a14c402183ac8f53290446e8556820728d40818a7701f91e9e7188e42886f389470084368f4b37746f747a39b6a373a396cdb51b91) (ReplayFast.packedGroup 6 0x29621e8a52805b16042b685e3005a02940ab836314891566305860e86c72bdc2ac8321147e0d8c4eb8745016a1ff4337460f8c1e0c5a42bc7ad11a120666f28e591bea392421c87f3891a38da3e6ca390352043a3d4c54b06cd15f646e87cd09ed13fe27f88cd105e02d22acc9e90ab1055e2c085830ae615f42f18a3f005a15b40ab83210eea280a3a2c67706c602d2340cab1083d102e340831882af290c0ab8745081611623a2ca3f146a02242a186a1060e1d144f483770f5a107c12c828e8e8b1d145228a0d13b91e564c48a448e8b290c48e8a448dab027c05087a882330464540811a8b6b02bc45044f78f5a237420f444782d61932052c0a5148a2474521415f815e18ba0aac8fd11410296016856d0b02055451a80a5068e057a052c155005a178c2b6857d0ae6160c2c0844709ee28fc51a85430112076c4e383c70d3e0c1c52189e902d619ac3a280a5083e096414744f782b628e2223c157081611620afc3770c3a1eb4211415582be23f40aa4443906225a20afc57d0b0616d42c0856d005a19bc223815f0112111c19084f7005a178c51f856d0ae6160c2c084431486076c3f980b5062a0f1c1838287015e18bc443837682bf28e40af8a430d7a1fec1bb87ad070a224a337ca41084629dc20e45b5881611640da8a3a82ab111c2be8583068e16d451e815502a628ea2dac615068e23443d688cb106a111c2da8447068e076a2daca390352010c298860b062e183c33786bc82ab05540ed8a38888f00b42b68581088e27a452144479482111c520809f083d15665208441013e107a27eca3f10be13f227bc32106c5110e520844108450de60a8814d09ee28fa052ca4108862ac435280a50839076e0ed8a4286c70534501402d8b0615f40168363036a28ea1b1c40b08b1055e0da8a3a818b290c4f4891d03b500b6062802d14820ddc3d688e111ba1b5451a8a41148627a42ac85b502ae290452189e90ab20c5c1b1837903b6247452246d582b628e22dac38500610d8e1c283628ab3290c0b589ad0cd2247452245438f76056c51c40c5818a290c48e8a44881b217c2a140c5805a29042ac83850afa160c062840d147515662ac83768143028440c410f947214c40874559947206a44708a35008614c43ec440d8112054c51e440b881a28ea062c57d0b06031422c81b51475031652280c5005a178c2b98583141a290451f815b02ae290c4f489dd0eea02d442f8a4112e2290c4c1898102d628fc2ac8a411486260c4c08003103a102c1bb4559862e03d407f83770f5a23841d983b1146a215c02286610f2a1ecc23f846a89ef1ed442f869e88171eb44708a35007e102c145825904a21802205ca3f146e1b5423589090f96232c0be855a83b71af456f865e821f010c0ed40c582ba0c8450140bd86fa1562051c157052e14fa018c0f501fe145a016c10f0a1e144406280a30bc615b42be85830b0202f4087850f0a22031405183210bc628fc2b6857d0ae6160c0188041007e01240168a39146a102c3ba8a02881728fc3dd86a1060e280410040318b6a102c2208321147e00c40018a3b13e6291428988fd1026135c4e784f709ad273e0578a43050e061c4c64031946e240430a83ad00d600c450189e10eea02244f283c6881728e44ff840a8b6b28d42da8373141102f605e83730c3a106c07a89db062d02f651a8441139e02f418b80ff139623f430a481190221b3a505c9eb13b928261908a3f06de280c4148775075a1a840358031060e280410045b5947e1eec2da440b9486102a501c36f11fa20cc2f54141946a050417580f8940328ec0bf8a3c821f03142be810f106a0dba145ca3d051e29f414541fd947607f453781fe817b055c22c80bd04ed27fe0ad82ed04e927b647288cc8b6b28e451f815b0b6a273c13a43bf8882224a08bc3470fe6106a088ca35007e1104080410f947606d428e40dd83761472064c2f504e9031605185e30bbe15b42be85730b06142428189ed0a6211640ab8a390192031452140c988b2032451d89f303fe023c0178317085a109c2d740c9946e240451e88cb11a2110c0648433022e2914500828a819316bc51c8a3f021e109c18b81111476032401789ff03fd032651d89ff06cd031651f80c5078e0c1c1df80c9123a2912064ca3f13ba0f1c4f5830703fe03740648278818b1db451e8359052a031413c4a01815e13424ffc81710621efe41980b482231efc3dd80f9007e28d2086c10d0222294a4f9c30b147927b604489ed0816290a4f6c27704ea045c06385af085627b452285ad91fa16b24f0ca3d02a628ea4e7c40b1485103604481531479102e4f58a3f0eda27b44ee891d1489028e4f0853113c2140c284840b081a178c51f85db0bbe15f42c18a3904fe273c51f8a390146027c24949cf8a4a290c4d689db13e628e451e89cf02fe28ea4e7c5e3147e28f44e389cf0eea09fc2be85730b0611640b582590aa20a2c147830714fa17e451b885f04d6240446549f3898e0c1c51d89f302fe28f24f9ca3b147211640ff836702d600bc18b80ff085a109c1d48a530c72085c33249f186160d9a4f0c9e1013e28d447284ac892728d431b849293db283452249e7923a28344ee49e5860e08024f0c57d0b060e144f0466f82d619ba4f0c40b081a0ecc1b180ff062e276e51e815702a628ea4ecc41f0846)) (q (ReplayFast.packedGroup 6 0x181256ac47115aa119215bc2a714790ace15b82b3062d2c1663e822f18fd2c0e52385310fd91e3e51e8ca3195e1e3a117c22f14792c0602083d509392b960b9816915c92bfe02080bc95fb1fcc7244af7906220cc18a4af382e605a440e8a4295e3011c1d54aed9486261432f487b835e21ea575c71d0bdd011e31c804714712ba602386a495cb20745214adf948626140ed4adb996e0a9465c4ad9991a13cc64a89e495a70c140d682e501a6178c16b4ad197c62f8437786ed14a92b3e5d28a37179e016c1f54acd8a66146a565c6cf06292b1e5d28a37179a263c1f549e18a8a0a421e1cba507862782549cc9719562a4a562c4391b012b0e3b4876b06290d262b383489583114c1568556957f291c2f18aba87870f0c197898f179d2aee0d68ab98a62146a55ac1b910c51a6e050809f0d352ace01d8a390c722682557c0b50b3e28f22f9c4bd15de17ca556c81d0e26173a2e6cd890b9a362a555c3a31982335a3c9cd89122e362a042c085062d020e20d808308450e8e54383a28bdf2a1c2f743c5950e0f1239dca870e750da6543836887e72a1c1f94721950e1c82218ca870861192e2e2864a8def38fc52284111c921bdc3c98e330ebe38bc2a08e588b3f28fc18182ca8137108c20f833f01350cb62cf832c954f28fc2f18a82820728d401e810280e701bc039828692470b7443144c9920e13223a8cd691b0607ec3a58da90ea236f43aa8dd1146237943bc8a5f12461d7a552c7b70f5d2a8e23686ba953714cc2e74a83947e25f45418806952f319c3b28c68952b36244388d8a952713cc6604a918a66193250cc18d1432198a547c5a106592a3652286a715ee1aea49fc8dd1052235249dc9e913cd039e0738a3a8f7b24fc48147b38f661ef452a47bf8f5a23744494619829e0534501440b881629022c5c005063111a605a89e68817102c23444ef813224ea075ca41116213ba073ca3d0b0203ac07385790b160fb45208001148627a447e8a45123a18643df8a3f060623a42e885fb06e11efe1b787bf13cd136e47e84da95130a6c14a8a528ee3061c147476f8ede1dc418a40a588920292543cce505e2338a1a8c35118aa3172542ca430e2e1fec540c64d14ff2bdc2a846e58dca1bac18c40c784ea031c13b4273813e0bb413a8aa304e513de46e87ad09ee03d420d48f59492115447a4037835e00da53ec15706c9082e105820714a5288e33d862e943f0c5c2a2809d00ff01fc50f8a23019929ee6e88e491bca297c3f944a9895228fa431c22710c529e629489a094ef027c13a44ef8ff213ba53ac901119513ae520842114f6108a169ca3f09d62a1416947338e66328c6574a71948627ac2a841ab8d4606ac35248d785be08d416b4497947e06e424b48678326062431448658b5e235a3bbca3710ce21923b1ca43098629544fb86bc8b630d1c44483bf106a2332166c2cd0d3d12362d8848c889f113c24643f9889e1d8a1d1c3a307f10e6e1cd8c7486a30d4463b448d891a1dda208c48d1c7110162028927082235ca3e3c4051add10e62028d6c85eb37dc21c42f185e228e417a87c714691c560b38714824f28d40938157020126364c68a4492ff25fc5214a6f8cfa23ca4e2c531138929b65068a44806f034401b46df8f921b7c3124677923e19da43ec87d148d1ec63d88a3e94d71dac33e862e8f9f0e0c3e7445b88b6290a1b2c00d06c9245e43485cd10e2245a4e7c9cf147d07e60fc8a3a878f0f1c51f470d8ed21c3439b866c945f1dac34686750c5d0d2e1a3834a8fff0d1c51787fe8ec31d8463447018e561c02534c8e111a1299e506864a94cb28345224a639492157c2c74a619026291223bca0d08ed297e6fa84388e2b1c545214a5d8d26121a52dc05d006514de29b832c94b30b8416c8a5294af28d401c810094a3034c5258a348e2b207438a86bc949f1c443364a4d948a261440586b0949723844684a3381b2036c17f4a318b621d8a516ca0f07ca294a4bdc97b0c1a2902515cdb111c224044684a2988aa29044808a2791c22342512c95108a9047e51b811f14e2134a511c07700f609e24d8cde1099b26c46f884cc9123008c00d8a3d0a8a02ac448421d98ce08746344a21912228f250fc083010e09e203fc07f010a09e250eca3508e22b4c2d3461b98ce31a44a5861a9437222444685509433090418c493b8046008400d8545127525ee6ec84351bb504ce011802117c62f8409f8133146a263c51b4963948638b47198e4b0f261e641958963098a1c9c4bd85e8942f24044654a1591fa1852494cdd1125210e21f2cd8907ca362a427c84f1ae9283e6c583e11b1120be6c48abb1b151e963d284368a1b20bc2864a0992de28ea3d4ca3b03721ea2378ca37120e18aa096c12d0de228d24dec9bd174a0cbc5e78bcd131e034c5db83c2937b28d45dc8ba51379280607f831693cb32ac6604977947218dc4bb49e1946a2ee44de49db9bea1c9c21c85e91247123449142a9807a08240f142a185520a84529493b88be24ea2a2c2970a89275e51a804305da03e23c6c1c3001a0e0c01c878c939f0b4c54182ca910f240430a45b7941a16da3fec90d0c291e3617f856700650cc631883308e8b1eb447283a88cdf056c0f1460f996e1e3465c449d875e2ac41d64363916e1272025c04b00d203e20abc0cf01a20bfa016c02d1485) (ReplayFast.packedGroup 6 0x10dc53e87e71b5d2ec62d4809f04f1051e5f1814717c12a565b38b1f152a1c7c3078aea975f0bd42274bad9b8a2dd227fc4ff12752eae47e893e96ef323464a870316ed2ea66e98de4974f323432a8aeb162a26da454c8b511512d7654483df16b92b0656082ab0aad2da601180ab0a99102e0b6816508152d5e6dc8b6894fb11545ab48eb9466159c51b86f71469026e520844101351e36009801514f91cee008800f0f19101639d840486d30da420247498e761d22200c3690e910cae195840087d30cac1f4475391d61d4a5d1c8eb1b7d2c764758dbc87370e6c58e435186a22c721e2ccdd078923b663988ec97272e8c51e4aaf845e2aba59ccb3914692d065a08a4895a708fc5694b0d961a292255dcabb148d1c560b6871495ab2b5451a45f38be6291236fc6df146d018e030806282df05ac0b74a93972628f238eca93147917be38e85ee974b237420b4ba399461e3c5498b5999b6335c1e28b5884e716a41394ba181261ba25bfcbe317c22dfc09f4b558e0a2d525cfca45130e1c6c2f94b9d9bca37146e84b9b948638b42a087f30ef2392437e435386a61a522bdc0970af52e6652285f30d72284c2e849238342248a4dbc9b70bdd2da66f28dcd16d10ebe1d78a3496af37145ab472f9462379439746fd8a822e3c72c8e8d0df92e5e51e822d04ae0a3a582c28700f60a3a31dcb050d550ebe31d83ae972b330438c4b9399462a4a5aecb5d0a892e466e28dcc8d57119c40e86ab06312e3e05a893a971b173c0b582748df700142a243a38df60e8a5c5c81d0d711aee24d88ac8c5b16942d48a1e8b7f28dc2dd862d0b7d090612086ba97131d546e88a311bca2e1e52f85399c7e29145218e2d0a8214e25c2c4f50e050d7e6e68de506bd2cf60b68b3c8e3b1c1c279871c898b1fcc7198e491c8a396472a85e90989202e22983b08d57202c3fc86aa925f23ac4978a5e97072ee4218435586aa23b258fcd95163d2de66b48b789703376421b4b6587be0c5a09acbe3026a2f82308cbe317c22d9409f44c5877216ac1958611080213141ae413986120b5a09bcbe1026e04e2511ca2306292dee5bd85ee96ff00143724809948a261440486b8907320e42e742a78bde0a8438e42a5996e32e430782a7054a18225bec4111c910e4e030839296f72d3c38e4b2b9b12362c54a8b048d4b2cac35249d5963e20bc4ea4b799afa2d9a5bbca3d09e633025bac439086d2dce192831696e328f417e835896df336c1e24a0180d628025b6cc7111d92dae1e789ca96d3297c6f087f3099a258a5b3cd93163d2d9619286e496c723741bb436d86da20725b0c64710a92d7e025831696bb0f645444b5b85fa0c7a5acc439074610da0dbca3f01a606da5abcdaf086d0d7e52f8de106bd2d5638c8436968b365c3aa88eb146236f43bc8dd116892a2e13b8a8b04f12d4e0c3820096a313d464b435f899a0d7a5a7c4f50e092d3630884c48e471c7c3c98722969735ac6be4b499b262c7c6dc4b47903a12f24edc79911d60cac6de84011ba20d746f289db09892d1640c875e951f00142f2491b99ae0e8a3e7cbb7146a28dc5e6898f0e0d1cbe52f87790fe6392472c86fd8bd225b209cc13914a5190637e85ee8a731de43f9891b0ebd08f6728872f1ca5034602c80d10f9d04ee09d823c889314e432042f385e611245474b43862a29ae3498a6a968316f42ce8594967f1c7c3914b3d82ca119c34884d08233046451b42b7996e0adc65c4b3b81560c5a45ecd89117a362a59cc6350dba0b4259bc30314792cbe3bc84cf165d1ef648587bc966b2024434885496670c1c1474b31940e2952597c75514612cb648388d29657062c2384b2991c21a92593c19303062152592ca3f044e25f2487c90f0cb507666ba8d6b03f635f447589d51b7a0762576c29505212b7652187f915d903ae075840a856732dc1598cb88c5b2b7431641d99ba22c7c6f28db903b12c8e0ad845896430c8c18c4b1795aa2c5c2384b0988ae071418c404d806a0132390c7210e452c164348318950f23f446941d99b9a297c6f087f3099a39247198e591c8a1ca472a832b0bee0764393c7270989249e47087519202234a37bc90114d117c617882dd0d3d10de6cf8b090ea10d7e58486f6867b367c5d28b05150e10dc493833d06be17c46f749639612258a4bacb05174a25d23afcb090ebd1c8e6cf8722873b2c145d28a8707391bee5d28b050df51d4e6cf8752899f367c26741b1974a06c22f6cd9f174a2c1454385ec87e72e9458283f28e432e9458287208e0f2e9458287068cab2e9458286548dff2e9437f46fd974a2c1437e49b7974a2c144db4403974a2c1420143eb974a0faa197cba5065d13d658284f48bb32c145d285d88e632c14398400b960a002c6458c9e86572c2419544c59612131258fcd9f1b4d2c765828c8891db2c1464348eb9b3e36a231dc63b11da0eca31dc8eb0c761a9258dc90b163319244294aa990261ae2026c04d0065165e52485971552163a574ca1311411afe2dd86be91db23b45744b1791da0eaa4aaca37121623e44aa424b843e092c25e4431960a367c5d283f30e462c2c218496d96121ca44b64b1589e63282589c0c304f52c464f4809f14812c3e5828ba50dfe13d44b584028e331c641d14b0d8c8a2be432c4b0b905e35d2584ca451d3e284c7504b079962)))) (q (q (q (ReplayFast.packedGroup 6 0x38fc39a8dc50c1a240437b88cb11a218545dc8d6107860f5c2008a79148638b464d878f0a822dbc21c874d04fa365c3a9875514621de43cc832b0e4e17a472c8e490fe6297c6f28dd1163a14b452e8af680e328f411684f3194624045f888cb14d2234430a8bb90f5a35841e1872b06a2002c39a8335031630fc53c8c9b0f1e1d240708daf00e228f46518ded1d1a03d407b8dd91ca238b422188331cc2231c1248dc5199a2b645b7891b087210dc71f407180e20f5401f83ad0a660ca4522407197e228f4116833501c236bc48086151ac213cc6518a6917720f0c395835100161cd40c58c3f14f2326c3c7874916820f5c46887ad119637b4746854b0a8a37145218071148a170c236834d015e03cc24781b905be0c5c2918099073e0d2a1a6c81311410d2e4c580f881c31054203858e80e316541a2854d082a0384038834b07e20d341fa4335948a240430a8d61147a13cc6518a6917720f0c395835100161cd42f18ccd08020f5c2a5896f187e29e464d878f16de10e43a68e610c1a371446888cb045a37b45f88e3f088620cc1248ad9123635a40fd87530eaa38b45188b9b14be37946e882f316390ca65218003147a08b41a38b3d103a0c4c52e84d114862fe451e4313948621d423387130c990bce6d7852d082a101c2e3849484931ed4561869e803329142a58019037613844808615148615046b085e3199a017c5e6832f0e560d440058a09187e29e464d8733080238b41eb88d1119607cc73087370e72017402b80611bda2fc47468a3d19461e3c5b784390e9a3714306827d1b2e1d4c3aa8a31049238fc3bc879906561c9c2f48e591c921fcc52f8de51ba22c7429685c6849318346e282491c7e0cfc3bc8daf13b509262a78a3d0a8a153418b828f015e02a40bf84d10c560bfc43b879b0002092213ecd831ad22bdc48d8a6b15b10926479831483e708b451e4019803228f20f5cc9503d3279448d4019948a08b4279805f179a0cbc3958351001601746f68bf11d1a152c00c8a430a8237143068ca30e6a398446384e10a4233340d281b503d230fc47a8c5518ce38b453c8daf0c0e326c27a878f16de101471f8b93074235820c5c531062503ce71f8e2d0c1a150466685fe80f314bc1794019845a13cc02f8bcd065e1cac1a8800b1bda2fc474685df0bc633345218541003216f42b18dc51c7e183437b890108da2ee446588d10c2a328c6b0873507ae100403c833f01e636bc71687ab187e111c53c8c9b0f1e17fa03cc06100be015c1a3854500f2123c057818a80f3015c2a28d6109e6017c5e6832f0e560d44005806119461cd420083d70c1a37141a3854b062e04fc04c81b1031602bc14881f303d6319c62a8b6d161e326c3c7871d16de246c21c8d690e9a07ec3a98e6112de147461f898b0e0e0334575840f0bea09f200cca430bc633342ed85df045a017c02e805700c22fc41a3854b07ae240453488d10c2a236446f87ad1ac2153c00c85c50ad201e407a80f7066a03cc124859d0b8a2cf4465831d079623443d6805f00c220cc57b88370e1e076c2a8881d135a17f40f981e9050e2dc419480af135e1bac314424985fe207c0bf8249051d00666e28bcd065e12540708407003212542038daf0c1a13cc39583510016328c39a84010a8237b47468bf500e203cc1438e2d0f5607ac61f8c6718aa38fc3808b6d0c0e326c3c784f516de1c7421c891b0e9a35a426781fb0eaa2c745188dd10ef2379452f87f31c9239644b68e610bd1006617f83f102fe0fdc143828f00320a6434b45ff96de10e43a684cf0eaa28c43bc86931c5a183471f8541199a39843cc832b0e4e17a472c8e490fe6297c6f28dd1163a365c6c18d691096211457b891b151a2b640fa85fe97f320cc425884516af20dc5cc4a798e020d0447644479202204c450427d9b5e2d9c5ab418b91be236448084d10c5621d43e487cb0936130c4d384470c9a1c5c29f40798a8a0c5c2a6809900f202bc4eb84d10c5618a445987c90f96126c26189a70c9a1c4c13e846705e2062c53c4bf7841e0c7a5fac49500e215325efc1b917bd2fae2f180d317d52fce4d685208e131c6c3844bf1948a290c49d87750ee6280a5f7c1bb09c124262a5899517da138247dc6a113ba1f2426044c5899a0bd4262465d9302260c46888fb1212130c3d9865c97db06d417f465d935219725f5c1b90612235a5f4c0030a8a288257dc64515f6190a5f3c7b70d3d2f9666083c48493092412d8494977710e45dd444988920e4a5efc56711ad2b3e51a8bb9159d2f766cb875297b7180c6b0410f94720bb40874bbf977e37925abce2d163a37443ac8a3116ad0d764f48a4286570cac1ae48198ef236e43af8dd310312f664708a86965b23845964bd78d0a28d209bc13717c52f5665183a297a7378417a413981a604e2591c15b02a513fe3e38d80865b237427f4245848a1ba217bc2f7065906a60d48b2297a3263c3204bcb97461d4c5c44b8794622e1a5e4c315106e1c442a84bc78c3211a25e2c8fd11952f0e58d88370d712f06385866c882729145068aa887d30fa42094bbf976a3742497c4390eaa36045188d97125e14e2372c83310622e3a172cbe30dca2f8209cc2e5034204e25dec32f0c0d1b6634886d8977736045dacd9716392ece6e2872c96f302b42b04a7d96f236e23f3c00d1d1a) (ReplayFast.packedGroup 6 0x39841ca8a430a8233343068dc51c5a053c0b08b8f04923a3456c891b081e38fa1a0cca30e3a0d0427a41cf8dee2ee41e1872b06a2002c00c890111a21efc61f8a7919361ccc19a8d611bda18346e28e2d1486152c5228541147a328c3c78749108a05340ae8a6b14ba2e3c56c852d1d1a0f1421c88e9199a073c71f48459202290c4658a450dca0cd46b086f717720f0c5228a3d194607cc6f683950a9623a46668a430a822fbc3068dc51c5a053c0b08249108a38fa484ca11121d21de23e890890d705e418b446d815228821adc35b08da22aa432c03705fd2116279872b06a2323464c8caf198a2dbc21c8e8d00161ccc200854b132a13840e781b511ea36ba40ac94b152e0c62397c8fd090d1bd65218713130e173a1f8c1b90ace0c0c46b40f7948603dc4fa83f08d572ab435546838d061e22376c11f1581185e18586168cbb1d74344464d8b8611341db40eb91c203aa315cbe30dda2f82302ca3712b213443e4849a8bff27f42ff44b7948620743348add096d18062ab85af076517fe52189ab150916de235865c80ff151403f83168ad31eec34f444784260c5a00cc019148a0fdc52142fd85fa2bb2107c20f14a5103e6b481fb1b062c743a58dd10ea61d6c39743f78b6e29221faca5315120bac13c43f19486076c4c180f6879b29fc5484395920e2bdc465436d862e114c02b83cc869b290c5f989fd0e2e2a021a5caf706dd0cd64808614856b06f45f642b1830e0d9a064c7b50191047e15a82b1062d023e51b89c914a60c0408f401986fa187400c8bcf065e1cac1a8800b146e28d402d8bb903620bcc64d873317d633341eb860d1b8a023c2038daf1c5a290c5f88e8d0a9637b419a8ac9148a38fc2a08e6112de30fc4ba8c97196218145b784051756358421c874d099e1d5451887790f320cac39385e91cb239243f98a5f1bca374458e81fb1ad2246c651871c852705e41494335803228dc6f68bcf065e1cac1a8800b146a016c5dc81b105e6326c3998beb199a18346e2808f080e36bc7168a4317e23a342a58a451c7e15045d58d611cc201c42008c3f12ea2e4a047c37d011d0bce53c80df92d62db2047c61d01be18346e285e3199a37b45648019179e28dc02f8bf10a9628d45dc80d1147a08b41858ba1175635840478a3d09e60cbc39583510016328c39a840100b60f5c7168a431d1a0ce45228daf0a8239844b78c3f14f225d464d878f0e3a2dbc48d84391ad21d340fd84cf163a1d546e88a311bca297c3f9877b0f320cac39385e91cb2392471f408f903e023c17f42719cc217a2090c21303f1037e30e80de81fb18d416881911341037e00c8a3701be28d4068855f04722e8451e40df81be238447e88d081bf0df451a8019146e2fac666805b17722fc45e7832f0e560d44005854b031630fc53c89751936325c3998cb10c0a2dbc202837711ba358421c8521146a23746b087ad01a201e43068dc51bda2fac66683451c5a290c02f8e8d0a960e541cf88fd1cc213840da80fd02ae037c19c83cd1b5e04842258a3d0b2e16f45228e3f10ca150417584370c02246c1388b7681fb0e7c1ca8a350f5a11b417980fd079a04ac09481210b5e16f451e43298b7a16ba179c81501be228417f80af04721bd213eca430e26261c335401980321bdc51a407f813201fa0e7ce6109c210dc0d281cf1235079e1758bf681ef290c43589a9148621ac4fc855081c71a4c45040e181ea151200ccca3147a13cc00c830b179a0cbc395835100161cd41818ccd045a24040708a43148a15045648e2d1c7e0df41838bf10a9618541e38d610802240430a8d61119623443958351194628f43068dc51bda3a3422188131066398403880f7158630fc6d780e281c318346e2837d04fa062c61f89b906a2002c71683d7003237b45f88e8d0a9628f465184f3045a0c2c181873501c22f346668daf065e29e464d878f16de10147308521097e0e840f38d6118ce315421c86070e9a13d4267871d0eaa246c5188d6903f62c746e88de514be14e213eca3d00320c2c2f18dc5060e0df41eb8bf10a9639844b78c3f120218546b08ccd179a0cbc395835114f2326c3c78b6f0872232c4688ca3147a07cc1e38ded1d1a110c4198ac315b2246c6b481fb05e638b43068ca3147a13cc197872b06a2002c39a840114f2326c3c78b6f08721d343a987551462290c58e8dd11bca297c3f9823d0ef61e6419587270bd239647248e3e839f2b6461f8a7881c7323453c8c990f1e2b645ac401986fa1bdc5dc83c30e560d4400589010c2a3584468801901c62b2423e8bdf03e6152c5228b3d199a38b45218e3f0df237b45f88a3d194613cc39a8401039e00640718ac908fa2f7c2a58bf1063a240430a8d61199a28f427986f717720f0c39583510016328c39a840111a2232c3068dc5148629142a08e2d1c7e37b47468e6100e230fc53c8c9b0f1e2dbc21c84431066217c1248ad9123610dc3f3852d0b8d073e2af81bd01a22f346518a3d07861cac1a8860d1b8a15047468e6100e2146c61f8a791026326c3c78b6f087203dc6d78b93086e25d448d8be317c22b6437589fd103a226a07bc415080e21e42c9846d09e103ce4c0898306d901c60d28ab880330df42a5807101ba00640dd84b3039e30fc4dc8351001613842f18ccd1cc21cdc6f68bf11d1a28f465184f3148a)) (q (ReplayFast.packedGroup 6 0x2834209893509861f2431c44f794ea2b2427b457d8a62006c00e8afe89ef20d44b78a3a898b28c46f38de30ef21312081c8290f56160c2b681e113da28d4176809f139a2ec42c088cd0afa13dc0438103110e28da3d5ca4111ba12b234dc2ed14ed13563e5847e87bf1c5c538439781021bf2081c45f018a00b418b815702050d8e1c3886486670814199435d8a960df44b7433382f207fa046c0a7011907862f18a3f0eda291452180e593d6279a062c35d14820ce42f18a3f06ba2904062809f146a02742c085730b062b241b180e506ee1eb44728531066628ec0d282a903c20c1c2a743638b022b2434a883506dd078651f83c711020782154c7750ee6280a062c35d0b0215b406283391481031620d87ad06ed021651d81a50a961352034ca4313d214c41a38a3f11c2238c46e87ab146a0e5c176804b0d36026404283170ab201a41ef83e3108a28ec0d2888b05520f1c12c8307063e294c522836313120312422c7750ee6280a042c16304f60a5c51e404b946a0bb44e68a8b13ae012c042435d8bc628fc522800106ba2f1c52147e785da151403f81630a7d185e51d854b00be185a3e1c2ff06f606ce0d98a5a8d032904340841c8dfb290404386810df90bce3958a3b18aa3174179407780ee01f420e472f946a1a1447084708dfb021c040841c8ddb0f0c3958c5d16da2a4a372ce590cab17a44b646439c5a2f2a31fc76b0c5d18e651b881d01e6191c31245b98a7a146a236ca3d0b7215142364605994626da300c90b0d2222b22ffca37179e016c37f45b78d1e18ba2bfc00d08aa025c2b0444798ce31a451d894f088d15c651e822d0aee0a32278ca49141a196226ac20900ae13e225bc81315d11216409890b10a50fce47284da87e328fc16f82270c7d0f4e6468a3d194613cc1f9435b82c62c4c0f1434d87861cac62e8b6d0c0e13d45bb8c8d0caa0e8c58a8718856317fc521401986fa00620f2ca4913d207920f3c829174907963e18642839f0c1c158412182f204820a5c98313021f243e585b68253290c3fc8ade811f16ec50e4019948600641fb8a4480f3133c3aa40198032187451a401987a6211c0e78a37147a0c2c068805f0032023c564847b08fa157c03c8157015a185446884d502320ef43d6812902561134300408f947a13cc0e78bcf065e1cac1a8800b19461cd451b830b045a290c522854117d6333402d805f0c1a3714716801903ca177c2ed8ded0c2a23445258d610f5a1efc5dc8401187e25d453c871d19361e3c1e2891b0872023c45b852d09de079c40985171cc214940a580af023238fc225840f15123a342b98a208297290c2a0860d1b8a38b42428e8d081e38fa047c5db0bbe28dc51e830b045a017c39780af02320ef4225860102960a5417e808f144205fc0ab857106b507960e78a37147a0c2c116805f0a960d340578119077a112c22683f105d604a414a831f05fa0794270434d839e2f3c197872b06a2062c61f8a7919361e3c51e84f30016328c39a8a3717d633345b7840507a6290c522854100b618346e283d71c5a152c3978ded0c2a23445258d610a5a21cc5dc8439069a25d43a68c8d15b2133c382891b0eaa2bac6b48a310bea07ec5b38b1d1b7237446e68de51bc2297c26687f31c661dec72588211066398437e445b8bb601e20f3ca3d061608b40f343bd947a08b42de83bc87e316bc29043d391fa232a0f3c3d307aa0f3c22985450a9e16f42e185571392079a1dec29b05190d06009801710ed0c361e783d50dd907ce2d4809f0882115421241cf9486152c48088d111be073c37c8ac908f6291459e81f3063a1a4c52e855f056a21cc43a80d11382076c25b895913021f2c30241f383e61cdc1ca41f3866a358437b8bb907861cac1a8800b0032240446887bf187e29e464d87331196073c37c8a450f1e1d24564847b08fa28f41f88ccd16de10e459e8a430a8238fc6f6860d1b8a38b422d8e61123607cc29684370dca3a320f9c1cf148a006448088d10f7e2b2423d847d147a0fc442280af1cc20e5419a8d610dee2ee41e1872b06a2002c00c890111a21efc61f8a7919361ccc3c78749039e2b2423d847d147a0fc46668b6f0872291459e86f908b6246c52185411c7e01e43d6899311be23646f6860d1b8a38b42a5814f02c207cc5c785c3061a0edc3f383bd0abe00e41d441cf8dee2ee41e1872b06a2002c00c890111a21efc61f8a7919361ccc19a8d611bda18346e28e2d1486073c2f18ccd080229142a08341029a05745358a5d171e14b451e8ca30f1e3a3456c8b6f123610e4730840f1c7d0d061a0873707290d061eb8019120223443df81cf0bc6291437b83351ac22ee41e1872b06a2002c61f8a7919361ccc66684010f1e2dbc21c874d1bda18346e28e2d1cc213c4296861b099e0d043aa891b146235a40fd8b1d1ba2379452f8395029e05845cd8e3e89e3240446888d900321efc5228b3d039e178c19a87ad1326243c05785db0bbe237c0f9839488b7328c51e8a7914862b641a0871713fa252c54b845b06310986446888903b507ce51e81f314861c3c49088130b8e13c45108a110a8a15fc0028517075214cc54d86390cce286413084c2921f211439b8394908b134448088d10a5a0cd46b08ccd0dee2ee41e18c3f14f21cac1a88c9b0f1e2dbc21c8ca3147a002c39984011bda) (ReplayFast.packedGroup 6 0x49c050809f08ca1b043174127819228ec51e80b90eea205c1bb89071486049c4f4826102962912093ca3b0a9e0ddc3d68a3d03e6057a064c2f104fe09d205ccaf712d1012e0208a390bc628fc05c8a37147a012c2c0856d0b06176c2ef8ac9148628ec0a981e10bf6140c2a58a4501920ddc04f8a3511b6239c26a40c981920ddc46d88e709a9032651a80c9147e110c4b48833016a0f1c1bb87ad105220d44838a3d0a2a0c5409389e90296236446f888912b6269c47d4127863a049c20d834706720bfc01c83ad04be274c0fd8a2f03b6245c4b28b61103907862f18a3f017228dc0208a39088625a441980b5078e0c1c5218835147a15cc2c18ac903c2028413f85150d3e027c18a80dd146a18bc29986c10d1a17442328a450c6a25fc4e1898c83c3012c0208a390ada160c2f18a3f03c20bc43da827483c3178c51f80b9146e010451c844312d220cc05a83c714760c1c1bb87ad106a241c2c0856d0ae6160c564869f01ba14cc50d854f03c207ca12fc35b0a7d02e605c8a6c822328d419c833f02ae0c5c22f81108257118c51a844102ae0bfc52b80390256117c2d7833f076902e605c8a35088215b40258a430b02160c2f18a3f03f614fc04f825913ba27a420d86fd067200b451d80d105fe23f43c680af1142204c52242598bc628fc3ba877315ee2f120fdc76d141500d651a844108360ce401a40b98bc628fc0208a390c3e02e43ba8a028173178c0208a390c3a012c2c0856d0ae6160c1bb87ad148602e40fd8a430172144c0608a3c83f71a0420d827701ea28f451f87bb098e0c1c1548544824f1bf413b89eb14ca2772080c2970525030652189dd13be178c51f804114721eec263837711ca027c47388db1cc218746d88c3f0ae6160c6f68a450a8238fc2798d61199a26e41a88c8d19322edc3c78b6f0872002c399840118aa28ec51f8dc501821f2412f8761179e328c5f1834d0c820f4c2188d690bea2c7c39681fb1b062e8c6dc8e2d0e9637446e684cf0eb61312060c30701820bec522882b0ba2135a060ca4514aa130c4d98412817327ac4ee8a6c806b091420f841b05fe03d418b8035024d02263d6837680d31c5418c404b8ae6160c12c804b01720304145404b84b201a402585810ada0b6c51a809f06ae110420d80f5146a117c220809f0b0215cc2c18a3d01122e840ab82ff020200d418b8891147502262b98583005a0224043828a86af0b6c51a809f00d216042b6868085b701a42c0856d05b623f41b9836f1062107c275809d067e078418b42db84b228f416d85730b0628ec4f982a885b728ec16d80af01560c5c2178a4511fa121a16dc9f30ae6160c16d854c85c710cc2d742db885e291450685ac855323f40af425980d2010451c85810ada15cc2c185e3147e28dc221890712d20ddc41987ad016a0f1c1838a3b0a9e07840f980a1013e23cc27e8a3483e71a0420d80f500fa0c5a0f0c0411472178c51f8833016a0f1c1838a3d0ae6160c0afc0030a2629145218813114224d4081c5d1131901f600d807d0a9903b64ac84fa80d303b4034403f807e1512076c5e3147e03b430c80b480d318740208a390bc60f1c51f8103146a1604034815f012a091451e415f946a012c17f80d11475040e51b87c90f960ddc44689dd1436098416d82e308d503b640688310d9e222424f40698ae6160c01688911475012e0208a390bc6012c19c8069078e005c0088001008228e42c0856d0b06178c51f85db0bbe2b243b68775016a217c51e89710bf20e0417887bb04fe1a544e68279146a0d6c22081f3076203bc01f8a1e80d3010402585810ae6160c2f18ac900d2290c51f830714720ce4000838106ee1a543d688dd11b2223c50d82610a660b6c2e583b301da0aa44ee82f905c61ecc34f885f02be1532034c88d06ed012e02083390b0215b42b985830bc6012c22087dc809728ec51c8339000228d402584fd00d2106c3d6837680d302843178259015e2882025c2a9147d0106521838500d218742b6804b0082160420d87ad06ed012e034804b0c3a2902062c517075d012e02081030a62031404b809d005a0bfc01d83ab0f5a0dda020c3db00d2012c0818531018a15cc2c185db0bbe01040f0833f06ae29020f0c3571482025c558809d005a0bfc01d83ad147a0d6c24c404183c215b42c185db0bbe2a2c020835b147901062c1856d03c22a2c034858107c6010451e854501ea187434044998516061c51e8a3b00b21f7c27c8a450bf612621abc9e911c20d5a1adc29706b50f8e03481030a62127430e8a4087b7069451d435b85322d741ed83e3062d01a651a806903c215b42c1802d013227fa034c583146a012c062858100d228d402580d1147501a617f8ba11479012e08181e10ada15cc2c185e30bb6177c51b84f70a1e0d6c025835b003600b40818041003a28dc27b850f0a22178c51f853103c203142b685730b06176c2ef83770f5a23841d6855914820f8c0ee861f120e28ec51e8b5d151628840508097015e0bfc18d85eb0eea1b9a025c377146a010400f85310f5a0eb41d5804b013e01a4520435b86ee28dc27b850f0a22040c29881e10ada160c3d686390c160eb41ad8a3709ee178c47388db09a90d6e51a804b05da02641ad83168c7328dc27b85e3008628d447388db09ab28dc48385fb147e291448e881309aa))) (q (q (ReplayFast.packedGroup 6 0x2904523847d0df2290c2fd8113055200a422a407b954a1f243e584f70986140440986b90b12281c1438073051e29542af807b0052009c2a881f90c16269c48c4961948e11f423d8a33146e22b423e847b146628dc57b896892b7290c52788ad0171253e37c84f114892466061821a89ef061c48c84f7039d1076523847d08f628cc08eca3712022342089ca43148e291451d8711030e1be42fd89610a360aa40ff8533022600a419486690cd6157c2e2834700da01cc20e841b0b8616f4085811d14a524be7168ca30e3a37141e2892e92771c1c27987189267291c01586f9148a24cc06c855f09e124ce41a8a371202232a48cc06d00de01d40ff802f00e60a442b280c3072e1a044d1841a85530aa452746fd8d621bf435c448f852e123a1eac3cf07aa287a074c0e900560bfa488c5fb0a3d243e4d5871712ed23ee099894b151e111a10ac21514a5012602483b08bd319cc2f4447588ea172a456c67911e5223e1be8a3b0a96062c5f78a38911b204c50889b50d710ab662a8a3b146a2edc4c78b0e855705340a7823395ee23f44294231846208cc3c4411f823e0ab408f82ab0fe10ab63f882ad062d222e2c1893309c122260dc881b147d156e2ad862503260c62440c7170d8121865858b66856f0adc57546ed96ce1bb46c542b7856e218243dc83512d1077651c8531040a0772372ce490ef61b9243bc33f076121d6571866490d72f340688bb68583214c160885a8d0f1eb41bb4551947200ec2a885590d0d21962f183c6807f20c401f45179ac2103a062c51717ae03120d7c1af070625421e6c14b079921863078a3d00062b6c18b4847949216242ca823f14792116523838709c106ce06b80390365204651d81ff14e6080229fc22d0a7d20364a58b21088d1fee18a880d15951586310800307b5076629985fb0a3d029e6ba8d810e962cbc0ec40918122029c2b047f18a7a152452947dd90c211e23d9ce610a711eae41a88290f1b14c4021860a8ecb17044ce475f9c5a374c3ad81e1170d07ee6dc8dd30eb628c43bc81fb0ebd1d0e14f85ba8e7b0c0c51e4715829e053450146fd8bf6073a1efc3df1485172e50685cb15ce1962376cb67152a21a46c446e7899a2ecc6f146d59476061c59b836687e3247452141b7947e0fc454f81b68d9f0b0c15d82788d8328e442f86608d2b291c1c48994825f0ab4097468d948e01c400c8a38801326d448880088ce7011c232404f809e0bfa2c4ca131489154651c803b13a10d260b9816d00b60b9451b432d89e628f2158c6f90b1215bc5218a4513d21fec158847d0b1211ec016834914860cb45224349869228fa158ca39056226ac2a886d502d609d416f832d147d18e61be8af0809702bc02545ed82ae28cc2228a348767057c1d9439b8736319c1a889b9188230fc5508c68834f28ec51c81a70e790e3e51a8045071d11b600a846c81fb03f451c431390e60c4a2f5cbc914850e8e20183a28bd32c5c51a440388061bb20d9c0110365031e20180c68ad315a451f407d804601f22bfc2390afd0cce1998a3a8223247c08843418682291a17ec2fd147904860908a3a888b2f9c51f407180e2291a0c5c37d03150bde22282f68b1b08a4591440b82e6102a265ca4909961632122c3ef04890236067808c86bb0d74523422b84562e8201bc389006d0f6e1ed8dd88b97299c524401f803e006c22345c1804a008422345b7860e0a1a2d7c6730b6d160e52384e1153214822c0c22f0b8a271c2c742f585ea37846f1860d1b621cb22b9ca4915f629121abc357148115b648e8a6685c710ac1714511946a1eec3524249849228fa281c3250c4113de014855e89d72bec52444d5941a22aa263c8350255131641a8b02894328fc42f8248817b28e42988043088202f41be89d1077e0ce443d449f9482027c20d841f139a03d403f4499812e08ac13a446b82e60ed2212c7650b810f8e1a3841a833b0a5c102819c87b7376c4bd891887a7061c3d443b5946e16ec18c86910c510ece16e8b01143d0ebe0d28a3886c3290419f89cb01fe13aa1abc33908350cf61a380828653081c10b836084370c5c3ef821b06c10c7e298849c860310d448c4057947606e42a5830300ad04be180812f063d0bee51e822d16e1015e27c81ff00ae21aa017c1ff005e0d9a16dc90711950aa60c383668537278451e42938b860ca213fca47036a11f425f4245812a091213bc8fd141a204c49a426f84de0a7c42a426188a60c3412fc09d151509666e9875b14621de43cc832b0e4e17a40fdce591c921fcc52f81e19722379a0afc22705ba16920a5c9ad148504ae52385330a31049e2e289eb0b2d04463f8881081df17b43d2833d019318346d840c78dda246a016c5e3147e00b452080c7148624ec52240c78eea1dcc50140c1815e1174510402d805a290c48e8a44809723f425840418142027c249403f91fa128201acde3099900b612c8127146e178c51f85830ada010451c804b02d6290c38b80c90b0215cc2ed85df1592030413b80c7147a0a6414b835b005a00d430e84c706ee0c1c3d681f3055100d614b8299053628d401a8111048a1104212846302561a545b180ef007e0ea2060ca3d008228e40258a430e2e027c51a85130181049e2f18a3f0b0615b40208a39009605ac521871701921c3c2c0857301721dd41e3869f0e86) (ReplayFast.packedGroup 6 0xb2416180270996162447e82c7064229144098a4301c629144098987148e2bdc25f8065016102ce51b86171aea02cc45080af032e06641488ca30f1e117414c8c8d15b206a41e283f3147230fc2028d611296181c3c9843909ea1d3c6c087051b2e1c643a98d691afa2d9c5d18643016e1d7a059ca43148a291c4c3881302d602cc47e854314760c8457b8837023a17ec25f411d951a214c108817b02ee16344d040e99496290205bc60d127102ce33481d90d7102c62fd8bc2814f16cc29b407b82fe067a039c33706a5019625f854b1475018e38d8bc0805f2b0c4564027948e21dc51b893308f611f42b38a3501620b24523802f0b1224cc5228a0d00f626fc013802b1b8a0afc1638a430df228ec43b847b08fa159c51a8a3d096a16a40318c8d0e622f34197872b06a232643998bb7146e263c179878f19462b641e284051d1a0b0c2a784f31bda150471f8e611c5a0aec1f98d61087201942a5868d07aa146c55d8db10a6628e461f827d12ea0d1c38283a90e320fec5c0406580f6323443b8bcd065e1cac1a88c99148e24cc23d847d0ace2edc51b8a35131e0bcc3c782bf058e290c37c8a3b147a29140178ca315b20f141648589141a12d41f98d61087226fc014802b1b8a16a40398063130e1cc439984051d1a2bbc2798ded0a8238fc71682c3057602cc2fd89731132120c55d8c550a6602fc51c8c3f00ca31a4389834d0c8236c434480a7053a37641ff86ce816729144c38a37120212145cf8b9915ee1bc4314879d11e61aa446840b18dee2902039ca47126629145218063130e01ec646873110ee2f34197872b06a23264399847b08fa159c51b8a3505e61e3c15f82c70df228ec51e802f19462b641e28405141a3a3416185890a9e13cc6f685411c7e398471682c900c201cc0308a47126629145218063130e01ec43b847b08fa159c51b8a35057e0b1c51d8a3d005e283416185890a9e0b2415d85fb0cbe25cc24080b70b5212d4074851b01621c4c55f8a38816302fc344829d04f61b3c14681c7013a02c4059816e816f2904424892680e717cc156818704221b54382828700e60a3c1ac82010a02142c29e87190abe0a643e380270dee29046d880b71b8a0fcc1048d6107b610da05bc69707e602dc24e822500d6088a059c171016502fe106875d147101962048b8c80c700bc1618a3b057e16242a7856100f632343988877179a0cbc395835119321ccc523893308f611f42b38a37146a0bcc3c78a43147a29140178ca315b20f142028a0d1d1a13cc4808ded0a8238fc7308e2d0592154c47588cf0e0a36c46b08719175900be03d82bf058e290c37c88771266291c23d847d0ace28d451e84f3179a0cbc51b82f31202291416482c305760a0c36f8ca315b2047413a85170bf626d437e84e7030e0aec15f82c3058e0b2403d8a4710ee24cc23d847d0ace290c37c8a3b146a28f42798283179a0cbc1798ca315b2047413a86fd039e23ac0ff802f0052018c520855f00ca16a424c84f700de01cc0b880bf02de10fc21d83bd05fa170c19d44e78f2e293427385bb076a225c46686a3106a18d445f4517948a204c51b8901146a1b7c42a88090d72156c1da87970f96145a45fcabb1471145e44b88be84eb29144098c8d0e622f34197872b06a232643998bb7146e28d44c7878f078a10146518ded1486150471f847d0df238b4192898709ce1ae40c3871b0422315415685fb06ce07fc0178c690e0a00a403183db0e32157c03287c7063a01b4039817115ee15dc2b28dc5124e3a3413a8db1014e05bc32081c91881047603d8c8d0e6221dc5e6832f0e560d4464c8733148e24cc23d847d0ace28dc51a82f30f1e0afc1638a430df228ec51e890119462b641e2840509e637b452285411c7e3984716854b10260474192898709ce1ae40c386d5055a212c01780290e0a249c1ed855f0e3236c403987c70aee371474688cf0a2d047651d8a470a9621dc51b893308f611f44808567146a0a0c36f82bf058e290c37c8a3d148a0b2416186fd0f9623ac1be851b023a29040c381cf09ee00a421d855f00de01cc17e8292823b139c44b811c8dfb1bc44aa80af000a29340c3802f0535143618a850d02211b0e6ec842b1bb50a0e1638a430df221dc4998a4708f611f42b38a3705061e5c3e587c90d8e1b0c0308a451026191c37e8813146a225c40e847103a22292141c877146e291c499847b08fa24042b38a35148a1be452182c7057e23e44098647103a1ac435c81870cbd03a601580e9137e01b41418278926729244998a0d148924ce5248877146e1be432c87730eea02e243bca470df2036c06c855f1492291448c84f10eea280a2a9cbcd055a28da1dbc553076d0f3e1e7887686af290404f85a906ad202e6ec897b0c420ff4192880a923329243b984f080f701ec523465f80c217ec1b345518bf60d9a20ec65f15c219aa03dc07b0eda29243b5876908fa11ec5198a3712022bdc46542a98a96270203dc07b146a035c06a8a470227157c4a7407b8df224cc523894f08fa11ec519807b0f3e28dc4568a451486044c0f8883f14722afc2fd8b9f0be626144aa4113817228da03dca47129e11f423d8a33146e1be44ad8187148e24cc37c8a4305920b1c16182bf057611f423d8a45146628dc20e87ad11ca238446d88e712c228f43888a3b00f6)) (q (ReplayFast.packedGroup 6 0x394472987948b4f251c51d45a193aa2d9a0feca3b041606940fe458d96ce2c7c585871e820b0414520457d948e13a4462457b90ea199a2a9c05f0965150e17685a28a7f255c2d3453b848a157a29bc0d90af514662c48a0d099504b65f18be1026604b43c9429d853a28f228bca3b00be1ea211dc23b16f1140e7308e8d0a710a364da87cb1211021e3f986e48103020c0408563051902060438081084113de0b1853e820b11041ab403d807a041227ac78f16dd139e45a860089b7284444b44958b262b2424a44c1948e03ac564835c897b02bc25544998036008c50f4485959a291a240c50307b5112e51c8631134105564098154886f29041f787e488531d2c3a68b0b1b011076483880f15ee214a207ca470a962112204c3c30c0d0d162c4834487ff23f446743fb88721d3c6c084cf16890fc652187f7130a0e8a1eacc5d16d90e8e20e8a4286eb1e043c3862e86b317ec4454279813e09e45d8864a869b2474278433b8b1215e45864337965228d2193ca350b761ada179ca8114850ab62fa82ac859310ec225813108520c9a163c8050fde2b2a161c8e1150d0afe6578cc48577266c4cf8a54819b10a406642ad90c22a52141c9fd06e909d654b880c844b03542b3846304470ce4449420d8f5a23420c4c189148d03ae0758a46838f130452a89df13b906261be8abe81d7152c1be8070816f1be42fd86b881631be40c386b08057189431480af0b6d009e13a88fd058e0b2401384bf05860b240138a3b038e0b1c52180d3146a02c41068223148e00ac0758831038e034c51a82c3058e0b240138a3d147602c40b78d61148e02dc29e85490bf6290c106822314923a340158b2b1aea2edc1e1872b06a2002c6f68e611196294441a84c7106613145208db10a3230fc265852f14f216242de8c9b0f1e2a3445081370e661d243a784cf044a188418c892f101225d40748bce81d717ec3fa885d031203ac0d1427590262912112ca39146a18d40f68315032e2c9c23242238c32234446580b711ce236c25f84c7106213142fd80b5147229144f38a0d13be02cc4a0811d103a286431a879f0cca196c294420d85860b2401381c701a600ac5218a4504ee28d40b280eb1269080e41880b481d7162442384cb0b8a03ac52041d98c8e1f720e3ca43005628dc48082c70592009c25f85fb148e28ec2a58a4510260764262820d038e0fc450682a30825071e521802b146e240416382c9004e12fc2fd8a471476152c15f82c3147a291440981d9098a08344188833098e071c51c8a45102628dc48084cb0b12019407186b9062a217c3878223031a1e5c10142238996162451b89010545071e5208467038d083651b8647040621543cf8797031e06544d04203946e05a4323855b10a9076653a8a36838f29144808b3d14ba134440e8b56835328dc348863d03ae228a0cfc293099505c62d285310afa2dac18b416f91ca136a0b5c18910b90476522891d101102c629d8a47156e231a015ca3d004e290c16482c7005612fc2fd8a450162261c059402b805628d40698a37120237b45dc83c3148625240138e2d05920b1c161816b02e217ec0b78a411b5e2eac6b08a3b148a2e7c4c388131042315417984bd0d72047410188470c92173c2e28315098e1af452e8873150d05c601382c9058e12fa0b7c4cb148a16244c38aa882d705ac4098a4482d70b0c1648a43004e00ac51a8e61148e3a345248bb907861cac1a8800b01a628dc5e68ded09e6252471682c702d616242658595148236bc3068bab1ac212fc51d853d0a92291471f8921123e328c39a8c5505e6326c3c78749023a19245a18c8d15b22d042d083c5028e371421c8b0f16a905ae0158a3501a628dc0138a4305920b1c52384bf01d228ea08ec3c30e560d4400584f319461cd464d878f0e9212fc5238e3f0a9214f42a585fb0c1a39847468a3712022f343fa82ab106a13145a18519147230fc6468ad90a5e252c5a083c5028e371421c83a3081d03a62fd854b148a019649080e8805713cc5218949004e38b416482c705860afc01585c5148a38fc4c38813147631541cd8e6100160fcc5238d61097e01942fd853d0a9202cc5248e8d0b2a211c2c78dc50b7a2a8c35c81870e36084449b8c6919461cd46f689bd11fa0bcc45080b719361e3c0578749052203a451b8bcf01a62edc08e8835098a146461f84af0a5e181c023813706b613d4525837307621c1c38e8a411b620ff438c83c51bb22dd208ec8fd119503a647e881301c620dc57b8b1a81672be4209402b804e0b24163802b0163290c522898702da059c506891d131a104c1018a4703b225fa015c0b1016629145218987004e0b2416382c301d22924409898704061c2c57b8bd91482132c47a8aa300562692074c0e9023a1c6c57b8bd911ea290208eca49148a204c08e883517b229042658aa30bf612fa08eca491026290c09589a50cd22a8c49084cb15ee2f6452040e994860c6c0158837025619a2059ca45148605745e380b2816f1eec51c84c5119502ce05888fd016623f45228813016e23f401382c90586038c51b80db11e902de5258a408167009c16482c30b12132c5258a40816323f40748c550736002c4de82f319361ccc47e8ded004e28ec16182c70fc2150c0b5817f1d1a29144098e61148e13cc0b682c9057e132c2c48dc50166) (ReplayFast.packedGroup 6 0x2ef4072861d0e3e39846e2800b0d9e31743fd870b0e660c1c031831d0cf222b42d78113146e28f406882a3103a209425a424d909220d451c8a4500c2073c24284d30be624ec1268af6868b281c29342a3830623da031c84d1aea20f46c58831109220d4522881314721c5c71680e51d1a36c46f68d610f6e217c27e85d715ee009c269806309161adc0c3862105ae1d243a784cf0eaa28c429c8a5f1bca37445da8ac50ea62d441b08b9704ea2b94412424d8b5e2072093ca45148e12fc2a5881311fa35d42fd8a4301ca3a3430e871f1bda39846b08c550d9a1b3c62e87fb060e1edc03088d11196236c0be883d1062131c2628d8b1c5a28e461f8717177a24ec0938921106e22b42d785a9072628f432786530ca2165c22884df0aaa1f541a289f70546291417c837f199a0932151ca8d0b5a061c34c820102ea0c9425788c1008e0ff421a8a010e89049e38b8a451026049c55e87ff130e207415185af06fe13f23ffc6b9147a08b428c434585e61ffc116851912b9049e5228345024e28f21a2c669130e0d14151493b830a0604332468d8a961a3238fc61d14811b365e786cd17991bb66d88d691afa1b5c0fd85a10cce252c2f746d78e3a2112141cccd1189093652285411c7e3154005870b0e6610043a78ca30d6e1b5c5b7824d0ec22b1465c8b5117ba32ac5558d691afa2d9c38f828303f736c40fd45d7830a28e442f85d687bb35845e78a37187e28e45b386ed1b12362c096870707ba21a413a48479ad2297c38e88469273213449bcd8b1aea2eea499c6f916050f661ec89ca91ef060423245ab969a39842d5473f91322b2428e41a7834e0e4c328873e8d07248452744d3924220fa142c8f70f65049651b80ab024a134a0e2ca41038a1a0a140ca3d00362da208dc2850502046a3b2c6fd15d6358459f8765086124be51a80430a621e345af83ac92372d1c521490d9b8a18346e68de51bc22eba1afca411b5e18346dc835e921328f465184f316f523de6f68a5e91db0f5c5da48eb89e607aa469ccab118b13cc55540879ba21d5c6f28a3114be021a45fcc8d101d22c604f89ba915304cc22346e3906a243446541458dc6051451a4583948e152c2c147199ad21c62451c24505fd2236057857e801f003c3f18152882f239420b45f59ad617d2445c15d02c2280a11dc0a1047522063d688d28b6f291c06e8ac90b6d21de48e8a4490eb28f459d829a837f06fc51d48019472069429888008c7b2f7431e872a90e72ef45a7425f8532097a430c275169d211e6f28dd1108b2ed43a6863d961635f20d9c1b305fd070e37087c90c7901460e180508ea323943a8482d94861c5c4fd89a905e5209e38b8a428ad31dd42b443c3878623b462a84088b2717144f58592834723f40d148258b121ae22abc5bd0b86155a407cb8515561c3c406c4f30f2907866e8875b146207846e6825914be394472987f7132e13342b08de0901328ec02f83090175201651b8bcd131e1bfa3fdcb6d12d60cba3fbc41112c51f965a7896b0df91f7634888a88f8f1e4c2f78b3e8a2f28ec18485168f83053457b8b188c6728e44d5863283ef1eec0fb479d804e0b5a35bc7050f1d18ce31986b68f2f23f4465479599422d3a3afc83506fa23f40b5475d904e20923a9ca3d194613cc6558be483d335845da874d133a35f42e08adb1ad22d440f4432f865e23b462a8bbc8b4f1bbc5a885a7187d13d639884f486d31c0c38287330f1e0da20e3c91d038d06c636781b08e9b366458e474b9b322e8a395cd990ea51c7e6cb8ba288531f1c214471d8f8e360a21cc43908511c6621c8d82878b330c1e2470f9986246a1cdc39b19311c2e1cd8c9a80170e6c005435186a23262382c35119351c0e1a8800a8e0325d438146fd92ea1c12377c975192d0f0e1e187008dcb0f0c395432f865e1c02163c2c70629100e201893a879b0f34521423b801a08ea23ac475149110760b0841c8dab2bdc3fd446d803611b22b6c40317a903f607e8a348aa7154c51d44998ada2922010c02109310d361a68a48891f123c51e437f941a211a0d9c37f0365172e2e58a48809b036c1c181c3009914fe29f8a34892b125452440639242018a114c88d148901ee114807a81c7240407143a18742106a369c0af02a904464168110882f20a420b46b794721ed444046a38d3a3584414836e89eb1ccc27a436996de0da227ac4f506d11a7634e8c5507351a7600586d5191a1a7451e86a30802333c36986b7148d1b4e52486d3148d1b5664c87330f1e1d22369c6a914751b3e197872a8d6f1db451d8a3d0d52290c4f58a6d0c891aa60dc82df0bc6009c431469d999a1a8c20042bf947a328c27982be84db290413688b10d391a8e6518a3d001613cc39a469b946e2f3c02d81b08d2f0e6c646800b19321cca2bdc57b1471135640984d4875f00641d7411f9b12362c50783dd023d199e5b3858d133a17042f7464b97c61bbc5f0457f802615fa0f6ca4703da192c51d41a382d6068a226c9a5056a28ea1dbc35705fd08de04f85a9046d0c46188844d076d08de11b89fe807b1a6c1768163062e117c01e4609826604d430485e48cb701641b3464b8a661fb2321c30706060f1a31ec7c10da518be524845511ed189641a88d28c33240446a4045808a010c330416b82d6214a303c6f9097d16de0dd851a8b67))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10e426781231026026c1c740c7946e2f3c34d805b02720c2c12280d116da33342af84bf1606244429e854908c637b40a98e2d128e039440985191d1a132c54685bd03f2081c0f081c9145a3104063438b871636221c7c0e50b52165a0d4c683148228d42208a3d148e291407286ed199a069429880430d4635843f683bf0f1a0c7c44c8ded148e11f47168e8d01d6204c4a38bb90dca315462e8b6d1c7e35d473085411b62290451a8dc50d6e2dbc21c84cf013611541fe80d11bb22f341a287551b1628c443487b30c22297c37f8de5035e08046e8409b95ae290451a81a901a2026c25a41a995ae290451a855f048a026c4df406b80d61fb20bbc17708920e3a04dc6f9148a16242ba8565104a2a3440e86910352229418388bb013607e2376c0270fb51b5e0e781a88d9b16f42cc40e98bf603a4031468d8606195a341c82906dd19ae51c8c3f129621ca156caeb055917de2c68db8848331743fd40c79c7e29142a08dc50d9e1c0c382873308021d3c267875514621de43778b0716de2b145da8dd11bca297c3f98e491cb225b42fb8e551c8a38cc2668de11b9a36e45b38d7d1ad2315406341f980c2061c0fc4211842209021b1c24506c5195611f8148835f328c0d78a3c8ca7121c2e385d08a771bbc4b58b508907056c0a943fb979a0cbc51b898f158e0da636786b70bda251c61f86ef0ea50d1635b836916de0fea035c0b70a3501260358048850b1a345234209865e0f0c5e68245176d032e52280cb14921db41a68a428197032c47e8a4a8197032c51e4205865e21ac1e141098ed204220cfc0d10a750526181802705ad032e01d87b711fa032c35087690211048e71681a51ac201842418345040a08246e883db0eb63794518828482131dac57b88ca81cb1db407240f18b8a19a2065c027148e178c520865301961cdc4918a3881971e8418185e3047e06e401382d7148a204c47e87b700c2232c41a884915ee19e447f85af115a290c05780e5024624c406580f102120a8c40e8b990df2067c0a4465391fa194c3b4876b15ee232a329c7b700761eba328ca430b12259c2c986688c9f207444d45ed96a21d4a2ebc5590dd900ee01d876b0ed22bdc47e88ca85f30be45984559995623122aacdb11769137e5b3874a89171a642aa8652807705bc01d4451874617141f1437f907a24e21a2c84110a224da166c42f062d093627f88ec847737642198dda842b252c2f241cd947a328c2798daf1ac237140e68aab1ba235a41af8d7d07b908066b486d6839b28f46b08ac5108a23146b441cb8c922d0a01dca43040200ec62a86cd039a291c01d88fd149636c42f184451ac2315400586cd0d9e31743fd870b0e6633342008889005a3a346f68a431cc2371418380610e6e232c424883d1086213457b8d8b1aea23fc3a78a3d19461adc2678b6f148a38fc5628541176a37443ad8215148a150471f8a411c5a28c43bc86551cb239243f98a5f1bca37646ed897b113e10bc3ef81ca842b36c46ba8d6100161b3c62e87fb0e161ccc2008d8b0e9e133c3ad8a41187e2ef47168a3104b21de46dc865516ce39646be8e491ad21fcc52f8de51bb2376c4bd842f088e06ba0e6ca3918822ef452388fd149636c46b08c5500161b343678c5d0ff61c2c39985e3199a10044a38b51160e2dbc21c84cf098235d456288891cc238b40e64201949227ac289864483c337646ed8481086610ac10a41cd9c7e291447e802d1d1a178c6668ded1b8a0c1c03088cb107a28f46518d8b0c2632ac5da81e1118a29f20e5cb53151906be5a888d28077291c444803a834f2d445c2417d89e636c47468e6119461adc5b78439099e2b145da8dd103f61d6c5b38a311afa140c6b48a5f155637946558ddb12f62d44093c42f088d00ee521803b149227ac43b851313b9044e52288131c5a35d47468db11bda35846e28a3d19461adc5b78439158a133c25a8825130e18840f48b8880c7291449a8b8a8077291c0938e2d08fa11ec521861d1b621c7c7308d6118aa002c36686cf18ba1fec385873300c2018c4a380eb1aea23f41b988cb106a05f441e8d8b007631045de8b51160e1d243a784cf022607340d380271449069e521861d1b62018c0758d7511fa232c41e8d8b18aa002c36686cf18ba1fec38587331ac2251c0938373007631045de8b51160e1d243a784cf109220d45228813148e14c4716847b0df2398418387b700c22bdc0e6879f004e122c3418951059a28f40c3855f0c26080411d81cb0ab20c8c1a28b048227291c3db806102b20c7433c88ad022628dc0d7824d034e17b21a2c81d104908ee3238a37027208ec15141cd948a03947468db10a8238fc6f68ccd16de2b145da8a3d194607ec6558b670506253201dc17d106a291c29886f9148a290c18387b700c21c5c0e6831d0cf2044c0d7824d0b5e00ec013881d075611141a387470cd509363238a3701a20a8a0e6c83115ee1284269848b004e0b5c0c381cd0401018e51c8a47024e11f437c8a430e3e291418387b700c223f440983771196239c46d884900c616142ba8455049a19e445688ff0b5e28dc51e8b9901a20a8c40e424d906220d418387b710be13f457b802709a600cc51e818715661744100815505f20d12031ca47024e1edc52186f914721c5c47e88cb049a14044248373148a204c62a86cd187e) (ReplayFast.packedGroup 6 0x1bcc5f04087885205dc2678086824b2ee451a813f16ce04942f741779aea13fc08b413f9ad635f42d0413997b61c82092c01d004a1842091ccb9053a32da012c0250046173208cc16502ce2caa00ec17302ea2caa00dc01b003a173208bcbb517b60802018c031149227ac3b6857281bf037c1e1411389c2121437c83f081e3162c2234031806208b451e40e9867e111a063c68f0cea18fa061c4cf04021d5c5188818812b05b40b286208063030c32380c3030a06040188a35146e29140638a4517721b9451a869b179e1fec3828a3701860614634816502ce2cac01886830d46358409c8ccd148e398404a80d11aea1d3c62a85ff16a22c1c5b78ac517ba28f40d78d691afa2d9c3a580e9048a36bc6dc8dd31bda1d6c6e2890d01ca3a341af40e9948e0694298855f1606244403340c794721ed438b893b1342291c299817b03761cdc0688821062a0c742af87ed1222019a061c031148e291441080c3018e1be40e58b3d0e22118418c8b9f10920dba063c031148a2084061864915862b5c51e80c714721ed453581cb106e217c386870908ce134432986c70d19031e43d8b02818728f40188a450d06026c4108d751cc2291c51a86a31ac22ee43728061146e2f3c34d805b01a20c2c3fd8dc50c1a039474680c3147230fc3da8717159e0da421c8ac5018e11ec23e819f0abe38b40ab8daf063a0494267885f0eaa05dc36881210b9a2ed46e88de507f214e46f68a5e818f1a0c6b08031013635d45e78a35146e016c5dc86e50d361fec0618c3f159e0da456286a30872328c3778cab14721c5c3da8a4501ca3a343068dc5147a398452380c7036a06fc54e81b9199a23146b4863d1afa1d5462a817707ba19843a58bf31ba2118c6f28ded048a297c22781cc818f28d434186a31ac22f3c51b805b17721b9434d87fb018630fc56783690872328c3778cab148a039474680310136183451e830b1aea398462a8ded018e333401388d6818f35845628dc5194628f44628d690c7a35f43aa83dd0e9637446f28a5f089e14e2061ca4501ca3a343418031013618346e28bb9146a1b9434d8bcf0ff628f451b830b148e35d42a08e611ac201840d286ed199a38fc061847b08fa067c71681571b5e049430985cd1bda0d12061c8fd147a291c58184c511aa1eb42418381146a010c51b846302ae03ea04dca4706fa0a12018c031030a06045228a41146a28f45238647146e067c04d8a47033e06942988b031222019a04dca390f6a1c5c49d89a10a6606fc43e891100cd02565238181030a03ac2a5837d14721ed438b893b134206fc242406790261d7a018c683148a026c5238a41146a01844098a3d023228d43418a41148a026c5238a3d0d462ee461f83c30dca315420480c7033e2f34716847d01ca38fc7468e610a8236c46b080611b8a328c35b803107de11546f6846300721cec6668b6f0872133c0338bb90dca1adc5b78ca31c5a28d452084411b6235841e7880b0eaa28c429c8a5f1bca374410088c5035e32ac2e0813f0a75019e6ba82ad17c62f8409983490f260d140a2848080631a0c5208a450136291c0728a3d1b8a28d43518bb9187e0f0c3728c550812031c0cf8e2d1c7e15046b081a901d206a43418a41148a026c51c8717148e039451e8a350d462ee461f83c30dca315420480c708fa11ec37c8813088201842fd850b0a02048c0c381c9199a009c181873b03f20bfc04a808b124a019c057817d0b12259c2c9828f0d7a030c1a3831700621082074cd7501d206e466680f11082362c6f6811681e328d43518bb90dca1be407281c881d306a46ba86831482291404d8a4701ca28f46e28a350d462ee461f83c30dca315420480c71c5a11f471f881311fa39842a084411ac2018427c80e9090a118c6f6809501e221046c58117199a009c181808b124a019c05d80af062e0cfc482842081e31be40728a411026048c0898187199a0c0c1b340e9835235d43418a41148a026c51c8717148e039451e8dc5146a1a8c5dc8c3f07861b9462a8409018e38b423e847b0df2192471f881311fa15042208d6100c203a44208d8b1bda045c66683030e760d9c17f8187063a0254045870d015e03c2074c6f90e2e03a40914119946e0c2c0cf851902aa02bc08c86e3148e28e438b87b50fda14cc0bb89c50af605ec1ac873704220e4c2458a8c855b30fc1e18a391ac21bbc2eb41c99cc2044c520417d94821ae4452898709f616a420f41179b623a347308a41068a05f46ec40f1862a1b540aa811712be03c20d4cbb90dca026c61f83c30d0629045228a39148e039451e86b7194628d43518c550812031c716847b0df2192471f8e8d102623f47308541088236c46b08061109a21441be8123039206e428382b5199a2dac18e824516de2f3421c84cf1bda13a43b482c70c1e184413a81af0e0e35a410081a88393061c2a58717138227c407441a9855a07ea091c0e5151a162425a40e98ca22e2c32886d6818f291c520881311fa146406383ef07da0ad407484be818f290407285a90b2d026e5208a350d06291c29882f7034a03ac6ba8947148a36c46b08bb90dca28f40638a4703520e0c522881315ae290404d83ef08aa157c13f851901d1026e5228683148e36c45208a35147a03943768ccd17721b944a38c5518ba2db435b8b6f1b8a37b474686a31ac2)) (q (ReplayFast.packedGroup 6 0x18a207bc3ed147a08b422a881f02fe097414740c5868e0bca061c243090503060728a49000220c451e89fd0e2e1ed447e80c310be0ddc33e836b10f208b42e380c08187039452485e30d3d00c61bc8a6f094100ae4a58764800300043b4876b0695000651e80010062204c47e80e5149200ac0008043034a00c43da881311fa03945248821018614c40d280310e2e204c47e80e5149220d441984c5113224cc2308855018a03441858286818b20844fe85310e2e1ed447e8a37051a2d0c5cf855b03fe1f2407b8347077e03143df8871038a18ea061c7f510b6214c1608bd911aa09fc03884bf136a1eb415c88df07020e0c23187e3063a1bb442f86570186055c07d40c3860e1be447e80e5149228dc3e482850936194a015ca4100561fd413f807107020e0c23187e308aa0c7437680c3029e058439b824881870de40728a4906be0c52015c53100860694018881311fa03945248835098a2264499849d077e067c42a886d166a21bc1a38a37105a0514378855b0d262e7c57b400180021da43b5834a800300ac0618bcf00022ee40188e3f102623f414f8a3d01ca29247168c3f137200ac5dc83c30e0a000402d80c3179e1bbc5838e3f1cc23a342a08d610d3a37b415e80e5149200ac5dc800100b6030c5e780d11ac21a740cf8beb01ca20d43f681291b6230fc4dc83c30e0a1bbc5838e3f1ac233345b78439099e30fc4dc83c30e0a1bbc5838ccd16de03947168e611aea3a342a08ded18aa328c15642bd948236bc3068ca319560af45f58ccc853f1fd451e8c3f01ca0a7c5208daf0c1a03945248e8d0a8237b471683c300b61bbc6518cab13721c145838e611ac21a7415e8beb19990af65b788c51b8a021a143c8310df2157c18e8af710be19b40c3828682531c5c47e8a4913fa0f3443f85c7137d030e061814f029a0d2a061c28d000203440188717102623f40728a490186000409480e517d62922094c2bd147a039452487b50002067c094869e818729044108a6f168620dc42f866d147a061c185828701861fd442982c10c3212fc4b988df10461f2436586ba86231be435e40c394de20dc410883501861fb2143c47b0abe1f8c0568093050e15d437442bd91fa232a14fc0d1149209fc22a819f0b52165a094c0e51062204c42f8a49045a146407140c382961c5c3da881313fa29bc5a18a9b0252217c336896709ce2862000ca3700021dac3b48af705b5000651b8bcd00562ee461f8e3f1cc203947468a491bda030c0728a49147a00043548378800328f40728a490d520002061ca411b5e208453780c3029e0d2a061c85f0c1a27f47168ca3147a0f0c38b85411ac21a745a188370cda1c6c0948c5505ca2ef41b4843901861aa466640c387861bbc6558d751ac223146b480c31afa199a142c2f9105507fe51b82bd0baa1a443144145946e1f243bb82f90d71022e6e28086800303947168c3f00562ee41e189b90e0a00c451b878f194628f45e68e3f1cc223f46ba8e8d0a82358434e8ded199a2dbc62a8439000228bc53786931b6218a426782ad17c204cc0a286eb0f2637142408344800330fc5e68a3718aa358434e802b17720f0c4dc870500621e3c6668b6f087211040728a491c5a328c51e8e3f1cc2204c47e8d751d1a15046f6808b0002208420e88310cee0d7c6d885fb10b60fbc267827f05fe0ab401c813306920a12045c85f049100ae01887170f6a0c4451b83dd053e22b441b839300620c4451b83dd053e28f440988fd01ca2924015883507061fd413f845508c607fc04580af0c521abc25341ff81ca292422a8a3707ba0a7c456835f09f900ae51e80e514921aa40728a490f6a1c5c0188a3d062228dc456802b09d200c40728a4903fe1da43b58af7053a0d7c56141ff80620c440728a49146e1c5c47e88ad06be217c1c784bf090a1be44bc8a370f6a22b4220831510be19b438d86570cc606340c38307076a16a40ff800508c22bcc109821b067a0e8a1c9ca4113fa1a1447088211686115c3c4885f0cda1c6c35f863516110a7e51b8443158500ae1ee883711fa0fbc1f682b507260c0c11f83f1146e0f7441b881311fa17ec3fa8855083a2bdc42f866d0e36194c015829f025606341da43f1897e12142ba83f11062232a1c9ca3711fa20dc1c98a370bf6107427e4393897e12142c285750886217c18a86c10cae19b4356830707250fc642f83150d8219b4356839287bb1ce441985d287271744314402b830e28dc2c285750ca61d0c015438f946e22b401885fb083a13f21afc441104219dc4584311947a30fc4dc8e3f1cc235d40728e8d149215046b08ded062229046d789fd0d0a2384306840b0d1622dc30d8e2d09de2fac3c98ccd1b8a0d145b68c5518b90c4651e830b01a20394524819f048a0c4415a83ed0b52165a188ca3d102623f40728a4906220fb422a87e302fe116428c88a1015e09741484359832a1992188ca490b52165a17bc5c306210b1e42a8af510b10a9e40e83a2853b1ce41984031819600c2007c47d001d0a1648b83a8844728dc02d8bcf0bfe1f92108c86115d507e650783e5054d0736065803083970914220846304460bfa0e4c55f097d06a65e78a37027e06045b340df8dca317406f86ff0a7615620c2ca4313fa2b7440e8838830304b42f7417d862a217c19840f192962a5c078417b97c6) (ReplayFast.packedGroup 6 0xcaa0f0c1e1000607da109c14507d101f6197896b00f9083e485894309ad07fe3358aea839738cc0e541fb9aea1d3c5ed843883ef37646ed83db086610ac10741dd8f4e395a0e7c4110ef507363f9877a83971fcc72541c59ba6379a0ddcdd10eb106ce398873483631c0c399400b80161cca0d4c7310e65067e745879882bb3a2c39441579d161c9a0a9ce8d0f3105367468728828b3a3439340818b9e02020a0c6f9123504a62fd873e824b05743ae411f8036047a090c8b1148104360a686328213053c3e040f78ad228fa006c00d08d903ce04385d8818b07dc51a405187120142061c0870e0103060df8606811709340bb408787861bba03ec1b116d901a626787568003000447e86148003291c0008a44808b052c28e40018002039452484c1000201a4022807c81031144334407d81ca292451c8019148228f4122830b033e017c068844106fa152c27086170176115417f833906a6264c18b80ab010615ac040404580d203440008a39003229040728a49036a11540dd84410e2e1ed41be8a3d033e091415a83390fd2011451c8019148211041be80e5149228f412282b50672264c06881b508aa067c1a9830b0376017c3da85090c7226840908a3d1482110418b822d01560202022c37d1472152c5f9804507760ea2034ca39102628f40348a371202000400c8a4108821c5c1be854b01ca292403e8ac90bc614740a580870e6e02e408488f30d26190c0508375045a16a417980e309da0d1c2c489930832153c21a82cc810f28dc48087b50d3e1da43b58af7119501f651c8a37051a28f4034890100020df42a580e51492073428d827f097e121437c847b010e25a405c884b063a28bc349855f02521bc4314805d13f601f2043ca390032290422087170f6a0df40728a490e6e1da427180450cc606341e780870de2189c0578027036608fc1b24087830e0df42a58307039e20441e583c90782084c1d4836d068e0c8c153407d81e6073c2f9406980d225a451b4069947206e40dd883310620922000c0871482000451c8531008606940728a49147a01a406887d9039501a603e8e3f010e36c40008a39188235d40728e8d1492150451b8bcd00d2178c4b48d610d3a26e419787050f1e33345b78439099e328c51e89471bda20cc4188af7158639844568e2d18aa2ef40d78d69040235f412c81251b7101a60008a3700fa021c5208a39039a25a451b85310086069440988fd106a2bdc04583bf063e22644998a2f0d2627ec1a38b3510aa219c034408b946e14c40d2881311fa20d457b831f113224cc34988550de221bc436814480fb021c520800114720394524832100fa03440e58a3c80fb000462089b906aa1c1451c894718aa2f345de8b51160e28f449080871b6235d40728e8d149215046b0869d194617b46558439099e01f456485e3050608046b08d691b6223f46f6808b106a232a045ce611afa38fc51c85310086069428e8e2d0bf609645cf8db916ce07744ce407d8ed228f400083550e2224840b08159029e021c52084411472010c0d28c41102623f40728ded039a398403e89fb0f72205c0458835119a1fd442d82e7066617ac3348347130e0f9c1d4408b924228e42988043034a204c18f8899173e21540ee83e680fb0c845208a49147a01f44dc87050f1e28f462a83211c7e29042208db1008606944a38d751d1a29242a08d610d3a2f345de85ed0872133c04583810706118c3f18e2d0dda33340d78d69040235f40fd843707162d9a045c9210a62204c18f8899166a2e7c42a81ff10de05142ad40879c7e18340008c41137228e44a380e51d1a29242a08d610d3a37b451e861d17720f0c382878f010e36bc0608ad3199a2dbc0458a3d010e36bc6b0869d000231044dc861d17720f0c382878f1472039452480c115a633345b78439099e328c30689471aea3a346f68c55081206bc6b482011afa1d5c061871112421da400080c1147228f40728a4915a627f447e828d10f623443d887bf11b2237c26183470d79030e0d48db91ba6379452f848d0186133473087f681170d2c7308a6b159e06bc716808a818737846e28dcc818327f451c8531034a23f40728a49146e0a34535887b072a23443df876912421c4446c88df068e03042f187b109861af2060c81311fa073444c86bd0eee2152043c9fd000228e447e80e51492021c51b828d14d621ec1ca88d10b621efc3b489210e22236446f88790d7a101c20a85c70986125411f87b0810f03440cf80c3039501f606881ca800300043b4876b069500c608c848080031e5c03e883501ca292400085e30e2e27f40188c3f010e1d1c34380c51125021e3da869e806335840728a490002178c666861d17721b944188031179e1a6c3fd87050f1e2dbc34e8a3700b628f4651860d1c7e398474685411bda1bbc65588c5018236bc6e280871c5901f641a883114820394524807d147a09143da8001102e0344564822d01ee05fc0a9825d05160a442c486d281ef29042208455076d01f60728a490002178c1bc8ac90bb6177c51b88650f62128445688f306ee028418e8307147a29042208717102623f4524822d0f0e16a427680e3055e162424a854f01ee00e40ab8a41079a0d1c20c83b101fe10cc03e810d02820c5a0abc3ab068e20b417989a705f104a638b87b50296226c44a881d1276))) (q (q (ReplayFast.packedGroup 6 0xeac0ae41f789be07dc20e4509887214222b5cb4903ee12a22b4c3f31771159652f815d9462057223aca5f0c1a2ea2000c001148908fe2fa841c8003000451b823f14922834409871501c611d21e2c835119500065238a3d000206da1c0c381149107ae61f89b9147224ac2058dd91bb625ec4a688bb01e207aa16acc3f137228e40bb8bb51556009400e82d512290e064f583c485a7333c55541ad844e291c0d6838105a50d3e16e81ad0f3a0d3a2a8c46d14622d241d5815c8a1301e41008508876f12a42fa8550850728e431a8912832328d43e288fd148a204c31a818d0506199439b885b03220edc57b455b8e9e10e4012801d04ea17b22accd75027e2d2c2a8c38b0a7f11b4241416b91fa29144098a3502d6064c33c8af6850b24ec142453b93de1262230c71713fa291c52287f908c20f343f642d3947e0b740d682d282bb2bf40e6815c8a5735d427f842c87bb38fc2804211804a0074159821087932f3c62a8bb7187e102451c83c914750bce51a88e107b907e60e7815d88ba057417941dd969207e409f41c59c5a07720a6cdcd038a297c22789b1039e2df40a642d1948e14c40d28898830728d43dd88e10c6a14ac168818302f903f651a87bb0c6a03f4295885e8a7329ec22e450b86060d3c01389228a1324ac241450195fa1172271ca350c6a138a274c8970a7d084e5188a5f0425002e274800a89db0e6c00544e984861c2a109cafd039a084a273c6c304762962271c6dd08c9122e0d388c50f2a1c3a159c02500360aca17acdc505e9102e495838b0c1a122a17ac40b0716373417a446b81de1cb400f8a9709021e921cbc16508d501de03b83970521135e33c863e859709ac1d142a39556211a06fcca301be28f20c9c2a310aa063c0c94247947e091c06c82ca899f2edc62a8243146a030c47d81a6857331545db8c3f08120ae451d44cd9aea2edc37283c30e0a07ec3a78b6f025a021a216cd75085a10c4261cbdb1299129e6ba8b4b094d12b6372807d0e0a10844b5808687cb290c38b8a350f8a29143348895103a18d429f42a1885a10c44a68a0f07ca0a845554127886601e41008dd91bb625ec09381ae895317d42fb43c9994628f45db8243146a06bc1e480de811f023c51a44258c1a10920c0cbb7027e06045a4413f9aea04fa15bc78b13221a2201acd75006907de012801d056d053622e814d03ed084e22e814d0425129e26f8bdb083912762058bdb0829122e6d88b488907297c227877902a60e741954477927a09c2236cdc508910e7657e845d02890bbe2b686051ad60e72053c43f05de029a121c6e5048628ea120ca3b0d9e09021dcce5b077109c672d827082bb39640ae414d9cb2053222ece5904e1116671a8e4488af35ac38e41539cc2054a0cfce61033d1146730872483772f740dd44498e5606ea219c4cf037510c65ee8754885b1cac3aa442797ba1d5a212c72b0ead021e0438b0688432d44583441d8b1a1d2a20ac58d1b75102e5b38dba8703089c1c043c188160f0210ac215149110463f28a3a824b0584092410d82a20432007c017001d0036011800c881701f42d340c380fa315437f85a7018628ea203c40503f50ff65b784f503f5030e5c2896b01850fc64ef8a0513b90c3647e8af7119509ee0c3855084c30c34130816304f50fa61f7853687bb0f7451a417d95ee05f21b6cbb7187e10246518c8d06d9096612c8418827328e431a8424805735d4015813887cf2bdc1b743dd8c6223ba03ec07d147505ee0bd8200872b18d419342e9946a1f1431b88e507290ae6174800505710f2e47284ac879317044a58608878b292448e847686d7315451d8a35146e263c1b543c1917e251c1b443bf94920efc32c424d925609342f7419d82f206721dfcaf90c890eee0438caa876f19e423243b38f8a1c5c22e40c9936203241c7433d946a19fc19e406580ca20921d8c1190c410eae1c58a5e8753166c3664395946a19e435a4393921e28e21c7c7a30dcd0e2e5c881c4833b058c0ce40e19516107c070841a83430b740d086548713009c55a438185ba009c311437b946e240447c41c188f611f40e08379947e28cc254437585e21eec169436d95d6081c00282e886d72edc5e683550fc90d1651f8a3312a508563ba8658840f323451e8ca309e6081a099cbb706d204cc6468bb7187e0f0c64a8a39101e08540b980f085d330fc5db8a350cd60d1210acc8d176e30fc1e18c95147228d41b48215101d081e15c8aea825f081c174812e809f0dec0274369991a30fc061832d155500c600d803086cb32345e7832f192a32ac0918aaa86bf204c450435996d6089c1d94355976e201451a41179aea2dbc562811702462aaa1a9cbe5101a0f1209fc13f1b710d2648e806282f713246b04135826a05ec24041938326119209ccd75027210c21a2c5e50df90cf636d8ad4806b26c401a897b0e461cb219cc70b0f1d0bce0ab832a85cf042418a42e3948e14942dc42d584ea0f52069c0d305a90b364bd87928487090c1e141eb87aa07aa15ec259062d0ae65a788a90fc90abe2b0892a847f0004523823f14790ab64168a54847f28fc11f8aa6854f17042e6429f82de3582143cdd905c6376a142c2c70507063c1ac425d87b624a212cc427085a294a10cc3db04320782126c97b01e100060008a42848725ac1ea41f7828a) (ReplayFast.packedGroup 6 0x176c0168a350f6e0df4716802f061605440df80dd008a154c2928e3f0506078440e817d148a24044658113123e0b2a0bec78f07922dbc214820100d228c43bc81530656051422e8afd14be371449541518bb2291c02485e3146a11143b587690619044e39c8a35158622b442f402f8bb2291c0248a3b0a9628e44138ac906fa291451a8a37022606fc39c80dd008a00bc5238a35146e240439c88cb0f6e29140a88a37146a1e6c01d88ad06520b2c42f415190ca2b0c13583cd02a20e8a089c5d9148e01242f18a35146e24045228a390f6e17e4222803b0f961f243b4876b0652044c48f817c82a31df4271881c8227176452385e3146a11143b587690f6e17e401d8a39104e044c4d489a7031a05440be418d8bb2291c2f18a45146a092446888cb11b609ac3b141138bb2291c2f18a39146a25e41d1824904d6232a024ca39148e044c51a861d0091044e52080191475012602485d9148e0df451d83410a960634521847b147a0bdc0868d610526044c1f78abd0aea161401381b90caa20243e1804f0b62224417182d904ce0b8412c4293948e176451d818d08f6152c1be83410092044c0138537037219542d487c30b62099c1cf83a5083509661cf83a504b20c5a086ca39146a0e4c39b810c82271764523837d147628d42a58a390f6e0a4c51a8a3b031a1be452385331486291451c88270f6e0124185805f0a0e12cc141881d0a960d9c0c385f302262edc3728c3f07861c140d88ccd080237b471f80e50a8238b462a8db107ae0ce41e48b6f08521c64109894d109e212c46542938b6e1a7c3b4876b0619044e66685d9148e0df451d8a350a9628e43db8293054a28ec024830b146a063402f8a39148e209c3db85330a0e044c14184b2854b16dc3bf869e852728d46668a3b031a1be42ec8a43148e152c0248a39104e1edc1be8a4509c6207408985b70bf21f2c36287c90bd211c41a388e711b60e8c4d38762822728ec5218a45103a2404024830b148e28d40c68ded1c7e039437c805f0a9628e4299850711360e8c1b381870e1a044c39c88cb04d61e044568314822728ec2ec82f7148e1494297830b00be12cc0f08a45148615047168bb7187e31542048db11472209c1644049946a28dc37b8395148a17645238a4301ca38fc23e847b0df237b451a8a37131e30fc5db86e507861c145e68087120228e441381b10f6e0df451d854b07f6032c51e8ca3080a0ca41dd829307de115450b833510ae0ad46e2831b00ba0aa427c83a305060d1c135804915860a9432188ad09fa0f4c08942939472291c5218a351476032c194854b18aa29140728ded06fa0edc0508403148e1be451c88270a660a4c04083a71ac1100e28d877f10350ede51c8a47148628d451d80cb065228dc4c78c3f176e1b941e18705179a021c0d883fb080a328c51e854b18aa291407285411c7e38b437c8ded1b620df41eb84931ac210e4149851b0372206c66687690ed6037c2ea87810bde076c40a87ef02f90e5651d818d8bb228e4523882706fa0d0434a845503190a4e51e8a450bb2291c52185411c7e38b437c8a39104e14cc283889b074617141a38395199a195425a82d904ce0a4c21d8080872b28d451b898f187e2edc37283c30e0a2f3404381b107f6101421c8ca3147a36c451c85d907ae291c06f85d50bde319c63480f1042e020c25a843b05250636523888f147228d43db85d906fa29142a587ed0afa290c5f9876b0b0225e40c688370c9d0ca651b8901146a1b7c5228987130a20742df85bb0c6a1f2c27442e982e605b451a85bb0db10b265db86e5187e0f0c38281b10802291c6e2822d0a5e14cc51c8a350f1e2dbc21c807914621de40a9832b028a117457e8a5f125608040d78c6701e20ca444882930aae0b22086ca39148a0ba4086402f923e00bc41b42d382d20e520c2cb490b55044e28d8e2d0e2e291c5228a35103a061444d83a31b621e043c288ad0cba29142a086210632044c3f78d61062a142441f82d281e72edc20484ad09e603cc5f2840304021c6437283c30e0a06c420284391c7e333c2f78ded076d17665248a43148a24742e545659c7e15921cbca3502da0e5a2ebc6f7146916865218e2d129216822eac457176a17d425485a788da0e2c2d345d380f216322e7c08b16162ed22cdc3f90b3516e61eb84308a8f177c2a3864c8b1b08044a6892b1692297c6e6858c8b63291c25f851b0706157a1dcc39b1946358419c891507fa045c1dc458d936216321dcc0691256169a0e7cb7d127a073c1dc45ab87f237342cdc77917a6166a01acd610bee0e2c6e68a5f089e1de40a98035065516362278b7d039e16322d3ca3114be16863bc859b95fa16360a9858c8b2f2df42cb459391fa2352228c4510b25165e22e893d08a2165a1dcc45d0772165e72a85938b560caa2c6c45d028a0caa11ec92b14be2bf43c881530656051411e845c8b17238c1bb457b829a15045214213976a2d24236838b042503fe07f8b7309f50ec649583b108151596562894d1b8a137c205846d0ac900060008a3a812b01e45df841c806b051422e8b7d1362025401a448388162cfc52f841515fa373422e80c9090514fe26f840b0a7d15ce6e285088a1b23f441488dd11a9120e49e84511caa16ac195441d948a38fc2a08482875717d4254846d07550436086850c8757)) (q (ReplayFast.packedGroup 6 0x1c140d887490ab636c400e8a4501ca371411a8027148e28ec0dc8a350e7a0b5c12b826705c20b647168065106a0b8c6f680870b7a170c5168a5309ce01e420e892b176a2b141fd85ed01e204c405580cc816f29145218235004e291c0dc88fd0e7a0b5c12b881300ca021c2c48934810f20cc4188ac3148a28d41478a21030e02bc26984d70629019647e88ca803b28d430e8a3f148a021c6d88a39147e28d403b88311066128456185af005e35d400e8a3f146a291c1ff8d61199a2edc3728c3f07861adc5b78ac514721c140d8840118aa10242ad8a45148615047168ded005a38fc6e28127146201944188833158612844568a37079225340458045059a08f2043ca4901ca290a03bc8fd1195019647e88ca803b28e451d8a3f146a1f1447e8a45102603cc413801d0d0a0bcc470872f0a22189452189fd08c220845618a3d07661e2411681d304c6207418c8231043e0adc2698a23015e28842e38aa310fe22bc4da89b30559007651e8a3f148604346b08a4501ca1504716801d1b6233345db86e5187e0f0c382802f1aea28d40328bcf1b8a38fc03b816d02ca0c8c0b986210bca021c5b78ac5018101de51d8a3f146a291c5228a4301ca08b40658e3f1b8a16a400e8c3f005e33345db86e507861c140d8810d1ac210040328bcf099a15046d88c55081228e447e88131aea044c51f8a4514860394032810d1ac238b400e8ccd005e08b471f8dc5187e2edc37283c30e0a06c42008bcf099a29142a08db118aa102451d8a391aea28d465186b707922dbc27f808b129a049c06284b50b1201dc4c38985165617941d88815169217bc6e68b3f00c101de523822d1c7e28ec1858a45102602dc0588077015a0a446f682990f26084a089c5190b1e132c5a08ded07de0fb42e181550b5a0ad405784bf0bf61fd41378a8d106a20540c387ed084206bc2f682fd0a5e0a1c0938a2d0b1903ce5228a4901ca290a060cc3f176e1b941e18705036235842008bcf099a01e462a84091aea328c1e481e9129a24ac2cd8dcd03020a9c5a4407788f628ec2af82b50cb501966668bb70dca30fc1e18705036228fc521810d1ac2100452280e50a8238b46d88c55081228e40178d751b8a38fc032816d02ca188465186b70ab62dbc0938ac503d224ac1fc877902a60cac0a2845d15fa37b452f4065947628fc51a8a47148a290c072822d019616a451c8827005e204c0798065147e28e44138a43147628d406580f3148a28fc52180e5005e28e45db8c3f0786333451d8c55081236c400e8e2d0a8204346b0822d1c7e35d437287050362100435b855b16de2b14062802f1aea28fc521810d1ac233345db86e5187e0f0c35b8b6f158a28e438281b108023154204855b0df22914072822d1c7e16a451d801d061615047168db1102612d42c48825016226cc04081db068e01dc0788793035e37b406040658a32163c26583ef07da0ad425f85fb00c903ce522802f051a28d451c87c5130e26044c28983103a18d42718191064e1e0c4d488db112e14a40e140c59aea15d46f6889101e21e4c0d780c1929a0112040ca45147e0a3451a87c513f627dc3c387810f0a1b84238846511b629543e481c30e82195a00ecbb70dca30fc1e1870503622f3451a8a37131e021c0178ccd16de101c51f8a3b007636c462a8a391aea29145218e2d0a8203940868d61147a328c06f8719040225342368dc51c7e00741c58dcd00c2166c4bd80f10f8d00760178d75129a30fc51c8b490ad6009400e82750f9d01861fc859b0ef225ec0a9879306560bd41ce4049947e178c0e0402f8bb228ec260802f146a23841bb402f948e28ec2a585d9005e28fc2f181b906fa01241848953048e036c2af88e8809336c45208a471476152c2ec802f147e178c0dc8a431472270438b8a350f8a30fc52285411c5a31541be8a37179a263c4808049064619fc1bd833d0db622741cb83071ac219cc3d68061079e02ec259821b088e114c0608745068e0f7c51e8ca301e5012651b8a35131e2f346d88a471476152c2ec802f147e178c0dc8a431472270438b8c3f148a15047168c5506fa231c37c80490f0e1dfc4f3828907ca20544728d61147a328c0794049946e290c51c8a350f8a2914271881d147a1764523802f147e28ec0dc85e306fa0d044638a35146e28e411a897d04ce0c0c37c89010a96290c4e087171196215c0408a2900ba1ea40c3884b0be500be0248a35005e19fc52088b511c2157452140498bb201242608a3a8093291c2ec8049005e031c2f18a3901ba0c3201dc17302ca05b451a837b0076031206ec14f02c21282024c5d90092130451d40498092009c0178173064605940b68a350bb2291c1be8a3b0a96026c1a088c7037211ec065851b05c603144048a3d148e14bc0dc85d90b522ad416c826707d20bdc3e1804f04b1031651a8a3712020ed2024ca451476290c51c8827005e28d433f87b70196012447388db018a1ce44bc844b0c620cc42fc89a7049e119446482f903ae066c45340c5805e28e406384a102c20c32024c02f147228d4063867f018a233441884a0805f00bc2ec84c1147501165da8b490b4d00be5238a39005e290400c8a3a805f28d430e8a3d1b62290c5db86e5187e0f0c38281b10bb2291c02485e3199a04346b08401148a150451d854b1472209c6f68ac90bbe) (ReplayFast.packedGroup 6 0x28d44838a2681ff28ec51e8087191a2f34367835118aa1e3c07f8ccf16de35d411a8a470bc62a0c1aa8a37146a263c5db83c109fe37142858c3f147213cc1fe8ded1c5a05bc651836d1ac200ac5a584a7082a11241c5841c81ff28dc0138c55010e32345e686cf06a209043c781b1148e178c6ba8ded022620a46b08a451c7e1d242a08e2d1b8a28f465184f3156a24545f282df080e2b1451a836b14562e544a68509008a37646ed897b1b12006c08c80fe822725a451b410d837205244be40f384022ed41598b94800f28d425286f9046a290c522881312161f7451e830309ba2ce440e822901e600d40a0824b0dea194c4d389a909361f2400340f3906a17ec41d84850d5503964318a3c81bf059c00e40dd882e28d2066c37d0a620d62065c0cd1492032c52240cd948a292448e84f1147a28dc0db8a4906421dd450140cb920e0c8446588311066083a063c23f075503165da874d1616130a060c78f07f9022e52287d6810f00040054081844e125a03bc32d17c90196315864b15a20aec4cc82e480c30df40bb405388b209c40e28450807f290402083a7074100ee12d828a806b28f41168a43148a207418c86fb016d00be5218a450e2a11a200ec2d31469002e0058a41146a238447e88d08017291400e800b1485007652485cb123a290a005ca3d006a291c0168dc514762b2400e807b148a15045db8c550486002c0d28947146a00bc47e8a4b1b62233c6b085e3147e1edc6f68ccd0bbe176c29888131aea38fc065833900762dbc0ac831d018e135c3b5840708c61a1c2fe80af0d26205c094853d077a28dc5e782c702d604dc2e484810dfe01e40d7858d0f2604bc516403b803a291c51d81a50a6200ec094883500ed00ee5db8c550016090c19c802f006a291c2f18ccd16de101c51d8a3f146a00740658e3f005a37145228541128e23f45258db1119e35846f688131aea0aac119803f106e2b0c06e8b9f088a310440081f1081217cc0d78127131206741ed899d0b1900d600e8a471476014c00e8a47147600d403082dd007608d44be8a3c80c3291451f80e5148500d651d801d148e00d416e8235007625f451e4035806a28f2029c0f3147e0b745928a3c807700740d08a3c806b29140178a3b147e28d4523822d0196290c3db801d034a14c447e8813006a056418e80c709ae1a4c2d88a370bf61fd4185816b106a13140a0881d1266020201acbb718aa002c37282430d6e00bc6668b6f080e291451d8a3f146a291c11680cb1b8a290c716801d034a251c29888fd102635d40328c41081206bc27f80350616014c41a882915ee04a44998d61173e25346f6806b09be102c0dd83f914be140a01acccd176e1b9462a82430d6e2dbc0178d75003a28ec4a38065188210240d784ff0016101c6518a45147e291c71f8dc509e6290c2a08e2d034a14c401d87cf15d62d2c253846d006a20d44148af7025224cc6b08b9f16560ec459f84151b9a018201aca351bda05bc1618db10069020641285d080d704644ce80630b12153a032ca3b147e28d4065801d005e0194029883110661282032ca3f146a032c032883110661282032ca3f148600ec1948a37148a00bc2d4801d148e069429888fd102628d414e88810fea0b0441b85b101020fbc04b82c307c6076a029ca3b061629142d48a47034a14c447e8813146a220442987f505a209fc2d8805306660e0c1f782c3137e276418085c6803b00740328a47148a178c2e58a49123a290a032c02f148a01ac5248715141a01946678bb7187e31542048a3b0dca0f0c38281b1147223f44098d75148e290c7168541070214ec48e876f147a1adc09288310cee200c5928b6f1ac222041338269080e106449a85ad086a37b440a8793035e1592035ca3d003a019451d88fd011628d447086250d0a28e43e286a511e235843978c5500d6291440988b5033612aa035ca39148611840178d75199e2edc3728c3f07861adc5b78ac50e0a06c420084090ab6328c5238b2504ca003c11a88070c1a209c0dc8a451026207440a81af010e283448e8a9b00d5021e0178d75129a38b45218ccf148e021c6e287cf1bda10b40fb892b083902de2f988250ee1022e51e80b7003a28ec0328bb7187e31541e18a47037208d44038b2504ca003c6f68a3502da05cc2f281650c4236c47168a43199e2edc3728705036200bc6ba8a450d6e2dbc6e28277080e01e4043841d179a24ac06f808a816f28f400e8a3b00ca315452381b9046a2c946f68257060636c452188fd148a02dc48e84b1015e0a442b88187097e17ec1b840b7948e2c94132800f046a201c66781b9010e37145db86e5187e0f0c38281b10d6e00bc5b78407194638fc5228a430a8238b451c8d75146a28dc5e6898f01be05dc27f84330ab2093420e408786f2036c23d862e80cb291c00e8a4500ca178c52480e514850196079801d147628e405b8a3d003a08d40138a47147606e447e8a3514722914521873d05ae095c413881300ca28d400e8a471472291401780cb104e06e43e288fd102618d40c8814b010e20d409482c702d6065439b89a0810f28d451c863502d2059c52381b9148a204c23c87f5032a16c44d083e90f3e2552032c81d00ca23845ec89fd0c4a021c2c485c700d621fc1e64065805e35d45db8c3f078628e4521810d1ac21b9435b8c550812)))) (q (q (q (ReplayFast.packedGroup 6 0x113a069ca4512021b2c25840b5803e17041ed89b1010e28f42798c55176e090c6468ca3122a2aac6b08db1128e2f341b684a91b8a3732026c09518aa290c2d9801f0b820f6c4a38a45146a008c6d88c6718d228e43b380bf0ec228dc5e78609009a178c524849913c6277c23788cb148629145248a0d077e24740438c8d07362edc3c784ed187e102451c84cf00ee10146f68a3510261c541e58831016a358451e8ca3199e10e4279813306da1c6406284a900d22ea452f844f016e0e3c01585171096230a026ca371486291451a80230ec223f440988cb106620c4026837706e602440028517118e212c0c386f90d4e136c2f9404d9486291451a8947147231a463380bf0ec2292424c8a0d123a278c4ef83bf016a0ddc46d8527136a11fc06987d30bce01341b840d3860e1f4205bc1f9039638b204ac83511fa232a048c235148203641f78437012203a2026c1f50d31008e0118a3511c20dda011cc67012a292401189e91485008e63389471472025452480b7120e034c01180f1147a089c1bb88cb11b2237c02640d3928e31a463380bf016e28e404a8a49152e111c191890714da240a05bca37016e06dc51e40b7816e319c04a82c501a6319c04a8a4913d2290a069c0d3149102de05b80ff1479025604a85e305be06e423d847d0ace039204ac09517d628dc2f181b9004e0b6c46b883503de138204ac2350bc606e44e781df03de035c06a81c8809b034c51b8833009a025433881e51485034e0dc8047012a13ac52240b7844e28f204ac7730eea0d2a02cc0d5000901360dc8047146e31a463380bf128e28e43b38a970ec2128c3de404785be034a019c9471472145c0c38a4d102a23f44098934803b24ac4a68184800f137c5228e3f0a821542002ca470bc6044c51d8235147a043451a801d0612291440988fd000a20d41c184630586157c007817f1482094414885190b6900166e28d750226002c6468bb70dca0d4415f8a3d09e6328c00e8a470bc606b461f83c3122a2f9451d81b9146a08d40b78d61158a04740d88407061223f45228ded01b6254c716812500b20134019804702561be40028a3d1026362401283990a8a04a405b898700d5001604a86f90bc628f40d68a4512a638b471f81b905c637140058c8d176e1b941a882bf09e6328c61f83c3122a2f9451a823502de3584562810d05e20c2440985411bda14fc4a68b95000e178c51e81ad147229147168235021a0bc40dc8a35061237b42e185491122153c242831707b60014218841d12562ed46d888e110421bd40d580fd0631001e273800708620ef420e84bd12562ed46d88885066d001e2f181ad1472371411a810d05c230fc0dc800b191a2edc51a8ded026e139c37e8431179e10744958bb51b62001c161412b946a011c51d85e3147229147168dc51aea002c6468bb70dca0d4415f8a3d09e6328c61f83c3122a2f940dc823502de358456281b1080e043416c82e105e2204c47e8ded168204ac4d284bf0fda15243f883a5073e28b404a85a90a3216b44508935151a10ac057818703da12bc148829b0346094c00288310832060c18c4125822628ec52385e3003a28f40d68a451c5a06e41718dc51aea002c6468bb70dca0d4415f84f3194630fc1e1891517ca28d411a816f1ac22b1408e81b1080e043416c82e10612204c47e8ded0abe2d044d284bf024a15245ca8a2d026e1bf45e780950a3223d445080e306421b241194095948236bc306809481b7044c52385e3147606e451a823502de358408e8bb70dca002c646835103620afc51e84f3194600740d68c3f078624545f28407021a0b641708309148a204c47e8d7501b6009c2af8ccf134a2aac092c55f1b8a15046f68e3f024a162428c88910a9e29046d785cd0c1a174a092ce3f129a28f42af8b411b8a2b146f688a1151a02bc2e881870b860a44516825504a2137c53187e1037611545208daf0c1a163208eca470bc6044c51d8235147a0434178801d035a28e40dc8a35148a204c47e891d0e2a283408e80db0abe12fc2fd86a70d72088425881a300c620d426382850c6a064c0f68945032e1b5208ec01d022628ec1848235148a28f4025848f0e2a291c44585e3021a06e451a88fd12a62abc017861d0b8a29041b9838509aa047452385e314762914506891d0372204c47e801d000601340928062823b049c19f8343023a106419d82531441049e18b854d0af20272092c55f13490476520833f0686108a04eca41013a10d420f4113948e00745f58a3a803b28ec00e8235148e178c07f8a3c80cf291c033801c81ff0b7c1c48a8280cf28ec16f82350bc6043451e401d81fe28dc4838a470bc628d45228a3b111624744098715141a08d40dc8067148e178c51d80ff146a08d44458a37120e15bc2c385770abe044c09281670006191c36e873d0c5228f42a780af0a1604342b88a3905e2094c00e87ad03e5019e25f85fb151a047435c82210b76018c0dc84bf0bf6204c51b89070c8e019c42a8629147a2c0c0c78693021a0c5417881ec824b178c0dc8a45141a204c48e8a37120e018c5228277148a26cc4da8125141a1c544098a37146a241c40e80b1024e0c0c51e41278bf6239c46d865f06ce00a41678aaf0dbe071a092ca37120e2342047ca45141a204c48e8a8d023a1ae4110881d011e07443004113946e) (ReplayFast.packedGroup 6 0x13cc0148ded148a290c2a08ccd1c7e012444389011ac2328c15f820d0d3a2dbc0698439009e2f341208bbd122a2aac38c820100720c741f78437067e38b40298577001a111c48485f50bee11b41c58a3114be1de402a8a3f1946221c6b08a75199a29140048443109602e45e380b30c3e278c4ef8065170501561c7859680a70394520809f0b521a04522845b141a08b401685990752170c290852507ea10ac2d64039809200dc480820d01a600ac51d802d056a01540158a3b0a9600b401c858709c100e60248887148a2404106802b006e290401c83cf1476152c0168a43004228e41548a0d013e16a4116891d0d0204841a3827d09c215dc409805280ab0d0417f4053914222ac0578be909f5013e51d861701a2228a024c037148228ec51b8617048a11040688048805720d41b7402186fa03941168037148216a411b802b004211ec1b18887146d0086072822d006e29042d4802b04e628ec0d2854b005a148c0ea8887004100de51d8029147e00b41be80191472021401b82b10b0500de0728029147e006451c82ed075e0df4116802d021e062c0b1856f00fe162c3c64021947228dc01b80e505da08b401685a900422ec411b85a5048a0d8c22a80bd0abe0e1c03987fd0b3202d422f8055023500ae220802a8093034c17f402b85da0242014c02b148200a430e8a34805300ac5208029146e29140db804d148500ae0148a3707d200ac0028a42805723f40148a370a2e061c04583711096232a014ca4501ce00a437b8a348053290413b80e7046a00b451d810d05e2142c61f8a39060606e462a8a45148613cc2d48049009e333c2cf802b0bae00a40738a43046a00b451d850b187e31540248a3909e60c0c0278ccf0372167c01585d706fa16a403a806f00da1a041818a45141a08d40aa85ad091e10d421788c7062e15dc00181028053014c51c802d147606e42a5837d046a000c06f84e30f5a028446385770b0e157c01480bb03e5014e40e8a3b06fa0c0c5228a0d005a231c2af80290f52204c058402b946a263c0728c8d176e008c5e6856d048610240d386e506a21e3c03b8ba708ae06c420284291b8a29145068a431bda08d471f8d7500ce129c26485ad169601bc2248ca31ac2123c01584150716373452f80c9089e2df402980db01de36c42968d8b0232036441d808e809f01245228a0d1486009c02780e7146a240442b8a2710f6009c11a802d14760434178850b14720c0c0dc8a451486247450682a900ba28e418e84370afe0d1c19f80af015209f402b848909220c6442f813880bb231c51d8a75148a157c02e87a9030e1394074404f80ce22340aa40498b52039c11a802d1476043416c82e1060606e4521890107d200141be85470bae152c30b88090092009c42b840f08f6161c3e1804f0a360b8c1cf842301060af2024ca4307d2001430b8a3b005a06e4024840e81d320c438a820e81cf0b7c01680e7156a28ea073c235004e2a9c51d40e58002002a06dc72d0f4a11ac00d83da81b3249c51a40d79666256206aca45147a0c2c068802d11fa08b4000804b1026283448e804d070a083452082450b52157c06982ff103e11340bf8063052214d40018251093d034e0738356817f30fc4dc891518aa0f5201dca49147a08b401d8594816f009400d8874803b18346e289b9010e32341a881b1057e2dbc2038079147a13cc6518d75149228dc5e68693065e12dc48a82fb1556045c516801c80a71e4402940b58a8a0bb427b807e8123097c0b8404d90421c545c74047948211540824023804628ea01ac227147900ce07a81208047291c47e88cb0066251c51c8a971486008c16f85e3046a043451e4023949200d40118033106a20a45208c6918ce085c10e801f14921be42208087013e0b7c51e82270b2204342ee85e10a0a294c1ec8545009900d601a85fb148a144c47e8813069100d652181b9097e178c5248091105206e425f80870066008c52185e3006a28f42798c55191a0e6c15f8ca3149237b42d98e2d1ac21a7400f85c107b637146d88e3f1066080c0234091877e12ea026ca6d04f1011e0438c8d199e011c5b78bcd0872090403c89150546057201ac227147900ce05a8a35009a240446888e711b6008c42b88cb012a290c5228c6718d2251c51c8767152e02fc3b0801f102628f405b830301a60244002884d118e212c37c803500660be417440d3946a239c46d8a43148a251c51c8c6918ce292424c89df0a4e034c23f40b7810e251c61f8c55176e1024646839b0f1e28e45e684cf00ee01344808a35119620c441984ed0c2a35843a488d111ce236c6f68a430b66007c2e083db148a008c6d88761147a328c279836b172a03544a38a39010e323461f8c55176e10245e684cf147a13cc651836b172a0e6c3c7807709da013448086151ac21d246f68a430b66007c2e083db148a008c6d880b7123a01344808a35128e28e4522881311a2239c46d8a43152e31a46338a0d13be149c4da806281ab02dc506891d13ce20ac0fa820e816f38b471f8572816b021c6468c5507362edc121878f09da01344808a350c2a35843a488d111ce236c6f68a430b66007c2e083db148a008c6d88947147231a463385e3149212644ef8527001211fc6678a3d19462dbc279891508722aac38c80c501a62f3405a836d09522ea452f80b700d2)) (q (ReplayFast.packedGroup 6 0x23f446540998dfe028204bcded1b8a18344958a5f148a37b46e2860d00ea1a7421c852b091a290c7168541039a01541ee408d987e0f0c30e8bb8810f021c6468c3f13720d443c74069810e323461f89b906a2030202dc087191a003415f8bb906a20b0c4dc84c5187d015e2e38a21015e121a01bca43147a01d40728a4708b6261c18e8c8d0246059c3068e2d006e22cc02b8075148e28ec5d58d610d3a00646ba8beb199a37b403d8e2d02da183445b84ef0f261d3c468852d0f1e2dbc71f8ac5176a01a4518806714be37144954057946e2f3451d828d0d261b3c00c83511bda2eac6ba800518aa3584666824101821e3c6518057122a18742ef88d115562ee446f83130a5a25344d3811715a201a437f8a311c7e104403381dd08e9015e1168713130e059c0b684d9063a00146668ded1c5a03946468dc5096e015c43f804d11060c4202bcdaf00c638fa01bce2d01ca291c646894b02ce05b426c80750c1a171c02b84870d2628dc5e786cf147631546e283d501a22fac00c80371bda2eac6668e3f1b5e018a02bc0e5191a291c30e8bb90dca0d4403a81e71ac21a746f685e3199a171c116816702da136409188130c1a328c15f8b6f087237142558a5d033228dc5e783c700b60c1c0618a3b18aa0a04555801904461e4c71f8719085a35d45758047129a2cfc24e805680eb28d447e8a2680a7014c21d843d1482187451a405391fa014c046805311fa18741ff8a45102629046d88074811b28d41768093013e0264520850d011a1eac465408d8a6206943ef866f03c6118c0b18b65075901d66b085e3199a027c03a840100de2edc04b86c30a6237b40d28a3d001a00a45b784631b8a10e41d6812900f20f441f08e2d146238fc42e82c70ef20dfc29c805480a7021c0298a3d010e187452085a907fe14c447e85db0bbe08b4545835b075a20d4465405391fa28d44eb813d028628f41168543062e1eac465403d810e16a411c8053012e2a2c5218681100202344098531087e042c3d688cd022a16240d2883502522a340c38a3d0b860a5401e408d81c228f201ec7f103f9002611c808d019e025c2d48009007902f614a8b5a817736c4022406d8ef2140402a404789be03144a68db1003235d200bcbb5008a1542008c011002e011a02ac06d00aa067a05cc3c50a3902d6001857a816701dc1ac40b180020332054c00b06d9028604382068103020451f409d844e03fa04dc5b9085902461878546811f002c1b2402d805a2462045c22d00062d02041c00102bd01b6036832a80ff3154043869680f731540438c8d07350006000800a80ef0004005407580e62edc37281b080e7002c6468bb70dca0d42037ca450a82290a036c1570006051201dc0030075019e00185a080cb000c11e404580060112031c0030771017600185d480af000c0a640558006054a029c0030929013600184ca8097104c5244049800623d201cc00314c500de00189be80671dd4524402f923a2922016c92d149100ae3b98a48805311f403d402193720d4415f400d8dca0afc1a880871919000e523800314790026019841e80072914521891d005228fc016888b147600ac51b802f001a00a451f8003005628dc01780e5191a31542768ccd07362f343c78b6f080e29140048a3b111635d41168a43123a38fc506881306de2f1c1f883770b8a278c58887ad1c5a00e41e387c901c622f401b8a3f009a36c46668c8d07361e3c5b788871ac22b145da8ca309e637b448e8541017213f442f87090a2a2ee42b08b7f00420da40348c3f129a28c43b28b4905ea0e3c0e7400d946a0e14506881301c602e427e8a39001a0b442f881f106e100e6072822d147220043d580b4806f150c4e6840d147100be3ba8773017100ae522888b005228fc521802b138e2f1a015ca45111603941168029147e290c0158a3b061603946468c5509da0e6c5228003111635d4279822d005228fc6f68a43123a15046668e3f005a00bc51d8029147e0354521402f946a2edc1b780dd005e18741218385141a35842e28db10f1e38b4025837316de101c6e281550b5a1b2c651848f179e24545558117129a10cc5188779006e15dc2bc84c5013a0db42e68482806f13cc6468bb70486328c48a8aab129a0c2c71f85d111220dc42e682d106da120a015c3c70d4228e4178800d00430bc4026836f11fa2f1c1bb8615148220d42e28b110f5a1acc2d2825f125d003651c8a3b01ca08b40168a3506de037430e8385100214c42628a410c5a0dcc2c383608007003451a80030c3a2902001c00d146a00a4522802d1476000c53a80eb1472187c0744003800637646e2802d005228fc522800d1476026c6d88c5509e6290c2a08ccd1c7e2f3c0728c8d176e1b941a882430f1e2dbc27a8ca3122a2aac214807907ae28d46f680eb1c5a0db451884570ef22ed44958a5f0b2e26c46e6829f0951000e0168029148a003451d800314ea28d40758a390c3e03a2001c029004200b451f8a451476026c2d48a0d045a290c51b830b005623f44658857148a283448e8813109616b403183430006049a015c0af11fa0d7a010c02d005229140068a3b146a08b414b8179004215dc0c5888f147203dc30f830c80430c942a78a2105160c1c0578a3709a22404076400d8056008461f8a39006e36c452080e5191a31541cd8a3b0a96) (ReplayFast.packedGroup 6 0x290c0728c8d1bda183400a8d7500ea2eac6b0800f146e2f34120878f148a38fc2a08a3d09e608b402a8dc5167a333465180d300c603045b784ff129a14ac6d78a310b5201b452f804701b6129c595802503fd003e007883511fa232a007c019147a005461f8075148e28ec5f58ccd175603446b0869d1aea183471680e5191a37b4116800d0616371400780210abe2dbc0498245015a1ba421c8ac51b5e15d40148079020217340094019948e005403a8bab08b628ec0d28531008628f4116800d003a0c2c11587ed0a360b8c05685750a9228841de829506b6013200ac0031476291c00c84c11471004e5da803a800728fc0118ccf00f6315451d80e5191a000c1eb8a470bc6152c1be8013146a2edc121878f09ea2dbc0c488c7068230fc23d8345081228dc5e6848b131e10a45d38075146e38fc0378a351c5a37b46d8805d1ac220a43a84013948e28ec51f8235154e28f2001ca47148628fc00280e5002a004c6ba8023199e38b403d8c55147632346f685e300b20d1451a8bb700de01d451b8bcd06aa38fc1218db1131e030c210848b01820d4c0bb84ff1212000c2ac40599476290c51f82350bc6016203bc4390e3200da018cdc5006101ae6468a3d194613cc0664027999e009c666406986fa0bb40218261063d016e11685e3060a0d3a018c40b006224aa02cc05903bd013605283ac808f18345ce40379b8a0362012c02500361f9a014c8fd045a01d414c80ab09de22dc2e38a2114750076068855f001f18346e2807700ea23f449f8d611bda01546668c8d1aea011c03a860d001e371447e893f08b635840458ded00b600a41768531008606942628b030a3e164c5ec84630a9214f400e88e31772024c0a380f901f6041c03e402980ee08b403a88fd127e35846ba8055199a016c5b78ac5001e323461f802900ee08b403a8aa711fa24fc6b08d7500aa333402d8b6f158a32342798ca30366101c7168a43148a204c306800f1b8a022c6f685fb153a00741e18205065e2ee40248bcf179a0dd45968daf02120c2c03c8a3100da013447080370cf61a4c52e826d08ce18d435f404d898e20dc52f86f500d62efa014c4bf037a023402480d31b5e00a2023ca3918820bb426289b9004238b45ec835116de2ee40d88407158a0f0c069894d0a560384518892b14be01b2014c0c5012d00762a48d7500aa33345b78ac500ee32342798ca30366101c716845b045a034c48a894d0a5628c40368a5f1256137c08b8a2d023e36bc1758bb0801f01d447e893f1ac201546668ded1aea0c8401480c902fe003c0da8069010e2dbc56284bf0bf615245308a43148a15044108e3f1c5a30fc3068dc500ee01d422d822d0116015466688fd154e13cc6468d751946007425b85c7015e186c17e80bf145a2aac1508047007728c44958a5f00d90076026803b1b5e28dc1738003003901562f1809c80a738b452f83f900d9003671f807709e6178c6668ded191a328c0d980531b8a015451a8bb7148601bc1ff800d1ac22dbc203808900aa2edc62a82428113034c0328e2c80ab014c6f680551052028202acd6100aa290c522854100ee32342798ca3036630fc4dc8351057e178c6668b6f080e00445208dc50b5238fc1168e2d00ca034c104832f00ae2f32032cd75158a36c40bb894d01aa02ec518801b0232120403240579c5a35d403b8c8d187e26e41a882bf16de2b142798ca30366101c6d88a3b18aa0c2c06882d505fe03540bf80a3146202dc03681eb14bd015603b8a41013e23f42d4822d0bb6177c0218a8b06b60c7c41a88ca808b38b403b8bb9001a2dbc3018e3f191a35d41e180d309fe05dc0dd804514622d2c0368a5f125637646ed897b085e111c4848c550811014e2f18a3f175635846ba8ccd00ee18745dc800d16de2b1464684f3194606cc203860d148a08b42ed85df1bda037c0298daf0b5237140718c3f0786034c02a822d0b52038c61f8a3b00ee2eac6b08d75177200345b78ac511fa08b464683c301a6011c6c4835b00ae21e41bb4055813624ac52f848d00d9014e06f80b50bc62eac6b08d75199a01dc30e8bb9001a2dbc5628c8d09e6328c0d9840700ea29143068e3f1592010c51d8a43034a014c2a080b900ee14f428785311c5a010c1168ded0112182c02a82ed045a176c2ef85630b3a294c10587eb017a153c09d40558fce006c5da842714621de402a845d1b8a29ea05acc3f00ee32342798ca30366178c30e8bb9001a33345b784070786034c0bb8bab1ac235d4562894d084a18346e28ccd00ee00345b78c8d0786034c0bb8d75129a328c71f8a451bda24ac52f80b501ba17dc1088c550811038e03a844100ee027c5d582ed04be168c1b78835125d01b671f8a45148638b42a0806c817314c447e80b881bf178c66680770c3a2ee464680df01a601dc64684f3194606cc0068b6f080e35d45d58d61129a2b1451c807505da0384212860d1c7e37b45218e2d1462371403240e1845a1d3426f8daf004a006c31640df98820f0c30e8bb881bb25345a48dcd136212345be87911c5a11dc02a40db89be102a06cc431037618342aa40d79aea129c5a5840a81ab36c46e2843281a728f465188ea819b24540664009948208dc22a800905fd033e51080af064a05e418c828b01ad03365558b95199a008c5a740c994720bb40ad87cc8143))) (q (q (ReplayFast.packedGroup 6 0x1ec15f8a3d09e6328c6468c55001a2f3c120891517ca101400181fb1b6228dc0028ccd01a605dc06a8a311aea13fc6e28a3b00da002452f860301ae2bac2b48222802328d45db801101ca01ec15f8a3d09e6328c6468c55048224545f2800f1b62001466680d302ee29046e28a3b12560e2c6ec8ddb026a04fc21780988023297c0364003947a003451b8021105e00345e78a430a82291c47e8a35002628d4417800d146e000c51e807f01ca01ec15f84f31946323462a8bcf048224545f2840514760c2c71f8a430a82003c5208dc5045a36c47168ded063a0fa40568ccd091e034c21480110f761304054845700ba173c01b8d61146204444d5863700da217c52f84b9055d004e0098ac9119e0072009c00d146e2f3c03f80e500f60afc51e84f31946323462a8241122a2f942028a3b09820ae45ca80248023003c52083ef148e28ec01e8a38801b039451e84f300f60afc651800f1482291c03f8c5514763234009800d002200845db4011848624540088be5199a10142f18beb00b60fa461f840900d60092008c07f01ca01ec15f8b6f080a00344178013147a291c0488a3b061638fc5218541001e37141168db11c5a31546468ded01a610a400c8013001a291c51e8617001e2904122801500220bfa00cca35176e130461f84090032039403d82bf16de01fc20284291c7e003c5208a4711fa37146d88e2d147632346f685db119e358402e820100ee2424518801a80330064056848f02de358402e820100ee2424518801f04ba01b2012c429003100860078a41148e004402740199476291c1be8a350122185c2a5830b001e29046e2822d1b6238b46f68019037a0b8c2a985b10a5e078403c8a3100da297c495820107e6358200cc00f148216a452384550071005652380d1147500360098a3d148615040078a410006291c0728dc500f60afc6d88e2d147632346f68d75001a00146668015002631541218bb700123154121816f177100560608b6f01a605dc00c80d502ce28c40368a5f125600c4361823b090225344008d610082005461f83f30089002651e800f148209140028ccd148e03946e2822d0b5228ec6f68d6108820044068800900ad00160078a4114860fa400240199aea23f46e2800f1b6238b46f6817701aa28c40368a5f076224ac4a686211ac220a40ec4013979a28f45218541045a003c5208a471476004c37c8019105e0cd400e837d06821a540244013979a290c2a088fd066a25a44688d61003201fc072807b057e28f42798ca3191a31545e68241122a2f9420284390026000c007828d1c7e204c521854111fa37141168db11c5a28ec6f6882f109621342608a39187e2ef4035805d040201dc518806d14be24ac6ec8ddb12f6158445c88bb01e20a5c1728641019e2ee441286df112d0076072807b057e28f42798ca3191a3154120891517ca01fc2028a470bc6333406984290bbe176c71f800f148237146d88e2d147637b46b0835d00ba080403b8c3f15d628c45de8b4f003701b463385c114be0864495401980fe039403d82bf147a13cc6518c8d18aa090448a8be5080a38fc0078a4711fa37147168a431bda00340fd801900fe039403d82bf147a13cc6518c8d122a2f9420281fb001e000c6e28e2d1476290c6f681a1199a034c0328a151ac1006661f8bbd00d601946b088291195004e65180e5191a31545e68241122a28f4279801b00322e54010801280332f3400d882f00fe039403d82bf147a13cc6518c8d18aa090448a8be5080a38fc5218541001e291c6d88e2d1bda10a400c85e3199a0084575805d1ac220a43cb401981ca01ec15f8a3d09e6328c6468c55048224545f2807f080a10a400d882f1476291c2a5817502ce38fc0078a411b8a36c47168ded0032039403d82bf147a13cc6518c8d18aa090448a8be500fe10142148a3b0006291c2a58167001e29046e285a91b6201dc03c803708663584240845700c2130413f88010cd600745754019946201b452f801901ca01ec15f8a3d09e6328c6468c55048224545f2800f148e36c451d85cf0402018422b8d6100e219ac5758ccd013a0fcc51a4019806224ac6ec8ddb090210bc00f8085187e19ac00c8a3d148e021461f801f01ca13cc6518c55191a35840128a3b0006291c2a5827f06fa35840428a39001e29042d4801c804b009430882ef02de2ee2012c0e5147a13cc6518c55191a28d45db898f05dd006600c805c8043291c2ef85db179a039451e822d1946003c52085a918aa32341b5866b142a01a200ecccd004e06e4028851b08aa00fa00dc07f01ca01ec15f8a3d09e6328c6468c55048224545f284051c7e003c6d88a471c5a37b400681fb002605dc00e80e500f60afc51e84f31946323462a8241122a2f940078db1002605dc6ba84ff02ce29040018a471b8a28ec010832502ce039403d82bf147a13cc6518c8d18aa090448a8be5001e29046e2822d0b5236c400d86030b9a12046b0825f12562b1433580f28043035c06d892b129a1b0c11d84811ac2007c4008041002a30fc3358018803b035452f8a3100cd00665758ccd013a28d45db8bd0802b0394116800f148216a45238a3b034a14c454580a7052a1fc428d85b107220e3421b4013994603946468c55048224540018a3d09e628ec5558b95199a0684335400f948e38b403d8c551476) (ReplayFast.packedGroup 4 0x140058c8d00e606a45228a4300de28d40098025006a29046d885c5002a003c51f8a471486291401285c50026290404a853111fa215c30a80b3147900566ba83cb1ac228f415f840109e6097c2d28b6f1556173421c8ac5129a005c7164007800600145558b15011d000e003800b176e31541218003187e10240358a43148a004c6d88c8d110e003c6b08a3f199e12a40118908800f002c646807303520afc0028a3d09e62f942028bb718aa090c0018c3f081201ac2148a43148a004c6d88a351bda05ec06a838b00a5000e52280031486001c117801c800f291c6f68e2d148629140098db11482002c646807303520afc0028a3d09e62f9420280150106221c4808857004a35842e2843904be02c42e68d75001e2b146678aab129a001a00aca3f001f2914521800f0006006c00a83e68007000c239402580061262003c003000d008600180ca803f000c063401d80060efa00dc00304290066001834c802b000c016401380060fda008c0030065003e001802e801b000c0154009800629144098a43005e11cc025827b0d6100160058c8d194624545db8c550485000e522800f01ca28f4279807b057e328c6d88e2d00fe31546468ded001a28dc5e78241122a2f942028003000a07ec66680d302ee035451880111c5a37b4007807f01ca)) (q (ReplayFast.packedGroup 3 0x2dbc21c80211c5a0b7c0118541000e29046d884411c7e28ec62a8081048208946f680d3187e1c645de8909003d001e0098a42800b0014008800d1405001652280191485000e51d8a43148a004c6d8800b191a01cc0078ccf176e001461f84f5000e1e3c5b78429147e008c71f8ded00062f3c0378a35001226144c385e51c5a0fac1e58d6112121c6400f4009800628dc00a805f148e003c51f83090372002200ac005187e38b40058c8d00e6003c6678bb709ea001c3c78b6f085228fc0118e3f1bda000c5e78a3700de28d46ba807502de13fc6d88d61003e253400b812d18aa1812002c00f147e0b746678e3f1bda) (ReplayFast.packedGroup 1 0x291c0018a3d000a06dc51b80011202232a000ca45147a000c4148d610d3a00146678a3f0002323452381b7179a1b3c1a88a43057e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400040008848000004040000400000000000050044020000020000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400040008848000004040000400000000000050044020000020000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400040008848000004040000400000000000050044020000020000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 77, 86, 90, 100, 102, 154, 174, 182, 207, 210, 215, 219, 234, 250] 0x400040008848000004040000400000000000050044020000020000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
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
    exact (j8.mp hpred)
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
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 105 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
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
    exact (j10.mp hpred)
