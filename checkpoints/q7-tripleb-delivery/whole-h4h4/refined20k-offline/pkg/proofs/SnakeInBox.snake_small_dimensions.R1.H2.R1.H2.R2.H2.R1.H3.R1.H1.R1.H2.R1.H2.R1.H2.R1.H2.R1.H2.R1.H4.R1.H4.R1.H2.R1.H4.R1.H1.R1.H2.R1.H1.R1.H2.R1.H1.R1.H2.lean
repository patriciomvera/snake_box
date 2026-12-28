import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x165ec4586)) (leaf 0x1822844f821)) (.fork (leaf 0x19e1bc2f84f) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea35462855)) (.fork (leaf 0xda1ac3282d) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x37c3f8600bf1742b84f03e)) (.fork (leaf 0xfa1742a81d) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1021f43d875) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1e62dc598a3)) (.fork (leaf 0xee1642b847) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1de3446784f)) (.fork (leaf 0xea1b432845) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x340580a012223846010) (leaf 0x146685286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x153876)) (leaf 0x1d62ec5588b)) (.fork (leaf 0xe616c2a853) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x108a0f) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ce33c638c3)) (.fork (leaf 0xce19431823) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x15623445883) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f22e45b899)) (.fork (leaf 0x1b21e42c857) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e63ac71863)) (.fork (leaf 0xfe1dc2b837) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c234466851)) (.fork (leaf 0xf21a433865) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x110a1f)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1488e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 51 7 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 95 [96, 93, 87, 79, 127, 31] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1706d929e)) (leaf 0x1ce2dc538a3)) (.fork (leaf 0xe214427849) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1c23646b8d5)) (.fork (leaf 0xe21bc3382f) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ca334628c3)) (.fork (leaf 0xbe15c2781f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1da3ac728ad)) (.fork (leaf 0x2022043c841) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1d639c728e3)) (.fork (leaf 0x1ea1d432855) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xde1a433847) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x188f0a2ac)) (leaf 0x1e22c456891)) (.fork (leaf 0x1aa15429815) (leaf 0xba15426845))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xf61dc39833) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1da3446684d)) (.fork (leaf 0x1ca1b432863) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x19e27c4788b) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1b61ec2d853) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1de39c53867)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1b635c69893)) (.fork (leaf 0x1d61b43584b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x10314b) (leaf 0x87)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 54 7 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 61 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x14e8ec)) (leaf 0x16a2b4528a3)) (.fork (leaf 0x3383705e0a013c25046) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xda1942682d) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x18e31461883)) (.fork (leaf 0xc217c2b81f) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1021fc3b85f) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ea2f45a835)) (.fork (leaf 0xee15c29817) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x116a2b)) (.fork (leaf 0xea1cc2a835) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1de37c6784f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12789e))) (.fork (.fork (leaf 0x109145) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x15587a)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0xe615c29843) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x820c416811) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1021c428831) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1a232462889)) (.fork (leaf 0xd619c31843) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023c4778d1)) (.fork (leaf 0x19a2344580d) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x17e2ec5583b)) (.fork (leaf 0xf61742d84b) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1021e43a869) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b6354698c3)) (.fork (leaf 0xe21a432849) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023fc778bf)) (.fork (leaf 0x1be2844f88f) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(pinD h 60 0 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x176ee62a2)) (leaf 0x1d22e454889)) (.fork (leaf 0x2a0340380600a213826010) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f23646a8c9)) (.fork (leaf 0xde1ac2782f) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x10e1c5)) (.fork (leaf 0x1021842e859) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x18628c41803) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1722dc5a899)) (.fork (leaf 0xb215c2a819) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1e6394718a3)) (.fork (leaf 0xfe1dc39857) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1a233c64851)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1b22644a889) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x2b7)) (leaf 0x1762d459893)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1e61cc31833) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xda1a432825) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14224447889) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xfa1742d855) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1f23a4738c9)) (.fork (leaf 0xf61cc3585b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1d61ec3584b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x79072)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 56 6 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨(low h 40 [39, 38, 48, 56, 8, 104] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(start h 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x168eca592)) (leaf 0x1c62ac51883)) (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1322240c809))) (.fork (.fork (leaf 0xde0c41782b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe21b43282d) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x2023045f8b1)) (.fork (leaf 0xc217c2d857) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1021fc3d877) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0x1ae1642b817) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1be33c4f85f)) (.fork (leaf 0xfa1d439855) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1de33c6388f)) (.fork (leaf 0x1ca1d432825) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x16a2644a893) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x154878)) (leaf 0x17a2b44682d)) (.fork (leaf 0xb615c29843) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1021c437831) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1111c7)) (.fork (leaf 0xd619431823) (leaf 0x123816))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1101ef)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1822e45a899)) (.fork (leaf 0xf21642a849) (leaf 0x11a804))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ea39462865)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xe21a433849) (leaf 0x12a824))) (.fork (.fork (leaf 0xd613425843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 52 6 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 55] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1736df2a0)) (leaf 0x1d22a453889)) (.fork (leaf 0xe214427811) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1b235c6a859)) (.fork (leaf 0xde1ac3382f) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ca334648c5)) (.fork (leaf 0xfe17c2781f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1da3ac6686d)) (.fork (leaf 0x14622c41803) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf21dc39837) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1a233c66891)) (.fork (leaf 0xde19c31847) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x110197) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x18c7112ae)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1e61ec39863) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ca19431845) (leaf 0x12589a))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1e638c69873)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1f23a4738e5)) (.fork (leaf 0xfe1ec3983b) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e636c69893)) (.fork (leaf 0xf61ac3184b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x5702e)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 55 6 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 62 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x14f86e)) (leaf 0x1ca2d4548a5)) (.fork (leaf 0xe21442784d) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1be35c4b857)) (.fork (leaf 0xe21bc35867) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xfe17c2d84f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1e23b4758cd)) (.fork (leaf 0x2022043f871) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x1ae15c23817) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x2023846f8a1)) (.fork (leaf 0xfa1d432855) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1f23dc798b7)) (.fork (leaf 0x16e27c4c897) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x185703604)) (leaf 0x1e22c4568a9)) (.fork (leaf 0x2a43483905a0a814c21012) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf61d439863) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ba344668c5)) (.fork (leaf 0x1c61cc33863) (leaf 0x124818))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x10f18d) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1b617c2d84b) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ee3bc738c7)) (.fork (leaf 0xfa1ec3986b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0x12b826))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023c460881)) (.fork (leaf 0x17e27c4d81f) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(prev h 60 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(low h 41 [42, 45, 33, 57, 9, 105] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x152874)) (leaf 0x1762b45588b)) (.fork (leaf 0xe615c2a853) (leaf 0x15a29416825))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ae33c648c7)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x122814))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x19226444809) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1822e45b899)) (.fork (leaf 0x1b21842c857) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e639c718c3)) (.fork (leaf 0x1ee1dc39867) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c2344668c9)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023e47b8b9)) (.fork (leaf 0x17627c4d893) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x2bf)) (leaf 0x1e62d459893)) (.fork (leaf 0xbe1642b847) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1de37c688cf)) (.fork (leaf 0x1ca1d434865) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16224446889) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1ba1742d81d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1d239454869)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ba35462895)) (.fork (leaf 0xe21b435865) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x640a813024043084)) (.fork (leaf 0x14227c4c821) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(start h 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1686c929a)) (leaf 0x1c629c51883)) (.fork (leaf 0x19e1bc2780f) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xda1ac2682d) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x118a2f)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1021f43d85d) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1ae1642b847) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf21d439855) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1be33c6388f)) (.fork (leaf 0xda19422825) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1a626c49883) (leaf 0x144858)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17def42a6)) (leaf 0x1da2c4568ab)) (.fork (leaf 0xe615429843) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1be36c6985b)) (.fork (leaf 0x1021c437869) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ce35c678c7)) (.fork (leaf 0xe61ac32863) (leaf 0xd259d338))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x15623c45883) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f22e45b839)) (.fork (leaf 0xc21642a849) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ca38c62865)) (.fork (leaf 0x1ee1dc33857) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1e234466851)) (.fork (leaf 0xd219c32829) (leaf 0xeadce252))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023f4768dd)) (.fork (leaf 0x1b627c4d81b) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 52 5 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 31] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(conC h 11 (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 58 6 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1508f0)) (leaf 0x1622a453889)) (.fork (leaf 0xc214427811) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1bc35867) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1ca354628c3)) (.fork (leaf 0xfe17c2b81f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x20220438841) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ce394718c3)) (.fork (leaf 0xf21dc39867) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c2344678cd)) (.fork (leaf 0xee1a433827) (leaf 0x128820))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16e27c4b817) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1578fe)) (leaf 0x1e22c456831)) (.fork (leaf 0x1aa1742c855) (leaf 0xea1942a845))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1e61dc39853) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ba3346288d)) (.fork (leaf 0x1ca1d432863) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ee3cc69873)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ee39c63867)) (.fork (leaf 0xfe1ec3986b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1e635c69893)) (.fork (leaf 0x1d61bc35863) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x4f01e)) (.fork (leaf 0x1be27c4781f) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x16c6d129c)) (leaf 0x1ca2d4528a3)) (.fork (leaf 0xa213c26849) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1c631461883)) (.fork (leaf 0xfe17c2d857) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1ae15c29817) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x2023846f8dd)) (.fork (leaf 0xf21d432835) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1de33c4784f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x13e2644b893) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x184f022aa)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0xe616c29843) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xf61dc3a873) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1b234464889)) (.fork (leaf 0xe619c31843) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023c4748d1)) (.fork (leaf 0x19a2b44680d) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1762cc5583b)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1de39c71867)) (.fork (leaf 0x1021e42c839) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b635469893)) (.fork (leaf 0xf21a432849) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023fc60881)) (.fork (leaf 0x13e26c4b81f) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 53 6 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 60 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1776e72a2)) (leaf 0x1762b4558a3)) (.fork (leaf 0xb615c2a853) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f23646a859)) (.fork (leaf 0xfe1bc3382f) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x19e324638c3)) (.fork (leaf 0x1021842c821) (leaf 0xced96242))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x15224444809) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1722dc5a839)) (.fork (leaf 0xc21642b849) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1d639c718c3)) (.fork (leaf 0xee1cc33857) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e234467891)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1b22e44c889) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x2bb)) (leaf 0x1762d459833)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1de344678c7)) (.fork (leaf 0xea1a432845) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1a224447889) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1822fc5b89f)) (.fork (leaf 0xba16c2681d) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1f23a473869)) (.fork (leaf 0xf61cc2d83b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b235462895)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x610a212422843084)) (.fork (leaf 0x1822844f899) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 56 7 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(start h 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1696cb594)) (leaf 0x15a2a4528a3)) (.fork (leaf 0x3383705009e1282300e) (leaf 0x19222424809))) (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1b43284d) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x2023045e8a1)) (.fork (leaf 0xc217c2d81f) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ea2e45a895)) (.fork (leaf 0x1ae17c2b853) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1101df)) (.fork (leaf 0xea1cc32835) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x19e31c4784f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1816fb2a8)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0xb615c29813) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x820c416829) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1021c434851) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x19231c62889)) (.fork (leaf 0xe619431823) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023c4778ed)) (.fork (leaf 0x19a2444688b) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x1b617c2e85b) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1d239c718a7)) (.fork (leaf 0x1021e43b859) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21a433849) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023fc7b8df)) (.fork (leaf 0x10f19b) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 52 7 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 59 6 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x151872)) (leaf 0x1722a452889)) (.fork (leaf 0x1a214427811) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f23646b899)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1aa33462845)) (.fork (leaf 0x1021842f859) (leaf 0x121892))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x14624c41803) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1822e45b8b5)) (.fork (leaf 0xb215c2a849) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1d6394718a3)) (.fork (leaf 0xf21dc2b837) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c2344678c9)) (.fork (leaf 0x1ce1dc37867) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1b22644b889) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x2b3)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1e61ec39833) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xea1b434865) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x11718f) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3783f0600bd1742d04e03c)) (.fork (leaf 0xc21742d81d) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1d239c728a9)) (.fork (leaf 0xfe1ec3583b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ba35469855)) (.fork (leaf 0x1d61ac3184b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x6704e)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(start h 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 94 [93, 96, 90, 78, 126, 30] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x16f6d729e)) (leaf 0x16e2a4538a3)) (.fork (leaf 0x1a21442784d) (leaf 0xba1540e815))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ae31c4b857)) (.fork (leaf 0xe21bc3582f) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1aa324628c3)) (.fork (leaf 0xfe17c2d81f) (leaf 0x120810))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x2022043e871) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ee2dc53837)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x2023846c8d1)) (.fork (leaf 0xfa1d42a835) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xd219c31827) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16e27c4b893) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1568fc)) (leaf 0x1822c456891)) (.fork (leaf 0xba15429845) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1e61d439863) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1da374688cd)) (.fork (leaf 0xea1b432863) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x19e2444788b) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1822f45d8b5)) (.fork (leaf 0xf616c2984b) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1de39c638a7)) (.fork (leaf 0xfa1ec3983b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1b635c698c3)) (.fork (leaf 0xf61b43584b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x85)) (.fork (leaf 0x13e25c4781f) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 54 5 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17a6ed2a4)) (leaf 0x1d62b45588b)) (.fork (leaf 0x1a615c2a853) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1ba36c6989b)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe619c32863) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x11e23445883) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1b21642b849) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e63ac718c3)) (.fork (leaf 0xfe1dc33857) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1a233464851)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1298a2))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17627c4d88b) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1762dc59893)) (.fork (leaf 0xbe1642b817) (leaf 0xd219c32863))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1be36c6789f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1be3446784f)) (.fork (leaf 0x1ca1a432845) (leaf 0x12681c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1a228448889) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xfa1742a84d) (leaf 0x11e80c))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1da3ac718ab)) (.fork (leaf 0x10817b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3746a855)) (.fork (leaf 0xfa1b435865) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1c22844f891) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 57 6 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x14d86a)) (leaf 0x1c22844f821)) (.fork (leaf 0x19e17c2780f) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x620bc15827) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfa1b43582d) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x10d1bf)) (.fork (leaf 0x1ba1742a81d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1021f43d86d) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e62dc59893)) (.fork (leaf 0xb215c23817) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1be35c6789f)) (.fork (leaf 0xf21d439865) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1de37c678c7)) (.fork (leaf 0x1ca1d436865) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16626c49883) (leaf 0x146685508)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1538f6)) (leaf 0x1622b45588d)) (.fork (leaf 0xb615429813) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1be36c6989b)) (.fork (leaf 0x1021c43786d) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1c619c32863) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1de39c6786f)) (.fork (leaf 0x13623c45883) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1722dc4c839)) (.fork (leaf 0x1b21642b819) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1da39471865)) (.fork (leaf 0xee19c2b837) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e234466891)) (.fork (leaf 0xd219c32849) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023f47a8dd)) (.fork (leaf 0x17627c4d81b) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 52 0 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 19] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(bitC h 30 1 0 (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x150870)) (leaf 0x15229c52889)) (.fork (leaf 0x1a214427849) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xe21bc2782f) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x19a31461845)) (.fork (leaf 0x1be17c2b84f) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x20220438861) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ea1d432835) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1a233c668c9)) (.fork (leaf 0xde1a433827) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x15787e)) (leaf 0x1622b448831)) (.fork (leaf 0xba1642a845) (leaf 0xda19426845))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1e61ec3b873) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1da374668c5)) (.fork (leaf 0xea19431825) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ee3cc71873)) (.fork (leaf 0x19e27c4780f) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xf616c2581b) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee39c638a7)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d61b43582b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x4e01c)) (.fork (leaf 0x17e27c4781f) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x16bed029c)) (leaf 0x1ca2b4528a3)) (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xda1341680d))) (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1be3646b897)) (.fork (leaf 0xfa1b42682d) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1a631461883)) (.fork (leaf 0xbe16c2b84f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1021fc3b83f) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ea2d452835)) (.fork (leaf 0x1ae1dc2b853) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1181df)) (.fork (leaf 0xf21d432855) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1be33c4784f)) (.fork (leaf 0x390360680ca18822024) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1558fa)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0xe615c29813) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1b232462889)) (.fork (leaf 0xd619c31823) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023c4768d1)) (.fork (leaf 0x19a2b44888d) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1b61742d84b) (leaf 0xb6565234))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee3a473867)) (.fork (leaf 0x1021e434839) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xe21a432829) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 53 5 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x176ee65ca)) (leaf 0x3a05c0b015229852028)) (.fork (leaf 0x104151) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1b235464859)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x10f1c5)) (.fork (leaf 0x1021842c851) (leaf 0xce595242))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1da3345686d)) (.fork (leaf 0x13224444809) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1b21642b855) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1e63ac738e3)) (.fork (leaf 0xfe1dc39837) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c234467891)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1722844c889) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x2b9)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1c237c6789f)) (.fork (leaf 0x1e61cc29833) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1be344678c7)) (.fork (leaf 0x1ca1b434865) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16224447889) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1822fc5d89f)) (.fork (leaf 0xba16c2a81d) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1f23a4738a9)) (.fork (leaf 0xf61cc3583b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1d61ec3582b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x2102202402803004)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(prev h 56 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(bitC h 39 0 1 (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(start h 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1696cb29a)) (leaf 0x388590aa14c29051822)) (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x15222414809))) (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xe21b42682d) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x2023045e8b9)) (.fork (leaf 0xc217c2d84f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1021fc3d86f) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xbe15c29847) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xea1cc32855) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1de33c6384f)) (.fork (leaf 0x1ca19422825) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1aa2644a893) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1548f8)) (leaf 0x1da2b44682d)) (.fork (leaf 0xe616c2b853) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1021c436869) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1151c7)) (.fork (leaf 0xe619431843) (leaf 0x123896))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1161ef)) (.fork (leaf 0x15a2444688b) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x17a2ec5583b)) (.fork (leaf 0xf21642a819) (leaf 0xb4561234))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021e43b869) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21a433829) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x3342e84f09c1362484501a) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 52 7 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 93, 13] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x173ee02a0)) (leaf 0x1622a452889)) (.fork (leaf 0x1a21c42884f) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1c23646b899)) (.fork (leaf 0x1de1bc35867) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ca354668c5)) (.fork (leaf 0x10aa13) (leaf 0x121812))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1e23b4668ad)) (.fork (leaf 0x18622c41803) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xc21642b855) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1d6394718c3)) (.fork (leaf 0xf21dc33857) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1a233c66851)) (.fork (leaf 0x1ce19c31847) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1722644b889) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x18ff1862e)) (leaf 0x16e2d459893)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ba3546685d)) (.fork (leaf 0x1e61ec39853) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1ca19431825) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x11018f) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1d239c728c9)) (.fork (leaf 0xfe1ec3585b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e636c69853)) (.fork (leaf 0x1d61ec35863) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x5b036)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 55 7 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(prev h 63 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x14f8ee)) (leaf 0x1ca2d4568a5)) (.fork (leaf 0xa213c26811) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1ee35c63857)) (.fork (leaf 0xe21bc3584f) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x19a324628c3)) (.fork (leaf 0xbe16c2781f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1e23b4758ad)) (.fork (leaf 0x2022043e879) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ee2dc53897)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x2023846e8a1)) (.fork (leaf 0xfa1d432835) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xde1a433863) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x15687c)) (leaf 0x1622b454831)) (.fork (leaf 0x109153) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1e61ec3a873) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1da344668c5)) (.fork (leaf 0xe61ac31843) (leaf 0x124898))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee3d479873)) (.fork (leaf 0x13e2444788b) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xb8569236))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ee3bc73867)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e635469893)) (.fork (leaf 0x1d61b435863) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x5)) (.fork (leaf 0x1be27c4b88f) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(bitC h 40 0 4 (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1528f4)) (leaf 0x1d62ec568ab)) (.fork (leaf 0xae15429813) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1101d9)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ce33c648c7)) (.fork (leaf 0xd619c32863) (leaf 0x122894))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1922a444809) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1822e45b839)) (.fork (leaf 0xf21642b849) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e639c718a3)) (.fork (leaf 0xee1cc2b837) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e2344668c9)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x129822))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023e4748d9)) (.fork (leaf 0x1b627c4d893) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x63e)) (leaf 0x1762dc598a3)) (.fork (leaf 0xee17c2c857) (leaf 0x20238440861))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1be3446788f)) (.fork (leaf 0xd219422825) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1a224446889) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xc21742a81d) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1de3b4758ab)) (.fork (leaf 0x104a07) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3746a895)) (.fork (leaf 0xe21b43582d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822844f891) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(finish h)⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x168eca29a)) (leaf 0x1662ac51883)) (.fork (leaf 0x3383705e09e1282300e) (leaf 0x12222408809))) (.fork (.fork (leaf 0x620bc1580f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xe21b43284d) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x2023045f8bd)) (.fork (leaf 0x10915d) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1d638c5586b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e62ec59893)) (.fork (leaf 0xee1642b817) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fe37c6789f)) (.fork (leaf 0xfa1d439865) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1be33c6384f)) (.fork (leaf 0x1ca1b432845) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17e6f52a6)) (leaf 0x15a2ac4682d)) (.fork (leaf 0xe615429813) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1021c437851) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0xd619431843) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x10d1ef)) (.fork (leaf 0x15626c45883) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1822e45a8a9)) (.fork (leaf 0xc21642a819) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea3b472865)) (.fork (leaf 0x1ee1dc33837) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1a233448851)) (.fork (leaf 0x1d21a433865) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 52 6 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 7] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(bitC h 45 0 4 (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 58 7 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x172ede2a0)) (leaf 0x1722a453889)) (.fork (leaf 0x1a21842884f) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1b235c6a899)) (.fork (leaf 0xde1ac3384f) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1aa334648c5)) (.fork (leaf 0x1be17c2b81f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x12622c41803) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ce394718a3)) (.fork (leaf 0xf21dc39857) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e2344678cd)) (.fork (leaf 0xee1bc33863) (leaf 0x1288a0))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x18bf102ae)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xb215422815) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1e61dc39833) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xca18c22825) (leaf 0x12581a))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1e638c698b3)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1b616c2581b) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1e23a4738e5)) (.fork (leaf 0xfe1ec3985b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e636c698c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0x12c828))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x5602c)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14b8e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 55 5 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 62 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x16ced229c)) (leaf 0x16a2b4548a5)) (.fork (leaf 0xc21442784d) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1ee37c6b857)) (.fork (leaf 0x10a16d) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c634c61883)) (.fork (leaf 0xbe16c2b81f) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e23b4758e5)) (.fork (leaf 0x2022043f879) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0x1ae17c2b847) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x2023846f8d1)) (.fork (leaf 0xf21d42a835) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16e2644b893) (leaf 0x14585a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1857032aa)) (leaf 0x1822c4568a9)) (.fork (leaf 0xe616c29813) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1e61dc3a873) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1d234464889)) (.fork (leaf 0xe619c31823) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1b617c2d853) (leaf 0x11b806))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ce38c63867)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b635469853)) (.fork (leaf 0xf21a432829) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023f460881)) (.fork (leaf 0x17e27c4d88f) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 53 7 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 60 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1776e75cc)) (leaf 0x1d62b4558a3)) (.fork (leaf 0xae15429843) (leaf 0xda19416825))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1b23544c859)) (.fork (leaf 0xde19c2782f) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ce324638c3)) (.fork (leaf 0x10218428821) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x15226444809) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1822e45b8a9)) (.fork (leaf 0xc21642b819) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1d639c718a3)) (.fork (leaf 0xee1cc33837) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1a233c48851)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xb214424809) (leaf 0x112a23)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x2bd)) (leaf 0x1e62d4598a3)) (.fork (leaf 0xb215c29817) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1a233c6384f)) (.fork (leaf 0xea1a432825) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f23d4798d5)) (.fork (leaf 0x14224446889) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xfa1742d81d) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1d239464869)) (.fork (leaf 0xf61ac2d83b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x2402803004003004)) (.fork (leaf 0x1c22844f899) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 56 7 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(start h 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x14e86c)) (leaf 0x1ca2a4528a3)) (.fork (leaf 0x3382f05009e1282300e) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0xde0c417827) (leaf 0x1be3646b8c7)) (.fork (leaf 0xfa1b43282d) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xc217c2b84f) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1021fc3d83f) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ea2e45a835)) (.fork (leaf 0xae14c23817) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1121df)) (.fork (leaf 0x1ea1d439865) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1de37c6788f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12781e))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16a25449815) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x181efc2a8)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0x1a616c2b853) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1021c434831) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1a232463889)) (.fork (leaf 0xe61ac33863) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023c4778e9)) (.fork (leaf 0x19a2b44688b) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1b61742d853) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1021e43b839) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ae35469893)) (.fork (leaf 0xf21a433829) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023fc778df)) (.fork (leaf 0x14227c4d897) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(bitC h 46 1 2 (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 59 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1518f2)) (leaf 0x1722c454889)) (.fork (leaf 0xc214426849) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1c23646a899)) (.fork (leaf 0xfe1bc3582f) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x1021842f851) (leaf 0xcd593242))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1da394668ad)) (.fork (leaf 0x18624c41803) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xf21642b855) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1e6394718c3)) (.fork (leaf 0xfe1dc39867) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e2344678c9)) (.fork (leaf 0x1ce1dc33827) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1722644a889) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x2b5)) (leaf 0x1762d4598a3)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1e61cc31853) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xda1a432845) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x12223c46889) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x10e1bd)) (.fork (leaf 0xba16c2a84d) (leaf 0x11d80a))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1e23a4738c9)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1aa34c62855)) (.fork (leaf 0x1d61ac3182b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x6a054)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(start h 2 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(bitC h 29 1 0 (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x16fed829e)) (leaf 0x1ce2dc548a7)) (.fork (leaf 0xc214427849) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe21bc3384f) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1aa334628c3)) (.fork (leaf 0xfe17c2b84f) (leaf 0x120890))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1da3ac728cd)) (.fork (leaf 0x2022043c871) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xea1942a835) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xee1bc34867) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1887092ac)) (leaf 0x1822c456831)) (.fork (leaf 0x1aa1742a853) (leaf 0x20230440841))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e61d439853) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ba3446688d)) (.fork (leaf 0xda19431845) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x19e27c4888f) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1b616c2984b) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1de39c63867)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1d61ec3686b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x2943283505a09c13025842) (leaf 0x7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 54 6 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 7] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(inc h 61 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 53, 101] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17aeee2a4)) (leaf 0x1d62ec558a3)) (.fork (leaf 0xb615429843) (leaf 0xde19c17827))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ba36c6985b)) (.fork (leaf 0x10716f) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ae33c638c3)) (.fork (leaf 0xce19431843) (leaf 0xd159b244))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x13623445883) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1722dc54839)) (.fork (leaf 0xf21642b819) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e63ac718a3)) (.fork (leaf 0xfe1dc33837) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c234466891)) (.fork (leaf 0xe21a433865) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x10ea1b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x1ae17c2c857) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1de3446788f)) (.fork (leaf 0x1ca1a432825) (leaf 0x12689c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1a22c448889) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xba1542681d) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1da3ac5586b)) (.fork (leaf 0x10a17b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea35462895)) (.fork (leaf 0xda1ac3284d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x11620c05803)) (.fork (leaf 0x14227c48821) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 57 7 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x106e4bf8968883311bc6328470882f3fd42e38ff6881f40e4350903a880b28b45fe4251a0920944825440397d208bc61f83908803221c442821887e327941f843ff97462ff21fec883110208621f8c9e3043108be1178be887d729f452743e9934a269c5fe43e7972e2e845fe43e18b2631942ca43df8b6e31ac2dc43cb93be29d452a43bb93ce08621dcc40f17d90ede43f8bf0876b0d4c18e43b3878a0efc10743b18b1e165c05c85c304410ebe0d085b0875b2f8c194808d02250eae12a831c875312c42568220872308a45f4438f96fe2cc45e4437b933232ac4ce437797c6026c194811286eb2ae455d821886e726a44d1823c86e3297c52c8bfc86df051c0a4822086db13d45f14369888610fc107436797c613fc1b2c08f021d0a564e4829486c7105420d822086bf41ac83d427f84fe3b7a1aec27f1db90d3e13f8eda868f09fc76c433b84fe3b5a097c12f1be50cd60978df0865f04bc6f7432b825e37b2192c12f1bd509861308de4864309846f1430384c2378217ec2611bbd0bd61308ddc84cb09946e342ef84ca3712176c2651b850bae1328dc085b309946df42cd8506358a163c2831ac10b161418d5e85870a0c6ae42bd84e2350213bc2771a610ad613b8d2e84fb09f4691428784fa3482136cd13050e09b468242b3850e3402158cbdd0ead0abe5f280b3055b148409c429f93be0a5653a8a4a85231f0446d404597c60114087428f889a083a146cbed0c4e0a2e1d28406810302041074285827a2f9213fced300023b5213ac22517d109ce5f28bed009e103c033813c84df2f9409c802f027d099e55e8abf043102de3d280b717d509966dd82451b7909866ec8ddb0347068c5f4425b9b9230e46e541d79bea37dc0b9c1d717d104be6f3824b1bd1047e6c7811f1b21002e0058da11b1e36440b9800b05020a0c6d0812f1aa6358c6ba800b1b4635fc6c441739ace30bc6b4412f9b22363c6a48c251a95002e145812f050635941408d5704fe351c13b8d3702e60984132826704de096c005907920ee331a005c00b19a9096e12d8ce284df09cc676426784de33ea132c2671a1509861308d1a82e709d4694412f85060a04138827704fa35e46bd8d671ad2358c6a98d551a92352c6a18d311a4604bc13682651a06341467f8cf302e633c2097cd131a1a343c0978284851735fc6c64287850e33bc11f8cf0850f099467942858fa62f92141cd59048e356a140c27104fe3512138c281050609c413682651a2a345c6878d031a0a33fc679817119e10a0e13e8d24850309dc699427f84fe09f413a8d2684ff09dc69a427d9a3a000c68f42779a56090c696427584c209c468c426184ce0984684426784de099c67c426f84e609bc675427384e609d483b9075198909d60058cd284e7096c670427184c209b4683426184ce098467b426784de099c674426f84de09c483a9073198509c60058cd084df096c66f426d84c2099467a426184ce0984673426784ce09b48399071198109b60058cce84cf096c66e426584c23394132826720de41b465e42678016332a132c25b19b10986130826520e241bc65f426580163332130ccdb04b72f7c66b400b97b63322004c0091912002a129c009190e002a128c009190a002a127c0091906002a126c00918f6002a003c00918be002a002c005181a001a125c0051816001a123c0051812001a001c005180e001a000c001180a000a122c0011806000a121c0011802000a11fc00117fe000a11ecbe117ba2fe2110cbdf17b62fda10ccbdd17c22fd2107cbdb17be2fca106c00b17b20022105c00b17ae0022103c00b17aa0022102cbd1001507be5e7800a83d72f0c00541e996a6002a0efcb51001506de54b800a836b255400341b392a2001a0d8c90b001506be4138006835b202400141ab900e000a0d4c7b3000d069e3d78006834b1e0c00141918ef6001a0bfc777000d05ee3ba800682f31d1c00141778e8a000a0bac743000505ce39f800282e31cf4001416f800e1cec002416d800e1ce4002416b800e1cdc0024169800e1cd40024157800e1ccc002415580061cbc000415380061cb4000413780061cac000413580061ca400041338e160022095c6d5001104a63688008824b1b3c00441238d960022090c6490011047632280088217190c00441098a620022083c3bb0009040e1db800482030ed400240ff8766001207ec3b1000903e61d7800481ef0eb400240f387560012074c3a90009032e1bb800081930dd400040c786de0002062c36d0001030e1b3800881830d8c00440bf836e001205ec1b5000902ee0d98004817306c400240a3835e0012050c1ad0009027e0d48004810b069c0024083834a0012040c179000101fe065800480fb0324002407b818e001203cc0c3000901de060800480e702fc0024071817a0012037c0bb000901b605c800480d701fc000406980e60012033c07100090196037800480c701b4002406180d60012029c0690009012e033800480630194002402f80c60012016c061000900ae0188000805300b4000402780520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xcac17e82eb1b9d0ace0eb8dfa850f0b0c2978537056a0a1c1598554886310c42938be486a31a8c34f835082fb09140e8819b02f9190e193818d054518ee121878b0f0d18ce121808d010d18b65938b0c8a530004294462b848a15040c1817c8c4b090c06780ad010d138e12184e28c471714247437980020e0429f83788c3f090c047843b010d186e12281cf033a05f21d5c329075518662518c6b094908960728243015e10ec12f82248c2f01bc03e84a08c2b129c61184a08c27293464b8a548c1b0c5462383188373092c2e28197046606240dc460b83f230d40fd40b7816e0502066c2470199181e4538bea8c0b228c5f54603914a2faa235c46b17dd17ee4cb8bec8beb094c383411382262f8a2f9ca0917dd17be5028bee8bdb00041bc45e5940e2fba1bdc37b17d9175e4cf8bec8b9b26645f64539848a05f2234c46917dd11b62368bee88df11bc5f7447388e62fba126c24d0a7111c62388bee8b93090c043410d821a2f8a08bc11717c5043e0878be2822304445f14115822a2f8a019c23f006508ae1158be8877b00141de424f849606e2113c24f0ca501d61138be88007000c03a42bb85762faa1b5c00706d50b061608bea881310245f645c784a62f22208c41117d9101e2038bec801300245e945bd96de2fc209dc13b17c904e609c8be48b5f1fb45f245ad84861e1a2d5c7f117c916a63f38be48b4b1fbc5f2457d8fd62f92176c0090e2909f62e485cd17f5035e17680d71b5e36c46d38da51afe2f8c0a78be51b1e36546c1827d058b359c3e28d6881af0b146c7857d17c635fc6c1827d1ace035c6b443d387a60f6410745a38d860684130459d81d6039c107419597d20654119822e8b372f941ad80550271162e21a83a908e915262a4820e8b1300243768714827f04fc5f245558aaa3442162c2c51b31103e207903e8aff103c81e457d858a366a29bc5371a7914be2978d4c8af32fac059835b05710a961508c3b054910767a1841d1e8915de73e88b51cfd15ce7c28a291f0d15ae73e88bb1cfd15a613782208acf3ae41418eb68acb3a2c7468e7d1cfe39c462d8e688ac73d0c4d58f448ac3227c5f5455f97c6043c614810c86db06842dc404586da2f8c07080448ab72fac16082b90b7201c4264405d80ba1d8c5f2455989e6140c1dd8a4c8a470dcc291823c845b08b45f4455796fe2de45fe44fd8f1a1e3c5f78be309e6043a1ffcbf107fe2ff45bc8b6e895f0e2c34f858e89570e1c2e18592881b2f8c08b8c1102250d6636182b886a32dbc4e68bee858f1d3c4b342bd906e20f410c428386a20d645f588ff17c90a06196831484e310345f64265907e210410c42618c6e13f212dc23f0e91050e2e083e0825f2f941428c230285047e25784ab17f5046e7a1842d1e8903d65278cad1495002e12d8557025e098413b8dd704ca0b1c15e800b04e20a041418db71b4a36e46b38d7f0236359c6d28d3901ea2f8a08dcd411aaa047c6b48d671b4e36946a48d4b02361f3c5f2411f9ac635446b08d771b12047c6ce42bd857a35c46bf8d86858f35fc1638d891b3e002c6dc455783ae380212dce151c26155c12d8e048aaf09dc6e98321066a0bbe0eb8dfe84ef0bbc2ab82c51b3e09dc1638d8a8aaf36d41628d991b1e36446d98da718663692162c2771afe361a13ec26d1ad909de13682bd1ae509b616285570ab209dc13e855504d9156629b8d3e8aaf14bc6a745558aae15545f28d0d0ec6343a2abcbed17d2343c02f8d0c8aab343402e8d0e8a9f3b140038ec68a9b3bfc0028f008a97152c5f28fb50a4e3eca2a5cfb308623ed22a2d00f16524042207c40f17e114f682d825320b90b36831800920c90b1e15e8d77059a14bc1408d52857b0b1c29e8537057914f62978d508a6f34e45f1809d1a7514d677983a71de10ae615c8bea8a67065c119822c8a632fa411b804d07210ba673e82e91cfd14be6a480b51a9508a679e8f4f1ea23d0c7a28f3718e23cb2112c091010d02165f48225010a08a2296c54707061662294c39f07a60de2291c92712dd147e5348a6717f9146645888af06e512a600083c707020de2168c2d505a22fea15fcbeb0d8612a45f582bf01560882254cbeb033212a2147c449051d143e5f88ab28a17127407b84a289fb0e942d844f984ae096410744f1830e08cc0fe44e384b2021a02ec05d17d1137630085470b1d135e29f84cb8b2213262e185c50441131e06c80dd041d13165f6840d0822305c2188be4897726f44e3823c896b2fbc5038ca7141112ce04f80bf0b6d12a616482c0857f0ae415f809f05970b2c11044998136043a24bca33146e08f2247c18907c1122e2e281890b2512262e281890b29121e1ce85c3090b16ec61f85b4890329bc53d8bfc88ff27a43e38a4a877727a41dd447d93ce2932207d0392076103c5c38bee88ef22f445b8bfc88cf30f4115446591822ff201ac03517c5102e2058bec88c738c472344619cfa0b3c73f445794fa295a22acc8d0fe105060a08be487ff2e641ff445397d208bc61f839088a32f941a981428897408c1279024888f315418a44459f0a12cc7c3413d82862f9205bcbe5184204f205ac0b5016e2f92221cf611ee111067df824d1f8110ce822843288732f941a9813c84a30944827443384a2413220cc41917dd10c6544852317d90c4e18b8c510625)) (q (ReplayFast.packedGroup 6 0x9b23b8c043021d0d7e1e683c70e5d0a1e1af8043050d1dbe7908f368edb38ac42d8e2c8ed706f43b140538226043c30b805304411da60898053021d1d9e5f780950962106211dce2b047638b23b2cf8509863e1a3b1c2210d4a00f436d475f8b6a31a42dc475d841e031c2c74757812613223aacb290e711d3604982dd05491d2e36285bc8e93394c72d4747806e1b6a3a2c18d05391d0e4d486f28e8305245f2473f86de050239ecc6b0b6d1cee73e88c31cfd125e7c284971f0d1ce60c685948e6f180c0d785608e6b0e8c2d847338c722fa2398c3d707a2083a135c26904d6083a397c25d04be083a396c0a701991cae19681bd062d1c1e7f384170cf63fb47fd87068e533b841c68ee28e4f0e0c10747259f4e1a347d447239dc224b477147058b821c12390c23d0a46249c38fcc8b12d91c7601e82208e370dbc0a2415d9b4e36940ae816304411c661d184848e2b1c545f242ed86aa18d417647178c422fea38ac35302711c4e7be8f8e811302242e447119f1e3e7a387c0590d75175e5f68373047a24e42eb470d83461582385c3530f462f92384d0190c72406a383c64d0a96094432782ef08660cd2382c5bf17f51c0e458823c8e030d545fd46fb9cb639c2379c7530de51bd659389688de72c9c378c969194a25aa375c5bf0c4216e2374c74d04b506464b3819112dd1b9e3cf85ac8af32fac36181a10af11b9606d80df041d002659f800883d32af4133826504b5077e0ef81e916191b765f1803d02c6044236dc1f9186e07fa341cbef071212b4239416786e622f4341416582ce05945fd46d9838e083a36bc34b063d1b563a7825a8da7150429f820e8da300dc24c46cf95822fc2271c44d01b6138a366c8e11076236a350c6a10b79119e5f48467072115262a3854889332f8c19c84988d972fbc35686a5012a1062364c03d09911afe0c68611071612bc63e858c86ff0dfc2f646bb806e037c0df80328d730e8c2f646b7831207f235ac4190d5a07f2359c8f717d51ac65f18339011a043a357c3830bd91ab611982370751066e0cd85388d5318440c681f5188607da353c1ff0d4b08cc11b82208d3b026c23544e381620234271469797e22aa2348c03903b200ca347c7b90b591a362818a6b17dd1a2e1ed83dd041d1a265f1804314ca2974087868781362fba342caaf15620862341c3e9116e0dca340cf8f1f2211147bc8f631ed1025e04b82e705350e3e2e086ab0b75094e531825311d60e3a33fcbe3022e30740884193844213240c985b68c972f8c0ae8649812a044a323cf671ef519167b38f768c833d1c7ad463f9e3a3cca2a7cf1d1e7115362a7854c8acf3a0c74b45559d063a72295c52b1cd9151672b8e6c8a7b395c7394325864a391a0ebc1d71c4514de7048e228a6b075c70e433b9c123872181c2c30ace3cd2161c53505860c0c19d8ee88a6b14d478f42c38a6e0b0c3258eae8a6f14dc3248e988a6f14dc3238e848a6f14ac3228e6e8a5714ac2aa8e588a570c942a28e48864b0bd41928e3285eb075c17a8e1e83af0b640eb8e0a810f090c06c808f04d6021a283cbc11475116e2958506889714ac22d42b38c8218fa136c26d1b2a0acc29e8dac85b309b416c85371b2d103e225840e8ca3112c328464d8c9a194233ecff31ffd19ee7f88ffe8cf33f547f246779faa3f8a33acfa306b919ce7c18f948ce33e047ca466f9f063e4a336cf811f2519ae7b08f728cd33cfc7a946679e823d4a332cf411ea9198e1a38f2884ff3a8c13f46619d4a09fa32fce7b1d1d197673c8e8e8cb739ec74846599c9e398a32bce511cc9002e0058e3e8cab002c71e426d8caa09b46b746559ad63612166d05305990cd682882cc8643414c82b42efa0a2415a06bc0d71c4d0ad606b8e248017035c0058e2884ef0ad470640d78caa0bbc19a832101ae09dc6ea4655856a3842329c2b51c1d0b3682a82cc84a3411c128440fa06e103a328d035081d15fe819857e8c9f40c42bf444ba01a112a326d00b089514be804852e8a97401c2974527a00a149a1aecfb106b90d3e7d7834e88833eb4220854b1f7111062208fc48acf14d478d43479dde0d1a197ceed065d0cae775832a8a9b3b9c18145358676159c2a68ee50a6a3bd22a6c54d1e05159e7868f0e84ff3ad413f42fd9d660bf2175ceb105d5153e75682c28677192c19d854f1d56159c75d454f8a9e3b22325ce950c933a04323ce6b0c8b39542aace450a8b38bc192ce1b05eb075c70342d99b560aca0ebc53d03ae0c9417a8dcd1b520b620ebc1d71bf114f66c985379ad63602143ccff050d0d7e67e8286859b0d7c166853d20c10b36166906886bf0d7c29b853d20bd14de16690668897112c8108545202d112e225902a8a5f14bc80f8545202914be22590288a4f149c80e85452025149e225902686bb0d742a58fbc86bb11047e4434f869e152c7dd434f88823f1a1a3c347069e14d477e434f8a9a3c2a1a3cf0d1e2d0cbe19783470a6a3bea1a3c54d1e110cbe7868f1486570cac19785351df10cbe2a68f0686573c34789430386060cac29a8ef68657153478243039e1a3c4213fc27f0606159c76143038a9e3b4217ec35d05fa159c76042fd8a9e3b3a175c34f05d6159c75f42eb8a9e3b32161c3470586159c75e42c38a9e3b2a15ac2b5065e035c6e88302856b075c6fe42b38566) (q (ReplayFast.packedGroup 6 0x23a60e988e580b200ca471cbf1139a2e1443687aa91ab1b4c3c5820e91a3038408c48cf97c6038408948cd95662fc2465cbe500aa1142078c0f10b9123265f2813f182a0502459c6530ced1eb606881bf0f5922c645888b317f50c9617a832508c608ec70b405d80ba2fa2463cbe5027e305c09e440d97c6024c206482f9f1611064178f9b088110e65f2805b0871125624a8f74918323dc46d48bd8042007c0ae8be2917729f452548b791ee2f92388cf7d0e220d3a459cf4308563d12458cf451e86109c456c56317d922ae7a18c711e8910ae4d5842b17d912362468f7491532f94290805b0281229e5f28a7d0b5122960e281c9041d045608a8be282b71c140ad81610991228e26482a3853a01e415148a197d6399c2bb8e711d0d200631485b718d6222a153c69f01360a9a16ccbe31afe0b62114c229100114ce2998be8913f01f430c472d807a08dc10045b186de1cb2165c2c905950dde5f180d306ed03e62d880f90b71037e5f184f317c6037c368489d81c2183244dc9dd13c2086213ec14b029a09f41b7447b8bfa11ea2b2ce8d0aca399c7384899873e10dc357480793a6201a3bdc77b0e7608f2072c0e51125225e1888e928d0f0cb40fc410d97c62974343406380c6019c0864895912219fa449c0af0b91224606780d1041d223e4168fde911718a42dc48878f921f1c10c488597de0e24239413b827230a409d487b94ca297423748798946319c250447397de11cc60e846c90ef0e2411040b794ca2932027c04f016d027604e8be290b321645f44875809e050201fc03f100921be0c2829c90d32fa41158c150459219619c829c90c310a45fd485f964e259a42eca6514ba11aa42dc2830c0d0306060811e90b3013442bc35b04e921563e08be48e831f043a08be290a70a14037813884df2134137850b044121465f685631e95213e02784c8836b25bc0c881b5047921365f28147015204fa425c10f00ee0442422c1f7014207e22d2cbe50afa32442d242a1853a028c1504843829605345fd437f886e0e8c1bf405f820e088202ec05f00ba2fb23facfe70cf619341288fed1ff6152c32784330fe920d603d8077053520ce5f883748a0713cc2818a5485b309b416c87cd1b1d20c63de88390e4b1d8436a446997de1c94234481397de026c409869f0e4b31cc235470994fa1f0452544cd94ca10c42668a548e0f2fa40cb8233045509de125823c831f063c70c8be91c0a08ec13b8e211c6919d638487068ca71c9433a45278e12149a220c725088115360c7865285871c8c2a64287831e1c8c14382c31e710cae391832a865f1c8c19746638e46198a15ac18f05691ca60c7827683af0a1c0c781d681af063c06b4303831e1c8c14383028a57063c143852a8a6b0a1c0c78534864b063c143832485eb063c14382f485b3063c14382d884db063c143826c8cb3002c32c46578016195a326c7090c99103e384840e8ca31c24328452f8e1214ba2a5c7090a9519e639486788cef1ca433b434f8e4a0d3a1aec7251f4a0d72417c7291fa120b63948fd290572f8c06a84ed02250e36496838d17dd20a65f18149007a045a1a6c34d0755178e2f18b291619209e3dd89e91495209611084c907121642411c1f700c207f20e7c1cf03a6083a160c1a105810c6e18d8c310639076e0ed81dd041d207e2308e8a8bdf0cb40e581f6822b045460781128bcb17bc65285e4903b27644ed8218903718a40ce8274903301d4624822e8d53010419c86a8902f2fbc21a83a9083120565f184f50072043a25fce7d05ce39fa25bc4b7097e2fea1e3c3c7079a083a409cbef01361a7c234460d86521832408cbef09e610623bbcbef1eca11143bb480f97d61b0c0d082ba901b0a1c0c78e190649202e19c810e901329d452b480794ba2932402cbe30222306c08a4803831a200a3a2c69f0e89200e0208611040120067978bed1e9e3d443fec41d1e6e3c6479047fb84a2193c21987f48ee723dc43e87728fef1e643024655886229f4203400b831e19540058e170475002e15a800a8e533f2c367418f9b92063c6e547098e122fa2143c28717c51c8e391872917dd1c963928be28feb416416647f18f761e742d647ef81a60d4c39547ed80de01b4089421183a60cb4108872a8f63034c0e487b08c4f072c31385f68fd72f8c06e832d006e043a3f4c3a50c4e16c23f3c0370c021f8e0c681f68fbf07243d646398c7218a458647dd89f614045fd46b784661ada3ecca6509e6184a2d5cbe50f761e742d547d797c61b4439747d58ece1a0c11047d3886229e425347cf873a12b430a47cd9b4e053c6d247cb80aa01645f28a7d17d91ede27984ea8f6b2f943d9c7bb0f7e0862108c7ad006e084436d47b180ae1eb23d7cbf113be1eaa3d6c03700651eae5f88ba90b791ea65d486c5094d1e9e01a804900651e9631485f68f3f088c10f85b88eab2c7c3aa479583aa1e4e1a983128f232ca44b4478b87061e2a0d9c9690366259a3c7cbe900b22fa431b81a103a609d23c5c3a10bd91e1e26483de8113029404447858b6216e41ce8783817a0882390c3730e411c7e38f896e8f03108c110447b8bf22fea23cc47b08f212123a2c09b0e891dfe7f48ff8849338ac1248e2c8efb065c2e283de8ef739f445f8e7e8ef31a642fa47779ed21dd67bc8f8a8ee71e742b0426d9afe) (ReplayFast.packedGroup 6 0x295a3fdce7d12c239fa29cc1810a7108f6123823c864706641274047831a0c9201ac035008d0c5e1918343062d193e3278432864b1a8c5c0858e81df257407783248feb258c3fa47f992ba03bc406467592c619d2320c7f90c810a1e4ae80ef12320a1a335c7f90cd5110e3fc844283af03bc0eb430381de2574181452b81de2574295453581de14d2136c0ef04d9118e4ae84628cb3257432c400b92ba002c7278e6484a3258c128443392c610ca3e9c7f91eb91d6e4ae8e4c8e07257472545af8ff23d7a078c0a5011603c222ac333046a07f221ec4550b5d0c363b085fa808f011c0194309915e1c0a01dc03b01d504a62c781290b250bfe4b186510ff50bce36787a481f73a24729854481b3034c5f280e10ae21d6c53287d30eb615c418682f305fe0c2407080d301b2037407d843c8fa72fb4386ca7d149d1aae16f8bfa887b29945f289830c26293c5f7850109f62fc423e8abf17ca1b4c4c18bef087a2fc44f48265074a0eec35586c717d2067431546ab8d562c9c36a8b0d16ce2acc5b08be900ba1f843ed87330b461c3413a46ab8db62fa435687d30d561af4483475b97e226140708571100e204a374c75b0dd12616070857117e2261418480dd01b21b4c30d8be8930b131c1c1880717dd15562aa82ea92ef01044bb4983900e2fc24bbc18312eb18440fb4587830a24ba2c1c3a30941019647b88670d9900be017806508a511ae2c1858708d525b64b6897397e2274c4804971831a24ba4b6cbf113a616f4351818d0539259679688ab1e5d258e82086c52085195e4ae8e4d0cad159673b856492c30b9c171822092bf070c5f4419b8306066a4aece4104c6390a40fcbeb1cd239d440f495b8b2e30ec2c946d980ca08822b3c88f1fd907360e686d88587159c1614087816210ec0434959894a309c253495597c6025427f811485eb13fc4aa42d981de2f946c887cd05e905f60c2817c858b0b64077cd671ad20b140778be492573974738892a92af1d4479d47398c021ce236bc1d50dad25565f7838b102509de25e8a3304ed254e01e803103e92546361874b07fa2faa4a7c22107120ec24a6cbe3029213ba4a4c06709dd21de43b83a9129208824a5c4b1015218624a4c4c90779173621885cc928f0bac7438e9a928b10dc1074943817608824a0c7b31175127624e8c73093d128e1d487cf094624fe0548220927b095418d419f833e18aa175c91905d50b0e48c82c285fb246417e46619232198213fc91904fd0c0e48c83028b1b1a7c0c6858d18fa163a238cbef04420ea41c284709273083c0c1893892771b0c05584a084ef09dc11049398da613241f04395872a17b22ffc5490bfe17da075c0eb00aa00ca277cbe3007a19fa21ec43d13ae2fba039c4a700e61272275c4ef086a13aa49bc3270dad08a679e8228926b0634193872f01220a72499c18b0b8a1652498c5731ee91d2674585650aee1d2242dcbe500b604ba223c317088e216a3a9cbf110fe2e8c2de452386e6148c3a986f0925f1a7c14e492d96522b0c367858e90c738ac4318e2c92571184743411b9e863d1408d878091bf237c4738bfc92531f2414f4927800a08f2463c0a7118d249652e861292473d0c25d8f4492432fb431b805b080d10365f1832917c6051c206491d8f7e1ed248dcbf115512466754833f1d4d035e06b8e191c411fe67ac8f57087a275c5f741ab8ff21ffc11e41a5834a06ac10c44239356108c5f6491781360ce414e8915989e0a6a489c043067207fa488c031005a07fa344c96b0d1225ba05bc4f3016d1ace141831f06260954359490f97c60ca4425490d89ee13b45fd40f781d203dc238490b820e0404238436597c6083c3728364872f0e5c2f647bd97c613fc020855e8f731ee43de821892132fb402d851b080d241e11c823517f5228e37b81d5063d09861308637074a31f42d94899805e019403a48719c0a14dc71a8e370476385c19d4447888e0c5a416c3270e5e0c5240dc73d0776292a36bc2550dad202e141834b0c0519167c58f8d0ae63dd4322440594561012401c43d13a62fba3e2c32901c20c523e1c0ed0f291ed64ef8a7914951eb673e82e31cfd197e2188a790752186232dc65f0cb639f473f8e751cd2316c733479f887a10d4525472394ba274c52b46798f721ef4133461b830a186a2b4cf43138a3d12285cbe5051e145c28585688cef164c0fe81f700c21322329c6530cf10d761ae867886570d7433b42eb85d60caa15ac2b51c71035e06b8e3a8cf320b433c4347905a3f82197c32f0e460d1c795478b865e3c9a3a8c32f1e490d3e7d0834e8e7b03bc3e28be4867f0cfc5f1457181de1f0c5f240e3910e038c18b83530f6915b62b68571114516c601085b08d8f0f4c107854911311a7637b832901c2075436b443f87a210fc3c542c197de1a7c34e413197522fac36382c0824f0ce4401402582620094093867e8d232f8c3a8880a8447074440d421f843e088c39e879e8aa321c43c6868e879f0f3c34845478a7e0e8c35743c980aa1eb21bfc3c90aa20dfa294c547086e0e0c29445e58bca2fba40cc81917d11f7e06e87de8f1321ac3c487970b591dce3b98bea895314fc22483a3095114de2a685368c9319245f1490597ca029c09f490381de0452480cb850b7923fe5d485bc91df2e045f848ed9f3e0d3a475cbf1157d)))) (q (q (ReplayFast.packedGroup 6 0x198e3308662864309fc331425184a20c82177c25105dd16be2d7866a8dfb16bc7b746f98b5e3db215ac2b50eb5035e06b875a85fb3a8417e469d9c6e1c0a072c5c101c9162e279858a81cf039c5f245b1803e16c233bc53b038218043d2467584aa1a72339c9d50f1910fe29f843e8447088c5f44547886e151a07dc92b01f506960bc81a48caf2974404463d97ca210c4c58bfa8c4b0994586404f97ca052402745ed811a18920d5cda71b4a06ac0ae4393872617b230bc36f050900ee1e6803a8b4f06f449b45a1837e06ec107403b837e00ea2cfc86711b5155674385548b2f1a8c225453d864e24f2285ca791309118e231853c8a0b297452a44cb8eea0d3a0fdc1fd181e07ea0c7c18f0e0513067a687d289730dbc464448b97e2099a22fc88f0ce9116e21880f488b30cb40e2897688ab0cb40de84870ec5112e2cb8c370b210d1e52c8a6f14a90c7e1a9831e833706ec0cd42ff8f3a154217dc3090c0d06ae00281aa85d704ec5f242b393122f9214cc35b027104ee059835b027507e611a81f885270d1c7f642899c0a2fa470c823b13590a1e196810a85031f4c4558850835b0384140415f9e6e26ca045c08b17e22aa40c686cf035a07dc0af8abf157a08a45f486210c6a18e459485930b4e16845f1833901c203940dd81bf0436310c14781f5007a26f426485090c2e2fec16e836a8453221c403415f81162fc4554818d0d9e257c41f884117d2057c31086370c6a2fb45598abd090e26bc5f1822913262f8c19c81f7031a06b45f28517108626c42e281b90b220a4c16d882b17f508a606a899317c907de0c6860f0d36163a0d6c6950b821642072cbe3067206340fe845501ca241a0afcabd0b3d04764578be482132974526408b811606f45f4408b8116042408e8bed035a2fc453e8723157e057a0d6cbe501da2fa20afcabd0f6504a653e87b30e45047631b8be88213022c084892506262f941a98be8821701044ba410997e21e5c0708be281df057c0ad40e582b613b43ab408b82660c9c3998a5d0d9e246c0c6808b09c2184c5268a5517ca1cf421880e51d26381439480d70cae1d6c52e8bf109c2184c6c8826d10e21c0c730865b04fe293439e8be51f2e063420b8fd7205a04cc7ba873320062ca4308810b0c1e2c345598f190df2257c0bc8abd04ce3f9c33186ff17c635fc121844b08b60d343e680ef1cce397407d85651d423a6c17e82eb0ea23c841148f3d0b5e199433582ff0fa6167c08e8f972006117c7b185051eda04247be8f8512a104764e385910d3e047422c87191c2d04765f187cd1afe184478c860f0e7a3a4c70286951086240c4028293053207b473e8e531c560a1a072c58f0b2604a42d3869b023a168437c86fd0dfe2f8c4e382b308b6210c07281bd05f618f4426884f025d03960c6858f0d36163433b81f701521414084849e8117246c36781330e660a2461886e309b6135427286b90116246c19380e517e21ccc5948b0d035a2af43d9898514fa2fb431b8be881cb26e40de8be881172f94045818d064e072401a8121137a164434a8be3006e26fa045c4c31386257c0e282fb114a178c07280af0b4e122c045850a8513246c0c686cf14ba04cc1938613149a29545f2873d0862254c7498e050e52035c32b875b0c26364413688710e06398432d827f14aa10c45f28f97031a105c7eb902d17e204cc1938f750e66400c59486110216183c5868ab31e321be44af86630dfe2f8c6bf845b069a1f340778e5d01f615947508e9b05fa0bac3a88f2104523cf42d786650cd6132c7b18f6d1efa19cc45987f5111e23b47c78f851f0e130425c88430a0a04543ab8591051226ec5fd49538b1e164c2d3848b13721a6c2d0805f05f62f8c13e8952938f2f8c2e2827d0ead25463398f8f116623b444787f48b3f167c4a886a30b21270e19383b517d126fe4218804937b16842cf85c500bd254e4a9812e93770d1418e44cb831a1a7c4a6894b099526e60c685931046169c24585a100bd26de74f82fc89870974397828f0d7112de25b849e84ef130c13b49b59c6a1c0a2d3c5a70b3e256a435cbf115511e363c6886a93673d2c3e947978e7a201a31dc7970c7526c65f2876306de0f3a4d7ca5d110e29324d6c33b08c5162e04d858a90f301c403f887893432974309499f808601044b3486b90d61fc21a6c0d30699224e20a83bc8577313c15d459d8b3a224a4cec4631cb90c0e4968b0c850f0a1c1818f4c9337118c2a245699e863d142b489c117f91d967c28f870eca09da2bfcab317e110ce2bf843293333c8c79b4277946e09da1f6cf4b0fa63da2090c10b024207f20fbc61107da07da4cbc7fb000a1dea07dce5d1cce228473880fa85ff3dd47b782fe894f3a6c175405f894e01cc02f42ff9efa19cc34088b311da19ec4478fed1ff6152c17f459b8166166a3c9c39f0bd9039e07380af027103b607687928cef063433b4757900a2f8c01e875702290a56443829493271f0453e898483f30cdc0fc43cf81522322068c05501a20f3a4c8c7b9043226363b0825a93170d241424989816604ea4c3c8871499261652e8a569307107478c496389ee17d2320c63f0c8122ee07080d30e7a22ec5f2495d82762f921b8c371090124665bb85bc915f210c097431584c621fc1938314901b1d9411084bd9f0a12f47c344818902) (q (ReplayFast.packedGroup 6 0x1a565948b2703f91a165f683a50a26248405787308c83144c1d280728c4f1a544a843cf80be121207dc0fb05f90a665f28147079d02b65f280ad053117de04688328a3b147428689068b930e24352456d97ca36443e6853489f314ec264873883a315240e8447b9172059a124cf190c81089e2148226812302442e442419c5638b45f482490481119e36d88450db1109e5f2805b06a614841424413900612b423943c3875211ca1bac25f0c190d8619c87e6867f08dc0288466848b1b4c24241ab8c1e1de20bec6e30dde2fea09ccbe301360ce43de40d18c02189a067c7ad0355019603283d5019e201c5f840cf8a761f243e38bf106ea01941ea8bf113a613e421887c117ca016c5f187c90f8e15c41e18a5d01a218c40be8beb10fe0e9419f838f048a2f8c3e08be50ae2033c0578741028e052c0a6813909920d8423d424587a609140c2819d110e1fa448f86c50d7a1c7c2de83250bfa25f4213840881d3051c1b7878107361022032c6cf17e203a403289d3085501965f880e90c622f8c2b680e9082601942d18bea8adb2f9402d83530a42274c48086c50ebe034c5f28853050a05241b784c389920e6c2dd441397c615c45f880e910e625cc3e086c517ca1d7c243852106de10e2166c51300a20164147805e81d303a4166880717e10d660c585c50b210cfe5f88684859b1f243e38bf104cd03a65f18bf101d22f941a9851b059a0354426885b1566052402d86310a760e94264877d071e16ec209836f0d7a1084421428d97d606841ac40e9851a03a219ec9c112550a3629d85a305190b362fe86df067a0b32146c53b10c22fc4068863117d623dc43f85f71076236c5f1833f01c2274c146805100b2130c2b6821f11450a362898993051920ce0c688648cd720cc335486197e22afc55e88869067107c16f4781885a1e022eaca5d0c2517462e885d5108511ee23d895a8817062c171829a81e7102c079840685cb0a0c172480183422faa2cfc8f70b3d1c063e080648bff112443842e9888619b216fce7d1cfe0ba43fd82df084a21822e3c8e70b8d15be1a1870089f3297452a42b38736088212bc7a317d50346318838d17e203441ea83c313a62974403861314aa1c7c5f185710f921f1c5f2843112fa016c4588833074a14ec3be840906de10b449f88a882fb2f9402d835b02fa257405683d281a314ec068825705662f8a215cbf110e62e14415425797e2095c4e9892484af034433a8be282fb095c0be41d1841e13e40be40e997e22aca068cbf10ade2acc3188be50a42016c074838d074a2f8c3be893706de033c0e8842b01a224d42ff80a9062222a22b7cbf11566258c49286310ade318c2fb456f874a2fc41c686310bee2c9c2b78a5d100216ec16381a30d8a1dcc133496393a62fc24a9c35b17d523fe5f8887f11fd222e0d0888a8bef075437b85f68483090411045c794d2171a480cbf110e624022e3cb7d0b8d02e605c829a92a3049414d493d874e16da49bc38d018a0e04215493584420d8c3bfc051082510ae52e842a8c7b29e43e08a4a83b33f9c20b877e83a307640e8442b880e104c4d5871e85cb068c13a412585ca0b84110412382460494127442797ca016c21584270c790ace5f2805b06b60aca495c9c517f924260cb888a920b065c11849038126045a0b0c1610005231e5f280850c2d03a607480fd082522de5f28147118d22c607480fd08111d7e0cb85c50ebd0ace5f28521056507460e8820e915f0e9402d851b121226ac20948ab82020b2a428c7c10e1920ae2de8cba8f432f940a3890481f70a2407d47759d0e0bf2274c8bf124e258218acabd0c490c0e3a88774852b210c5fd8349028907de478860681cb1e8c301408b862a2fc44e9873301ca2fc45f5887f17d2022c43586370c6a238c5d487ab17da1a8c3678abd157e0634225892d03ee0a542e285c3060618940e187a117c60ce43b1883501260a6c16e82e70e0a180c41588b6862b18a45f440ed8e5e228a072c31517d218a431a80ed037a2fc45868b29163e063427486e318621b3c072859289d3274c52e8850862b2fc45f486290c6e2fb407681bd17d6274c586854301162ca40238a750f5e1c8c39e831485b32f8c6bf82d882f3006c00c801d0ec504ce7a785ae81db2fa45f580ed0266179c45584d509d21b8c5f8891b13a6022c31b8bed0cae05e41338bf11752220c3dd835117ca1b3c4e3844a91572fa40768a5d10a2274c5f848518bce022c5f8863707962fb2076c0ed13a62fc2076c85117d206f4045863717da29d45f88505130a03b40bc8be50f76099a395c0e10e5521463148be88ad30c9c42840078ad2001c45848a193a62fc2438c3d10f2519065f68f2d0ac61902428c18d03f9213e08d8247124513b627687048bdf18040c685ee883b2fb4797841d02bd1f8e19c87e2900b210c08945998c02063434f8598859b1a6c4b1425184a20b323e9c7c10a151d5e054814088af1f0422b453d9f160d3a18fc0d3063d14e61a5853c866b1e2c79d41c7838e14e2067cbe5019e1d5a177c2ef0669141e2838a388f4b2284253431f865a06f418f478d84da0cea3bacf3b0eb73d3c37c4757815e0502381cf7f1f1d1bfe02684c88d5702cc464400997620022335ce7d1cfe0ba43554661802a003449a461b8a82097430d432f8cc20cba13fc27f065d) (ReplayFast.packedGroup 6 0x19a44c187508e1f097c12e84c707a7083c1e980370e1d0a2e5f68513051528560a4803d0231284e1c6896690bf0e44409838d10bd03965d480e485e7070430082f281db0d4c0764a11841e090c1334921837a0ed248ccb9912311f0e37b87c28c2b2fb428d89208ac3129430a80b50d8a158237fcbe50b8617141b78517025e213437f4a0f94fa209a506c43114fa25724d2c09d0a211a9e06480c710b9199e1cd85c310451996266811488f7199433389651e75119619c87fb007a1a9a19dc2c50675059e4d389a508f611940b3427d86de09f41ce848490af051c05481448f0b2fa40d088568787008c00e83c317dd1a9e73e84bf04f21a9a27bce21136908b6018878504590ade011801d056d053e5f1814f022513b627b84ec88cf04444258466941739d4745415f97da3cb42b1815e91270564430455791e2236a23eca6508fa281a11ec86304790e1621a8556856f0ea41c2889285232374148424d8d8a068c15b877283fb142412640a3814602ec0fe492197da0e844904a0997d218dc13a49c797da3cbc08d8668922b0174399827491e72aa45f848e581b22f8a460cbed07822452085c18d02151c7659388c08dcf2fa411b86db005a114a1f8cabf04ce0fc437346839fae223a0adcbe9046e056a2e7cbef086a1a0a2bac6b90aea1c621c9c37d07250e561be83948b971a8c3a5439f873e2392148c8f3052113165f682210f020e6c262427d84fa172c2e78842824b049438e812505b6271a38ec9c705ba0882343c2210d4a00f434344f1867213c438e868689ab13545328612940f1ecc5274a058c462794501c0210fd115c606a857114950bd617a8bee93f3121c110438187021e4a1d7cbe907460eba146c0b105191dc6279877093ef06741ef46d98d461a7c5f789d3105502f605e86d8926f037401c870e845f2fa41168c19045d230641d8936847b1db411e82408beb21fc4604331866217d22c9c1830a82164a4aacbe3028e25524facbef09e6205a4f9ca7513e3272428249ed806e19fa4f5c4f30fd12796311878293c71a8c47f49dd84ce2fc228cc6f10a32181a4ecc53b0c521df45f2848711620dbc4ebc04d025d275636286a093a31a841ce87a8939f0f741e445898a4a16224e5c7c90f8e2fc413349c78c3a18bc5fd487b90f611ba3c3c233031208020cacbe510d2083c1b78be9037e0d6c02a81948b5314ec3c3425797ca0a0c1a582570b510aee5f7843501310ae615d82b893870ca4397831c937f1ccc2fd44058f36101450f49bd84c621cc3a2483990721b524ddcbf1155126e65258a550e7a29943f44783844213243c149ad834606842b0459b8862166a0a8c2dd02a1264653e87229317180431147e997c60dbc3f4822093130eec5f8474586721d124bec189046607ea15fcbeb0042006412a82be918724cc63183588e77118439d8bea86a30d445f842b5856a38ac06b87291c0a313471642b197c6010c15840e981d22fb2076c0e101d9205613289908ef320545f1470f80221de2285c9c90a15026604c8bee88f7081c23d46579392195a1bcc3bf06f1033604a80cc83570d040d5451193d214422e3cb310b8d17b61eb870e89d3230c274425984b217b24bbc01d003209024bac023003e09022d3c28311ee0ae2273c4e509ce169c5f449638e32083a2cdc59b17c9117e7eb845e875f1ccc59e86c3075d1aae3558be492a3010c08749438d86121a322c6c512e5155e1d489588a63165429881fc8103155c2de402b819600ac04044078822012c20344af831a1844257434f8c8a0d3a48ac3630771242e116803112850ee65f683b918321042415c82b17e1137634f838309b92356133823f11a9208e2dd8c410b6d1f4e1c183648f070e242254649831a1a7c48a89708b3314ec11084c907121662298c8230f050e465f7838b0581056e028839082b32fa41a9853081df056c07781590991079e5f2851b00b6214a0f2c1e703ca043a1eac1470c91034629d86f707aa034207bc90b01ee16da076c32901d90dae1c18590869327243e94151869205441b54031845a00c413a42d586de0b54421493f8f821f8e53e80f483eb0ce40c687e3188607d249bccb916190b96172892b988601d204cc099096211ba3f9cbed0c6e016c2d28920829f16a40a787f2902b1b9440a820e921310c42898a4a91cf2fc44ef88ff196d0de61d0837891cb2fb421884c518320ee2451c4310a2e293a40cc8a3053602ec04f88188a23220c3f844c397ca0534288813e8763130c110438784420e1c1d848b18442132448440338bba00ca454c4fb17f5228e04180a1103121ee3b483a890e3010c4b5441393a62fbc1c4841290d32f94448820f00aa04ba432cbe904421a9404f886890c32fa43528221032e21a2422c6a5045920ce384883f10820eea40fcbe304661a941b787e9812a045223ac1c108e91d5e5f281470ead1f9e0478114879f08cc11b86a5073a0f3a2d8c5b105a60b5c5fd463192422fa219fcbe9038218c419f44dd831a13722d2cc6d081105960b288430b4906ae28081aa8f7b2f8c27f884a8767083c1d98779839e23923a4ca4f17c6025443d446d9cb6207c73b874880f301fc03c846c8e8308643d986d48dbf10dc1d18614819b12c4054814701991ade300818d0d4a07040fd44758c021ada191c38b08e90b2e11082cb0645))) (q (ReplayFast.packedGroup 6 0x2fbc59386cf157e2af431c8887153a28f41c484870e2a1b1424886a1078508a64758abd045105d65598ab517de2f8c5f2887300ba03641a98aa108a6203c0a3823304420e244ea805d17ca2f8c1a9845304662adc0ba87c704cd2ade06c8be500ba2a840a38a3d0e2a124422a86ce93ab0f0c4ea87ce956b23ac55e822881f316f429d86c501f12abe3b385a8955b158c3ad4aab97e22aa2553cf2102723c62493cbf1155109064938240953b2f943be836f15411fb636284848cab1fb411045a597da10c42d286549137226c54e48558a42215448449e18f8e2782552c05d0e6624aa0e2c1c517d92a8e1dd8a4c95432f941a988e5025d04ee09d8be4953f2fc45594a9d8f120862061c0c3023d2a6e1c686db0d2a267a54cc4c11ed12a5e7108a58952b08ec4ce4a39947215dc3ba4a39933a28e2549c9b30df92a4641d8b2716192a3e03e8418951b1d7c1d84a8b866a1be2544c99d0f492a1e790833e88c726742314a858d8628c2504c1a10c6e24aa00bcbe50a2e039c50480170b410cfe519833e944328841074a1b966e2c6c5864a0997da286c5044a7792f6293a0fcc1f90682047a539cbe9037a1ab4229413d91ca3a4a053cbe5014e051c09e4a7194ca13cc52a47fd96522c320e6c20f039a0d82191c69f06451c6e264871a81fb03f42c846f98eb61ff437c4a6d88c2251a533ce5314cd0fbe1c583ee92072f8c0a389028ae715cc7ba8f7894d724cc4a74a698c0225f2530c6290b5128b62de882b0d8a2762386c7c109e62994386494594ca134c5264003846e014400148ad9e4228b2455c339031a180442dc1c10e591f9e5f2835310b51b665f2851709711b5e5308bee8a9f3c8c2a740bf8876251205cc0bf01711b0631b808486330c7462583188d071b042c44397841e0da41cb42e58c060b94302411b823622b2321c133064a16ba11ec23d133515263368f21116628cc3fa888f11da3e3c7be833f8eb61be4192c9651e6d0c0634187f4855f09c46378408809f2f9428d804e80c30184016807483a33d8c4fe8f6481230f141074013867e1b5c0098bef114229a42158bf114d629743f386d917c60c2c2fb882b060223940488549149a1f041574091831a18043218324802722ac36b830b11ca024445580130a5207445f4409181221b1a455c52917c6003c00688e517d20f4a157cbe500ae0aba36bc8e517c60ca436b8be8812302c421d80908c871a8c5c0864311561ce2535cbe30cea2fa2534c6c314622fa230acbe309e6126200bcbed002e0054398861493af2fbc34f8437070611cc1ac83a8901f2f940a489d68e3714ec4ad469d930225ba2bccbeb016615e4627880e891318dc1d28bf100b6148424483530d9e2acc5f1877d0b6e098406a85c309221c6a244c44d033a1cc40ce828f00b61aec5f142c5858a1a7470c833a82c31a940b08220870f12241c3492b92562fa238bc6350e2d1dc604d877094cf118c4a384a714c71184521408597d2016c1a9808494c313cc1604a59936a08ea529ca7114b6295a528c99b0475291e0de8538922f1a7c48b4a4597de10d43ea430d861a2fb2156c05b0559278653a89e11495290e733899a947b10c428b8a4a94771654631859094732fac73484611ce21dd251bc9d30a0909b6136869d1c321e3220ec99d083909fe3fc89590cb628bc13f4195832a2fa20ebca3503ad1be67a886f88dfb3d4437e45af9ea216ba3c5cf4f0df911ee3c5847a94671e2c79e47518ea211ea516c7511e790bf674482fc894f3a2425342b5856a397a005c2b50015035e06b8e5e92b3035c73047f981ae002a2a2c7f90a8914de3fc8e5c858b0b1429b454d858a1532136c26d0a6d15864ac856088fb13cc23e4687837a1a1a50dcc3f17da0a2c0ce87308dcb00543724937914a286a48cc91917e10e061df838087ab0f545f1458986ae162212bc35304ad0f161e2893690fb2aa45f8462b95662fc22cec1bb0c5510f621e8be4873311342ce42b787320ada347c79d10fa1a3a144c18f1c320ad451982c5051112ae33c85f481f7386415a818f1cc228b47338a2f058a03ec197413b8a2e04ea1e6cbed07820a2a13fc9b704fd03ae3678aa9095500e601c81d3079a03aa51ac26d0a9928ce7308e5d0ac928c60d08260945f2fac7338577141528b60058e610cb51e1e308878694572f946c887cd03ad1c4615a8e530016397c32d462b833a18aa22fcfd70cde22cc388845e94532f8c346811285cb2fa414181a305c902b65f2805b0159289e5138bee943325f41b745d78f3628642eb4a27895a22124b4c96b12d20e3442e4a258a62288e080858e91bb2f94069804e91af1f044c8489597c6008400f836f11291f9e46b8a4c8f2b034c3ca46e597c61b943f3486790ce23742ab492f97e2099a20ec23b17d10a0620e828113651eae13182550f562faa488c09b125d18fe4018bf0898326cc26089650c7d0e465f784ff07211e165f4805b0c6e1e120e2c6370515060619381c503022442510c08f102107de5f5816703ee0fa22cec0150026167250fcbf1197625ca50ec3db0a8d06660cc85c50b69286e135819f833e083a3e2c6f70f890e7e1cf8bec932b1ccc02e89950515261e55f8abd130d04fe5f28517027d22fe5f2851701c20a62167c8bf059e2faa4e6cbf1139a2402495c92b04e9285e7978bed08f6) (q (ReplayFast.packedGroup 6 0x70c36782671286090c3528453065a05e43b186db099206e401b87190552067a10bc32d042e1b3c13382430b420e0c27386b8842f2fbc27984350ece1b3c4a1897b0ec5030607d8171045200ac5f58be301f605c402e81c31082085c13380c1013a1442114c1bd17c60cb45f784f3086a05e419f869f0fa903060bc8bef09e610d440b8419046606244be87070372114c090860f0c6a030210bc32d17c506ce1ce85c30b6505ee320845482e321cc0158be300ba03ec0b8832d170a274c3a586cf090e1f040de897b0ed626445f681c509be19020b8c9d302e22fac2738993038905c64208673091503ee07d802b0e3a1c045f586c314622fb438489e902e104ee29f83ae823721cc14840fb956600ac02e813b13d205ec5f18873005604ec4f389e904ca03643e081bd11ee15dc19689d317de11147b288031c0a0b1411d8f9720063dd420b86cf157e2aa45b082671fae40b43b0833f1c320a245f68f2f06762a144ce8e6701f639c43ba8a17088619b445987f5111e23b47c78f7d02362f8c020845907020d9c1d9411b9e32255c3ad811b109e1d9c39b87db08f905ee5f5834b02e228245f641718ec2099a09dc02b0e122fb40bd8beb00ba00ac0b88bef088a3d946bf854d1c0a0b144ac823b1c320cec4ce85650f8204ec6c7870917da0e9431b87f90cb63e5c8018f750aee1b3c55485a314963f5c73385a50fa2105c7388f191b4e1dd4331852b205a285c2aa84430a9105ee3618a3082e31f04403413b8fca292a015cab317ca085c28b88730056279c4f4826517c601741a9895d016a03544e98bef065a253409d8beb1006252c51f8aa90d9e2d841338171052e184459487910c7206cc0bd8228852f13245f78be309e60354502829707c108a618482e4842f00ac10b86cf17c601744e98bef15221ccc54e869f0825085e5f28be301a600ac4e98be513ce27a41328aa917c62fbc401805d045200ac4e98be513ce27a41328aa917c62fbc02e86cf065a2534187835b0342029c4a18aa50992085c110430f805615dc7cb89d3205a2aa47eb8d91146a3814136895904760b644ce856517de11147b28f751cce39c451c8e19027108a65f5835b0d860684053812f101e1f3c55284c906de150c10bc7fd091d04e66c88a3504da256416c899d0aca1fe432d832f1ce2105c5f28be30f9a35fc801852b0aaa11ec221866d11661fd444788ed1f1e3df454381391e3100ae559821717ca21cc5f1802b04520c3c5f2805d17c60d4c439883b062204bc5c2874b0d9e121c1b7877d0e6618b2187cbef086a0c0441d805d164e18e43678a9c845300ac18782290862292c23f87c904cd08a602e821717c600ac1148be510e620ec188871506a62c9c31c86cf118e0c04248848685d720ec44386391436219c5928370842f06f44398be517c6085c5f782eb086a0c0428b894b0c150cfe4be8b290d9e18e43be42eb837a0baa180cbef07121f3c2e583c285d70bac2188a4b08fe1f2413342eb97ca3e5c10b8bef088a3d9420b8d91146a3814136895917c61f346bf85370aca00ac3fc865b00ba400c7ba82eb17d6399c2bb8e710eea0cbc2ea88970f4a2a9c23d8a330c860cfc3368f7d1f1e23b432983008bab017410b8d91146a3814136895917ca2f8c3e68d7f0a6e15943fc865b05d6399c7388beb0aee1dd41978f9717de11147b284170476400c7ba8e190a56155423d84430cda17540bb85c3205a21f47eb88b30fea223c4768f8f1efa1d6c54383351e320adc79645d597ca2f8c3ab86a506a6114a180d02d10fa0c0210bcbe30baa2f9428b805d01aa1d5c10b8873170a1d2c36784870c1517562ea84310a0917560de8be300ba17543cb87568bab21cc5c2874b0d9e121c30542cf9cfe0b3c73e41778046008408d415782ae05a4491416d82da05bc49141758032006c08d402b95662f8c0ba8be501aa017428b813b17d621cc0bb8715015e0d4c37f85d5005602bc4398b850d9e1d2c38c81ce80572fbc21a84f30f6e086c0158a9d0e662a422eacbe501aa017409d8beb06a6203c37f851710e61d5c2ea8be506a6203c41d805d10e61d5c5c286cf0e96121c2428221074a1df45f68a1b0c722c9455f8abd110e24643a9886706e117565f784f3043608840cb8915152105de0de8be300ba05d409d8beb17ca035428b875710e627445f1817517ca035402e85170eae21cc5c286cf0e9627545f1817517ca035402e85170eae21cc5c2874b0d9e121c35285d502ed27564bd845493a32fbc21a84f313a2182a10dcbef086a274210bcbe501aa21cc5c286cf0e96121c4ea85a10e321bfc10d82170e6927565f2851701aa02bc07386d904361df24e8c4ad13a2173a4bdc97d0efa1ccc3fe47e18d522f8a305c6a517ca01741a9845282ef2f9406a851710e62e143a586cf090e05dc305832d0fc2297402e87570d4a1c8c196897b0db626c4021879112f91f864d8875f17d9182e3e3892e8bab2f8c30880410c1505d60de887302ea1f042ea86cd0fc2292a2eacab302ea2f8c19681790d2e1c245f68a8517d615dc6bf854d1c0a0b144ac8a2f1cce0e9431b87f90cb608ec3e08f971eea400c02e8e190e0e0cec406899d1ce21dd41978a170baa3d942218a4b0fca1f442d28d8f1b4e3c642958555150e117c8164175956621cc0ba88e510762f945f1805d0452) (ReplayFast.packedGroup 6 0x5c1a9852117c6257405481090c6e20ec015887311ca203c264814f074a18dc24885bb0d9d053e55e86cf157e2a7418088870daa0eea084cbe506a62f8c5f2852100b60e94439895d0152239440784c9021104e62a089f6821325cc36787ec802f2acc06c8be3021204e400b832d037a0e9431b8beb005621cc0bc814f17de10d4279876709921b3c55f8abd0cf212141ef8005049a09920a7cbe3065a06f447285ed074a18dc5f58873170a08a40b286cf157e2af433c8267071e1df4132825b02f6001402186bd0db6212c11c82351219005e5f2805b06a6005a09cc13917ca1f045f58d8f17c603644728f9702123cbc31b8e050e5235fc1628959145e15dc73387f90cba08ec015887320063dd420b814f17de3d942228aa91fae1b3c55f8abd05123c64331819f0efa2f943e08beb11ee2f8c1968873108209941dd8aa30b56026c05b8a290c9605c20cfc005117a14dc7388775142e255c221866d116640b43fa888f11da3e3c7be86f90aaa386429540058efa0cb40de817917d623dc264845507be1b1412680050dd208620b8c7ff08aa1b14002414f8f82201a09ccbe301b2016c472852106a6215c08483a50c6e102419681bd17d621cc0bc828109922fbc555813911ee1b3c1c7877d0b760f7c3c1876b0d8a1af44d68699083e108405a829482732f8c5f580d900b62394290835310ae06f45558fd7205a0a045f784451eca15dc7338e050e5235fc1628959145e1f347cb823b1eea364429b8e710eea386409c4109829e2f8c0b884f3086a04245f2832d037a03641d2863717d605e40cf810911ae2f920cfc76709921b3c3be85bb07be27d443b824d033a023c1fa88d482e32f8c06c814f0bda2fac0848be511ee0cb40de88e5074a18dc015887317de2e1411486cf157a19e413381e9071e1df413286e900861b6c11c823502ca05ec36286bd000a243442540058efa0cb40de817917d613243b583df000a068c17d4165889e0a3c3a5819d04c1053e5f5810917ca23dc5f1832d037a0364472802b10662144384893f14fa1f04532880317de229c2be86dd016a192c1d2833f075221dc1fc8618821303641d2863717d621cc02d852106a60424244816511ee053c0b28be301b2239402d852106a6215c5f786cf157e19e40cf416597c60364472805b0a420d4c42b81090912039c2f6832d0c6e1bfc36983df0efa06743b58731072a083a084c35301b2148402d83a50c6e2fac439810917de059447b87091006053a0b2ce050e5235fc1628959145e2fac2bb8e6717c61f346c885371ce21dd40848f6517de3e5c11d8e19205a11147ba813915523f5a0a7c92b14e6068c2b0412f8a8e083a084c9d302121f1c3e4826681b30364559411197ca0134017812e81b32fac0b88701050e2fbc5f5817117c62fb401581bd065a1b3c55f8abd0cf205e4088816517c62fbc2798679157a036447b8bed04ca1e745f18a7d0136053a0b2c33f013627d2088cbe3037a0cb40bc80d917de20cc3848a0f14fa1c3419f8803102a1d9c3ea845500861a4c34c86bd02221b6c11c816485132f8c0de832d02f213fc02087bd0c221e1c36d8467129e11541ce86930d321af443b842f120d0a1e0b888d717d908a64ed82fe833f24fc28b81bd065a05e45c28beb11ee21cc264819f067e1dac22a8005073a1b143a58803103a1ba418486070c06068c05a83df094a03fc045419f907e210440e82ff091505c6143822917de11147ba8f2d17d615dc7338d7f0a9a1fe432e8be3145629644ac8a2f033e3c643318bed0ac619a47b284430cda2f94015887310762aa41a98b271fae18e43678abf1c321df42b68a951ce21dd44ab875b1efa3e3c19580d9101e0ea41448517086a13cc45f86ff02e2186411083df0d8a02d410d89ad11a61b541dd42899552105c7eb90031f2e23b444787f520590a1e114828717ca2f8c5f784350dae186c11280df0e4d0a1e1148bef088a3dd47968beb0aee399c6bf854d0ff219745f18a2b1b2229644ac8a2f033e3c643318bed0ac619a47b284430cda2f943e68e050a6e39c43ba89570eb63df47c78f9711da0d7411d8fe72006105c33d8aa91fae223c7f68ffb0a96103c12884330a4e07647ed84410eee26cc79b8f210aaa38642954229837a2e145f6819f17ca2f8c5f5802b10e608a428b80d505320d4c40786ff050e20ec59386390d9e2afc3be83df13f2068c362874b103a1b543a788d30a310a1e5f18be50452035428b829905030cb45c2887314ba274c3a586cf090e1154352897d0efa1b6c594808b071a267a114c8070f921f1c133419f97c60bd40cf8be317d61f84015822884eb3c8c79b828084532e145f280d506a61bfc407851705322fb443989d30d9e1d2c243848504420e9c3be87330bf62afc55e8a7b05d624620cfcbe317d62fb417a81bd13a60d1c4398b850e962f8c06c86cf090e067c41d8a1b157e2af44438a4d01ea219c52f8a7b07fd085e19680410f0d067e5f18287065a0104308818908ce13344d84171886a145c251402b80562a7a060c6cb0db500ae015805d10e60304470883b164e18e436786790956236c5f5828303421b0c13a8735039e0c1414640fb97da18dc1e640c181f62f8c015817117de10d40608a8517da1d8410b802b01822a145f687610d862f8c0b880fb17de13cc21a876700ba))))) (q (q (q (ReplayFast.packedGroup 6 0xa5e04e85ac81f320ac07c429590f62fba10bc1bd042d0a4630087fc841b1b045f44207841a081c4e088b908ee12ea11ec6e104790a3600683c485131f2441c4287951600aa0a6c2c50a6d052e2798435155d03de196876a809738642b6403b8d9e00ec5f780a7099218441c5859306d213cc06a804b0c461a6434987e9050e023c37280f70296053438b4287878e0e5a140c005139a1b3c362822c84df0cb40de83890706207c3a3893684d301840a4885904b30bc433f424d893608b2120d02d2006117c0fe838b0c22163211cc089041d00be5f280b3128600ba116c6371519075e25981b88337075c4da4171888619ba0afc61107dd04463dc859e815f3c640b840179e42057c7b4401384d215040cd4005802e14ec49389cb17e2005c002801317da02bc5f182290222005c314800503421b0c1a581d5045908a653e872317de08743cf876682232fc455940af97e200141a5887311ca005c5f180af17de19140888bf110e602bc5f78a1e8223276444587a10452116a057c017000a2f94120834b016623945f184c3101e044411c823d015d09063178682847b17f434c8501066108e65598bf082232fc45f18017000a2f941a588e5101e02cc26186ed0dc22acc057c9430d86068445886eb012a12c42d8400597e200143e387c904cd00160028beb0e0200145f888730472005c314877d015e23940ea8be506a604445f1824117ca2fbc126880313d208f453288a30532128c1108c6b10ee099c211874f09fe1bd2126cbe5147a0a644a786a31459090600b8600847b200c5f783a90136106211ccbf1156505861c68590800b005c5f180af03aa0904583862917de08e4196817914d22fc44e5887302c200145f588f717de2394294870f047900165f6821d14fa1c243cf89e70ece001455f4161802e07545f1832d02f229a44e580af17de23940b08598848b148402d885684832fc4559423d8b3a18a429483d30876187c04480b5076216a436289ac82c32f9414c816107a908e600b8601015e2fbc0ea86f7086a2f8c53484f3065a1d9c0bc89f5011e287433b83dd127102be5f88873143e25cc36280af13a6272c52e8a4c815f005c314877d090e2fc44e988e514ba2f8c057806517da115c5f286d906a602a44ec40af8dee274c06882f317da137c4c980ae83d32c9c0f4422997ca0d6c37f421d94ca13cc1f541fd9e322fb47968563060507ee1c6871a83f32fbc35087d90fa907a652e8522838735fc2b641b38ada29420ccc23d058505c6790815e815f121c5f281c114d2180406a84d9005e0a6405783cf02e105ee3c0840882e307ec0c1868a82cb254c2bc416194ca228a09fc2ad17c9005e00b8bf082771db4431824081633dd4058411f884a058207ac4310a2603d206cc4310e9102c63408f7d0f160c9437e40a78042007c00c8be301aa27aa026c2dd1151012e308895513c90126026845280573cb45f683351559005e559802b150a005a015c02b156500be5f280d50db100ae5f6801710e6068436180a70056238441d8b27152212ac1a586390d9e19e409d86cd01620afc116402b97da029c06c8be3033210d4279802b11ae1d9a015c01700562aa40178be3065a03640cc84f302f606fc0dd80490e661b3c2f18623044200f41b284e70a8d01265f1802b065a005c017817b037606fc06c819909e61b0c0d086cf0e6a16e43648364805f250c367402b81b2066421a8017005600bc05584b1127618641d3843102e100be00b81a10d8603640cc8bed014e00ac017834b002d00be36781b303860684361813f17da00bc36789430d4a114c30786210c6a2f8c27984350dce012419b811f009605941d38a7d02e106ce26485b5074e29f40b8402f83421b0c09f86210c6a1ccc5f18bed12fa00bc00e839d036621da017cbe312fa13cc35282210ec6114c0fd803d005e01241a0833703f2060c372804b033e083a0d9c385135617320cfc6d30e31012e26480ef0e0a012c0fe419997c62fb405380d9002e24fc41987090e1a0cb440187670332250c3674199837a05ee19f876281630c140e780b10b4d05c658085fa82cb1b0c25080b1048904fe0d98844814f029c41d8be5002e1b0c0d0802b11ca2c9c55e86390d9e2afc44381b30efa1b541dd8a3d17c60dbc35540a797c62f94069813f13ce27a413280170d8603645f288030f9e2f8c1ad802b014e14fc2a082590329029e3618be50f9e2f8c0d086eb014e05c45f2835b17c6203c059822104de042406682d305ae14943ee413f82ca03645f1801717ca00ac36780d317c62f94059835b1286029c09f8171867e08743be416581b22f8c0e1801717ca1b3c0698be506b602cc5f184c30d8606844a186eb027e25f429981b9029f183c31a82d0827f2f8c5f2836f0212232460e866482132f8c5f2880f0fd103665f789d317da036441d88e117de005c36181a102120d2c41884ab04ce154405a82b88213005c06c8bef0d9e250c5f1883b17ca02cc5938abd157e18e44d7877d01c21b6206cc0d917de235c5f640d997de1b3c00b81bd11ca1b0c0d086eb12862f94059835b17c6036409f86ff0db228641ef81b90c1e18d416a40d9865a06f44728807146e2364218833f1361029e5f2835b101e250c05986c317da029c506822103321df41d389be802f005c38e801717d61c045f280d900b6) (q (ReplayFast.packedGroup 6 0x1fbc6c78e0504da08ec4ce8e190f190ade7f382b6835714245f78435035620443828478856f3f5c20b82ee85230e24409428197de13cc4ac84f712ee25d434f8a4484eb026c3b441e38c6e1df45f2826f01a60d4c24381e3092204fa137cbe501a60dbc3f340bda006013a015cbf115523f5c55f8abd1eca3cb43948e6717d615dc16a80051d263c641908bed0ac619a42218bef088a105c7cb88bb128235fc5f28d91058a1f340a689590aca1e944db80af00563da43378703064a02f2134c139041d04be11f8bef09fe1d9c59380f90c722f943be80d306a6203c26483a9044211c409c839d077a023c1f1812e817b2f941a98bef088a105c7f38f970e0623b42b38ffb055a0944154854b0a5e400c0ec85e71fb620bc7bc8f75060602f212ccabd157e25020e2c6370efa0e942898bef09e607b420381c5099208844fa805904af04e41c4808f072d094e5f7843509e62c9c07083290d3e026c3b8885f12d228fc520829504961df41b986390f120af2126cbe50a2e0a62044c0e10e5e083c1478088848b0e9431b877d126a170c15b420581c20d7c30641ed97de10d43b341e584ea02ba0f1cbf10b462fac4368be501a60914407813f049a078a017cbe517e22e143be802f0a2e2fac14c886d0e9627e205ecbf110da2fbc4ef8a75175202c445d8a710d4202f20f1cbe5101e0c0411041e18f66142a058c7b30f6900c63368030809f3c647ba8bed015e3c84027864301620bac10241bf855209420ddc3d911d1052e1a98244823f034c1da411b80a2018c2044115a006152a088c8f511fa2ff207cc7bf0e4903de15e87610e8102b654187bf0ec2095a053c91d04cd013e2b1878a806322cc187400991f20022002c00500620d240538be5009e051c02d80a90621029e0188bed000a27cc45f804f800a00c44e488e308562fac0538281009e10c446e40a7806200145f88abd11d6221c32b8bec80c318441c3404f93e22f9406a804e806300c4287403b8442014408f40318d9e00c42d1803b000a2fc44ef87c1014d00c601880610032006c00e80f680c3001401d87c117e2277c05381a117da1c2453c8bef0a0621cc47988e5037a0cb41a5801300c2132436185b9090a1ccc1d385fb061a01741f8826708a6027427e81e503da0f82030cbef012a01843f5836880c301845f740a790e62fac5d488f70f4623fc3018abd157e2234444811110820fc2030c095151e045201dc6cf11ca00ec5f280610a422f940a4843880c323945f78bf1000a277c03080b70f921f1c133406180762fc4439800513be2f945f788f3015a08b436286a100c2029a056c01f1405029e02d86370e0e1e0a030ca05186e07840f183d50abe1324047836b0b4100ee5f8803111e62fbc5f6803b0c02262c07c8019003a1a1a01dc00517de2fc45f280ad000a2fc44ef8be517da29d42b88bef0a0621cc47980a7187e00ec00288f317de21cc5f68a7513be140c2b880a70e661a7c018832d037a23cc5f7800513be29d40a584c90ae2140c502878308962ca461b8291049608cc1c6831503fe20fc42088d9157a090c021826f12d601845f540f997ca00144ef8a7511e615c45f7850310e6262c3008629000a28143f486a313c6200407c40ad97da05244ef8a750ae20cb4277403b807624a413440a793be29d40a5811b14ea277c12981bb037e029c26480ad014e1324502844b03c2078c3e94253925209a208dc4c9015a046a0a5c01f0042029c4dc411b8f06008c43040ad93c61a845f586c506d9020635289050441018644d83728063143c36780ad17e200144ef863d17e221cc056870117d61f04366828301021e3c5f7843f04d618dc0d088e500621b0c2ad403180c200c444c825881032fb419881a117e20d2c056800513be2fbc04081d50c5200c40a5870881032fb45f88873000a02b43e0883b0d9a046c50d88fb13be094c52983e701010cc6056870117d509a623f8266815b143c5f2826911ca0d4c1228be506a6239440780ad000a09a45f2805b06a614ec198822c85ff1df43ea426997e22acc5f8800517da29d45f289df0ae22fbc28182690032007c01087e884d32f945f8800517da02b44ef8a750ae20bfc1a58bef0c52068413481a10c5216a217fcbf1000a2fb45f782ff086a24a44f0826686072f9424a848d0926121c3be84b885ff2fc45598be506a602b45f58bf1000a277c5f789e317da29d42b885030a7618a405e420586560bfa05ec77d101e1f52056cbe50e3a20ec59388e50c721b3c1a9820503420c0c02d88b7084e14843c2866700ea02b405e43038e3a081441d8b2717e22afc55e8887000a1b3c31c8bed06060a7a05ec1cf017a0e84411420597ca0d4c367871d11ca00145f5820517da016c21385210292051c4ae849b045908165f8887310762afc5938abd110e219c00289df161a1b3410282531436202452d83fe86632f94290849b12b90cbe11d84f6864b22cc47682fa8623239422841579ef2055c1f6419b8476066a187c71305fd0c267968bed0ac619a2181c77d005d005e78c801685ff19ec47682b90ace09447fd82fe85df19ec2b382b91ff60bbc17fc54b05510bee447867c85e33dfc7c842eb9efa19c216bcf7d1f210b563fc865c8017002c32e42d38cb21972168c7f90cb50afe005865a857340b432642ada05a1942154d02d0c9d) (ReplayFast.packedGroup 6 0x14ca025cbeb037a020438582e480072fbc005863717e22fac4368005065a06f41d280030d9e2aa455e8abf0efa0e3c025832d037a2fc400e8179025e09ba025c3a900962fc4010826f0f6608a2025c4c9044208b43c188770272107c21086c50d461a641fa83f907f615bc35087af0a8e1f7c40184c7041e1294024c06b063900be3f580be8007002c5f7863717e22fac436832d037a038427985ed01a2144c0f680030d9e2af455f877d048a00bc4f48a3f14920eec0248b27057a1d3c12d841b161901260bc876b0992095c40b402f8a260e9431b821b009e1dfc110400397de13cc0f6800b074a18dc5f58005065a06f45f883f509ca1fbc3958be505061b3c55e8abf0efa038c43b8179007a000c0b180f70f3a10f2005cbf115663cb45f68bf117d621b42bb8e67000a3a4c7f380a71c0a1ca416a800b170a238c48d8fd7082e012478c8563064219a44e98a5d0d9e2af455f818f11761d2c094895917ca364451787cd06a626dc4ab804b17d62fc45c2886d0e96121c0de832d02f2093401784550d4a022c0c48a9a80973e5c51b84311afe0a640a689d90f4a02f2024c0a70d5100ae11b804880173d945f78beb0aee399c0538e050e520b547f3800b1e5a2fb40028e93082e158c2a380ef1e320c84334844300963e5c0158bf1155100ae7eb80a5009603bc5f68bf1014e381419681bd13be0a7c3678abd157e00ac07140a5858a256451789b703fa00c4801861b098e06f4196817914d20d842cc81cd0e5e02fc052863280971b3c0538bef001602b47eb804b200603bc2a384171fce02bc5f580a717e22fb45f7800b015a00140de832d02f213cc0f684c9086a0384077854710da2ea44ef86a10b9e291417f89e50896030412581b90e662ca41c68043006e22d44b589a90bae202c4e140af9eea2fbc2228f6517da158c7968beb0aee399c702872905aa00147498f19064219a4221866d01c208ec70c818f050228bc4db81fd0e260cac33d82b904a20aa42a58ffb0ace14f47bc8f69015e1e944ce878d02be363a077c6a9014f002c5f68bf117d621b400280a701de032c4e9897317ca1b3c45d86c506a6203c0d584c90e32057a0d5c299086228da0afc1bd06a60f244e140ef847615340778e1909ed03be7f3841702be3d945f68bef0016158c7968beb0aee399c053854d05aa001474982f51e320c8433484431f2e03bc5f88aa881df3f5c2a38b27065a256451789b703fa00c480186770bbe14ec11e86ed031a186c04d858d07c2131c1c680ef022e28a44cf415f97da2fbc5f58bf1014e21b419688f307960a7c5d486cf13be299439e86a1025e2f944a68a0503e61262097ca0f01ed029e0058bed17e22fac4368005037a03840538b850d9e2af455f89d302521d2c5f2835307921bfc38c89c2814f2fb45f58bf1014e1b3c55e825280930d4c02440a797de002c5f68bf109e603845f5886d065a010410b838b02be07b421a86cf157e029c26d804f077620f409740a78d9e2fbc00280e1037a2fc43f7872b062e13ac5f283550356269407b404f97de086c4a4822080971bdc33b400b97e22acc5f5800b11c6029c2f890031fce3cb45f685771cce08ec0028e93082e06b478c856300961394053404b9f2e032c2a6869717ca364416a8fd70f9a0c846bf86690336012c4ac899d145e1e944db8335009d06b65f5800b17e22e145f6886d065a010410b81ad09ca029a0d6c0cb13a62f9436788bb0e960d4c243880f04420a64266884a80171b3c7b28bef014e17c48018fe7047600147498417035a002c0ec820503b206b40058e05014e2fc44ef802a840b3dd42228bed0ac63cb478c8beb0aee399c702872905aa0c8433484430cda3e5c70c818f12b228bc4db81fd0e2623b41ae867b05720944154854b1ff60a4c4178f791ed202bc3d2833b1339076627280a6815b2fc4554400b97da06b42b18f19082e3d945f780a70be2400c7f38f2d17e22fac43685771cce0014196823b1d26386400583210cd2110c05684e5014d02b67cb80ad1fae153427b8959145e26dc0fe803107960a7c5d489df14ca1cf455e8abf0d4225045f2894d07aa27940f9849880633dd42228030835b2fbc25780ad95522fc2053cbed000a1fbc5f280ad0196029c36740cb97e2274c12c40a79fce105c5f580050fde2f940568bf117da283c0538f7517de11147b285771cce363c51a82d51d260bd478c83211e5a158c33484430cda3e5c0658bf11551032e7eb88b30cf635fc11d8e1909ee256451789b703fa032c38985e111da159c7fd82ad04a20aa429781d91fb620bc7bc8f69015e1e944ce85350d3e22ac45e8a6a81ef2af455f80f704cd032e7b2830908862fbc2228f750481029e5f880a6815b02b45f880050fde2f945f68abd157e04a2056c0ad000a03840de83dd07b620b2056d00317d62fb4002872b015a3dd45f784451d261fbc6c78a35019638141368959145e26dc7b281ad03fa1c4c13f8309088619b45f88aa91fae0cac15b853d1ef23da405782ef0f4906b60028204819700143f78be517da2fc45f580cb0ce624bc3df8990819700140de81ad01c22fbc279830101961f5a180cbeb17da001418081bd035a2fbc27980e104a600043eb40ad800a1fbc5f28bf110da0cb40de8ba90f461ebc056880b157a2afc44680e307e10c06002820485df))) (q (ReplayFast.packedGroup 6 0xc1c3a2404197c6096c5f7837f0082131c0808be880832e9c5f1825b17de1b1412985e70bd6010412c825706521ef212dc6c5174e094c2f385eb0dee2f8c12c8257038a297445086f70c2610345f242598bbe2f8c194818d10b62fa212bc221073a13242dd4253974e040c5f442518bb617641ef424587461cba05dc0bb053508d65f180d306a6203c3148589020208941d486df041e21a41e485e9046909065f787090f82200c10e8294846b09f45f140cf9b1e2f9472981ad128e14d416780ce845b09742c341e5859e1cec3904067881a2f9200cce530eea019c00c41638ede2a4c0b188b303ca0452114cbef08d6063435a422785aa0b442bb8e5301ad018e5f7827500c5051e0498147022505be34f838b1186162a07dc16902de0ac407d8758815b2f9404980ad028e199210dc0e10389085e4af817917d1082e14389650eb5081e549898302b5079647680ef03c9068617481a083cb1dbc7ba81e48007000c5f440a997ca21340548345096d08160c1898307d907e61748a8711661c4c0fc41e583ca05a402741f991da04567f38417022907ce04e812e83db2c9c586404f9eea3d8c5f7871305ae013c3b241e59ec62a1c3b781579ec62fbc38982d702ae125a0f1c601031a289439c41d994ea29744e48a5481ef17cc07b85e4838f2f9406987e6838b034c39e87e317c90666381857305e105d64e989a082db05dc0b68175033106fe15a82be835b118c5368a43094d001630d800482eb05dc0ba87fa835739a45f5846105a9068638981a0833b3cb45f689990339068645988ed0229060e2a78a9882bf057c4988162822b159c17d811480273cb40094115830604540df419d8ac62a4a0cdc56307d903c6226825f01e106562a6832f17d1063e5f48a35152d04567fd811483133c8c5194183a0060ae20b1c5af05d5058622182ea826704cc337415f8b5e19ba0adc4c10df905462608f6a829f26cc7b5412f92a22f8a07ac6a315920582030c06101e9039609780e4829b0abc5f6413b8416081a097c109083900ae0158be88213066c5f44103803e006c0cb8a608203154c0ce825d038d03ee13b850680132a0400440f7871a165a035cbe90c6e06f45f2806b112503d64f284c91652284c22540ef9eea111438940e594ce08ea068cbf1196e16f2065c04b17c900ae0de802a81833dd422284ca817b11143814067897e019a059c7a70e5d02c62e4858c815f03945f540ad97ca02a444f88c8815718242c785950202174c11040a7846a0ccc0a840a597da0e841df8270812b0c9c0de81fe811f2fb431b805907ae0a2a043c73101e501b65f68be500b61fcc42982b280cf1cec09d406397de10d434f80990b9e0882027cf7902ea0fb2025c3271241012641a814100e201b414d40318d3e1afa00cc77514c60bf2009c1e51ed10016254820e8007000c5f8800515662a12002cbf1156600645f68bf10026274c45d80cb0356000c00c8bf1000a0cb40de86cf0696203c361831d09921c64135859b146d004e0018bef010e1b0c009801917da0cb45f88049015612c4018803b047e004401b8267141e22545f2404980062fbc04386c300262fb419681bd0d9e250c352804900060d2c36186cf1286004c00c8bf1025e2f94069880f09921c640ca404982f21b6c264803712c500ee10780bf0b0500c600186c303421b3c375894317e22afc55e8aa900320d2c1e589df0162299445d8be5021202cc31181b90efa130c0a74019800600140de8538801700dc468400397e22acc0058beb0006238c5f8801904c2065c3678abd157e121c13786730f6624bc07a8807047e09840cb86cf090e09bc1d2848517e2067431b828f059a01cc22a80f70e9e297415780fb0f021bd200ccbeb00062fc443686c512e5000e0058003003e00841378bf1157a00645f78abf0f662aa4367832d0062200c1dd8767047e11f432f8071031a275c01d40318006007c005802104de186c018403b8e5e0a9a018cbef012a1f6401787668007002c1d2800317de18dc5f8832d00621b143678abd157e2d8411681e300a21f643d989090812026c031403180162fbc02583a50c6e2fc45f5886d000a0cb40de803100a2016402d84c917ca04e405f86cf0efa087c1d4887703f20fcc1fb89e90a8e235430c84c7009100c64dd800b17de0e9431b81bd0d9e1df41c78031003a121c3c188770d7a1a6420f8421120e15bc229403180160e9431b86cf071e1df4027804b17de105c0018f651fce00140de8e930d4a08840ae803d007600c4300823d00ce056a018c1bd0476400c4dd8fd71f2e3cbc70c88931b1e28d427b827f12b2271c5178443136e35fc018853515120a1a033c63706aa0d0c2b78705044d013e0058bef00062fc45f5886d065a038402784350a2610fc2f684f3074a18dc36287a904c212b40ce8197041e0884047803d00a2019c08c404f9376013c367406780ce0aba027c6370efa013a025c00b00062fc45f5886d11e62ea402586cf157a2afc02789df0162078a027c3a517de071402783f300a221da035cbe506a6079a027cbef087e17b42798637065a06f45f882af009e08dc01e84250852019c468808f041e06740c185b704621cb42e0860f0add013e5f784c904421e0c2db81030d4206744018a20809718dc5f581bd0036008c0dc88b50096016c5f287a31016) (q (ReplayFast.packedGroup 6 0xec5b0892500a600545f683a50a26101c31b8be880a72f8c00a8bed00a6023403987310c362fa2039c06717de05d401d405380ce2fbc01d801517da014c0ba80c9089a0f5c107861b17d1014e01d8be306522af455f802b16c22ea400a8bed074a1b143d9894500e6038402940738076019c0ba8bee80cf00ec5f18b61002a2fb434f809b00ce10dc21f838310ba184a033cbe316c200ec03387d90d8a2ea400a802b00060ca404d822d17da0e942638053021e009c05f406780762afc55e8be3175200545f680030652026c1168547098e1ecc0158b61074a1b1448487d9093a1da432a403b97c600ac00a8bed17ca0dbc0e38be880632fb45f2852104e62134110402b80562fa2017c0210046007434f878280571b3c5d386c5090d00a63b4877901e2088200cce190329005648d801917d22f8c00a823f07922f940158be3002a00dc06e80290c2a2fba015ca0f04cd00a65f1801917d200541e48be5047e26443dd8266802b1b145d38ba917d200640148be30006063430d8329005600541d1853f0a8e1c640fd8bef0b8a1324049802f01c20a3c2ba80730536145416e84ed00a500be5f181c502ea28dc218829880572f8c0018be90c36131c397874517de00ac5d38be317d2186c10782430d8a00bc018801900520224367848704421df4399862d157a0af2015c9d3142204d409b89af1282032a014cbe300562f9401480030c3606f43a28547098e02ca014cbef157a2afc0944019974e2f8c001818d1fae00c45f4823b037a00bc1948e5317523dd436280290036007401e82370e5a0574093860f0c123c6470c802b037e0ad45f28d8f031e11b4331801913221eec3df826680332fbc7b284450136245c34f8e670df6006427284d905da02b200ccf971afe14d400c875103f2033c749813d048100a65d38be900622ea403386c516c22f8c001874504be1a7c04d818d0c3606f419488bb007613240a38037005202a453e8be506a6114c0f880b080cf2fbc4e98bef174e2f8c10d8be9037a1b1452e806700622c9c5d38be317d206f41948ba919461b1426984e509be136408c86cf090e0f3c110812704961df455e81e90c720af455f80e30c75019e3098a5517ca10c41a9829909922f8c3678abf157a121c38c89af0d4a270c014845280bf18445f181bd024e086c0c68abf157a03ac4a080670d4900c65f481bd174e2f8c1948ba90d8a017c0188bef02f2058c4e9821b0652007c0108119099a26c40ba88d709aa134c2678211048a01ca0b1c4c9028e00dc36d823308aa1b3a0a3c25f033e1cba08cc21b065204644c887bb0f7e099a08cc14717c900ee001809b06520a6c258883500e200ec01b88cb0fb20462018c21917c6000c04d805f04ba2fa41948aa9031a1a7c0188803017e22ec3678037022e20d411a4031974e2f8c0018aa9031a026c194869f053600c478c805f17d206f410c846504aa399c12f825d175200bc702823b1ca61b141148f2d04721ca406b8a0b05a2198c2b18be309e63e5c16286fb0eea1d440b185551336386419d423997c6000c0c6809b06521a7c14d86c50d9e2d8455f8abd117608d43b384b1106a01c409488cb007508d65f1869f037a0ca4352876b0db60d6401b810084532f8c194826110f2065c3b54219974e2fa436284870d9d017e5d38ba917d21b145f180030e8a2fbc10d805f090e1b3a02fc05f00061d145f7821b037a0ca401b86db0d4a024c152807b022d017e02f8175100e2f9402587c70f92099a045c03d046e025202fc1bd17c6000c194861b02f20634147808b0da6083c38c83a30b8a132402f82a30e9a142428a869b0e09022e5f180030e8a2fbc0de832901e2138c2fb86a50ed613c42ae858101161df20fdc6d3090d058e7eb89571eea058a080c0030201050e0018bef0dae04063a283830e5d030e5f783830dad02b6070800306522fbc04d84f3086a1a7c14d811901862042026c0e106522fbc2798062808308643d9898c805f050c554804109ba2fbc0ba8ba71552010426e8bef13a62ea4017804d0d8a2fa45f1818d065219dc08080c9015901060a18ba717c6063429d804d008200bc12983290d8a2fa4243810103f62f9418f835306de097c43441fb80060634194817517de1d1434f872f106a27b20a1cba7009a0104362814317c6063419483dd07b60a3c11c810117d1050e017867717d10406300853b17c6216c24388b0815329c4087404d8082072c5f1832901c2034c2638be5000222ec39e8a7d038a200c5278bef14ca026c26e8be9045229f441382bd156203e440d404182022fa2017c02f02022fa2017c6f7005e2fbc51b843102ea2e9c5f181c5114217ac2f386e10dda2ea43628041007a00dc0a1820f074616ec2df80a9099101065d38be30dee00bc5f7891b008228dc218817517ca29740e285eb0bbe179c2f886e10dda072c1948ba90d8a17bc593804d17ca2f8c1d185bb0b8616fc0548892809b0134121808d04ce240c41481fb058d050e0ba8be514ba07140e5832904be261c1da8be8809b083c1e48be8805f1bdc1298ba9174e1b145f4823502ea1b145d38ba904a62fa411a8be30006040412b809b0bd6177c37086ed065200bc4018aa90d3e063439c829510b60a6c0a184c90b7e013211cc72f047100be34f84d5005e0a5211ac6e1046a2f9212bcbe30006) (ReplayFast.packedGroup 6 0x30c107410d9312033c1358a5d04c22464537810d0901044e1298bef05ea026c34f811310721d3c4c7897f0f3e25a2089c25317de026c17a8203107605fc593826704720a0413e881312f22f941c688710abd043646f8556819f2fbc05b80ca81470edc0e3816501f22f92004c00917c60a0c32b8bee8013033c1178be301c200241948a7514ae299432b8062802b1a7c3b48113106a07a2004c22f17c60ca453a80cf14ae299400d801f0046062c004883b17d206e44af8657002a028c170886502422fbc06a860f0c6a026c402400994ea033c52b818b045e2f8c194809700122fac164810d026216f2086c09717c60ca453a80cf14ae1a8c086829a8013062c28785c50046007c00d824b17c6033c53a8009032a0a1c47f86cf01c20d440f580f5118624cc594810d0d1201cc04189a706e6059c165879b0c062fa44788639127a1012098cbeb0592033c5f487ab069604c206dc08d01b6043a03dc09703f501de03b807a80c7018c5f141739c3205ca0b7c16f17c503de25a80f6842f20ec10b4067812e019a113c3290ed508163688be2807f00fc5f140e581ca2fa209ec13d17c501665f1805917e106be04b822c8357025c3304013840a004a001c00317c5069e11381aa82ff2c9c586410b9c320284388409780062f8a00acbf112be028419c8be51076210400a8be50142063448b899317dd00565f5801510fe23dc2de81430d9e19e457e86a303c61dcc347879d031a042c0bc8097034e06bc04e843d09920dcc0ae80f512d605fc274406f80de2fc214ac9d317e101460288bf0852701445f84291957a2fc2064c0c917e100ee01d8bf0816702cc5f840a981522fc2143c01517e1017e02f8bf082eb05d45f840af815e2fc2141c9bd17e10a0623f8bf084ff2af45f8427d941e2fc213bc8d717e1099e1338bf084eb17d45f8427393222fc2138c41317e109be2888bf084d71c8c5f842618b8e2fc212dc31517e1011e0238bf084b31e5c5f8412982522fc212bcab317e1094e4038bf0848b0f2c5f842418e462fc211dc80717e104c60988bf0847315645f84237957a2fc2117c29f17e108ae4f48bf084532df45f8421b91022fc210cc88317e108464e98bf084132aa45f84203957e2fc20fdc2430f3a0a5c03341f997c6000c12f85f683e30df426b41e98d3e2092099c13311661c0c476811483532fac5f287990352180a0f1cbeb11ee1e7430141d3850623dc5f2851b01aa016c30b40958d4a02520e6c03d03e9072e5f280d306de148421c41a9835210f20dfc1bf17c9071e2008bf0807f052401f41c58c8e0d3a0dfc14910e9050e1338bf081db03b45f181cb0f8a097412f868b0dee0bcc5f4404980922fa2076c04917d10196424896680932fc40248beb0cea2f8a024cbe3009207140df8142809303b45f287c1009201944c88bec809303b45f280a110fe00544e980d1031a16f435186cf037e01245f183390382078c049815d11ae01fc0388bed10aa1862076c1c517c61bdc07683db05e507165f189cf07ba07145f287c10d7601742f68bed047e23dc453879d04cd071633a8bea837f137c27082f280932fc402487c90f8e099a024cbe3038a2f9406a81bf17d621fc00a80a1067201240df8beb11cd01260c686010a760d4442d819f0e7201244ef83391012195c5328bef0fd2026c05c404997da146c02d804909f107160df8beb10fe23dc057801517c60d4447380a1067218040c6885b0a76067c4b0829b012613e20dfc67517c5067e300818d14461ce20cacbf1155104265f28d910f9a04220c7cbe501a6203a037caa900a2274c4018391065202845f7809b0d3e0a6c488825f082608b44f489e700de274c5f780a1065224444f483830e5e08fc133406f90ba01e4037808b031e27a411f8266831f1b1c59382bd0d9e099c586858f0e9e26043c8406f8442063a028c06f13d2279c4e98bef17c6026c1948bed0142200c0c78267157e1a7c11f829d05360e4411684130c6e0e9412f872f11aa0e0c3538079125a1dac110874f00a225a42168409086214845038be4831f2f8c02c406f8142274c5f18803011e0ca45f780c300dd061e046839882e70ad40ca846c809f03bc027416384762fa20aec2a502ba0a6a005c327099e002c147407b80f620d4152815d8d46098c2de41478d9e1d5208cc11917e104d609a8bf0827b026c001832709ba1a7c1168661039904d6131825502320342093cab317e1047e10182090b6d046600a8bea81d720ec0b980ba81c7023c14740cf93be2fc2065c29117dd02ce00a80b2819321fc00a85bc81770ca408f40b387fa16f2058c2430e6102b633380f317d6015c2888be48153274c492409f97e221fc00a89d301a1016655480030652026c00f801b03161a7c48880730106027c5f4805903a618dc115409f8e5e0e0c26b407d80fa2fa2041c09f01060a6a050c00317c501f65f1800301360ca434f80730542061c0de829b013e0be41174073814202ea01dc0030652249401d8bef070601be397891080cf1cbc437820e80a719ac21082de8077184c0ba868d102500ae5f181f5031a009c369875c802b1b3c5d3801517da1b14015875f17d100ae5f1802b175200545f683a50d8a014c11080930076144c320807300fa01bc24f403b80ce2fbc01d8b61124901ce5f18329099e233a029c06717de)))) (q (q (ReplayFast.packedGroup 6 0x24466800317da2a145f4400980fa2334024800317da2fac14383b700c6084404f89190b7a1b3c11b86a304520024594818d0c222974120800b003a00842e181f101ea25bc018824317d218dc047826880170054024800317da144c5f583b717c60a1c031821112020ca42de86a303f2002c0118220806306dc5f582650c4a077c39981ef17fa0f7c47881a311b606c43034023808e2f8c194804900620024594800317da0e94289807d042e2c343998411029a06043984015808e018c4668be317d60edc143821112020ca402485bd0d4629740048611031a2ca40018bed074a144c00a82370d9e01f4125801b003e008c2e280f5133e259c02b863b036a17cc04e829b05c6078c5f280d503e6134c318405797c62fb431280e10e6610440c984d30d621cc2023c8cd17d60edc14380630422027c2de86a3048229740048611031a2ca411482370d9e246403e804700ae092c2e280f512de12ec31d86250e6607bc1ef833d034623c409d860680af2fac143806304222404018818d00122ca4024800317da144c1db8be3065216f4351823700fa015c4af821704ca2fa4110809305360b9c0f18be501aa26c202bc18d17da0e942898b0d0e6607e40058221007a101c03483d1114a07fa023c5c301f9002e5f583b701c206341438093054601dc14d82f904ba0c14185807f00e20b9c426800b0d660262018c00917d60edc1438063042216f435186cf013e2f8c024800317da038401884f51186011c1b183e5121d011e0018bed00920e9401883c10a260ee45f440318d9e01f44668a910e6600c43be8be8806301f4548873300922fac4668be3076e03840048b2900062fb41d28513050e018c10883290b7a1a8c367804700b20e344ff85ff00622f8c12185ad04de01945f885ad0a2202d45f280570a421cfa032c0b5041e019c0df8093032500c60a1823f0062024c078806680b3011c031824100fa2a440f78a5d10762fac1db821112322f8c024800317da1c7c5f481b703be074c46f88da808f01f4548873300c6090452e804917d623345f183b701c20024594800317da0e9428982870d9e08442de80210b860f7c0d1803104ce011c5f68513074a2ca45488733004200c4133824314ba06142c285ff00b227fc107873117da02b45f8405980420074548873317da1c7c16384c50162099a023c77301ea2f9402c8be880632fb4144874f00ba05ec378400997d60edc1438063042216f43678be3008e0e3452e800910762bf45f4899f03e900260318beb076e0a1c10885bd0d46240404f86cf1266011c0c685950b86002452e838d17c60ca4024800317da03840fc8be900d617b40de81d304ea00c4032853080632fb45f583b701c20e94289809305460a6c03382f900fe01c41738449018e00c404cc0af0c31019659380648013000c5f68beb076e0a1c03182110b7a1a8c5f18049095200245f4405986a62fb402d8637050a0524074806d0e3d00565f5828700c608444808be300062fb4024809f076e16f450089fd00b20ca435186cf01c2026c2798015025e1da42c5816f0af61d544b3406380062fb45f7805900922f8c279832901c2018a03ec04901d901365f6839b082a1022024c04917d2000c0c68050809302845f1825317de026c19c80b70092007c0ca86cf031a239400a4049949610c41298bef17c602dc5f4800317de026c19c869f17da065403e86cf0c6e0e9408d87828013186c0fc80908007000c004816517d100265f48099009a00245f186a9031a0ce41db828700060274049809b17de08ec1358a5d0422012448c80d514de16f436786a3018613243aa80f501ee259c3448979161a096c420863b06e605ac07d4099919a0134050818d17c60ce41db82870006026411d826b04e62974108896d0092246406a85bd0d9e057412682290556022c3518a7b0d52063419c84c90eaa03d44cf81910d1213a44bc81f707d22c340d188f112be0f7c30186db016a084c10a8a0c81332f8c5f7869f0672000c067820904061b3c5f7869f17c60ce400189890132035427982bb147e1a4450a8060813300240268209082e2f8c0508bef0d3e09c431f818d122e399c70287291ca6035c16886a91e32000c7cb82c508da1bec3318099014612fc3d68226819f02dc234855f006e0402061c18d01162f8a051cbef088a3d947f38f191fae2f8c7ba87750ea2068403781fc81331a7c5f18339038211d435b8179075203644a5400397c62f94001827717de0ce404d80cf01462fa45f28a7d04ee2fbc3cf8be3043a000c04d804d06720a1c1db88f705821a7c0de809908de03fc356864903522fbc04d8339031a0bd43b189130496030a067c64917d5030e1b9896881472f9453e827717de1e7c5f1821d067206340658be90d9606f434a404d97d22f8c02680a304ae03b4081825317de030c0a9827d045608e45f280cf06de0dda061c9dd0147013404b8b2710762f8c11f80f910721d3c5f48be500ba03b41a9822304a60ca45f7809b0d3e02fc40c8bef01360bd4513896906de29dc514885d07062242026cb2710762f8c0bf832902262f8c41d825717d21b3c0bf87330efa028c13b804c814720ec12b829117d2028c367817f0e661df459f820314362f8c5f280d502ca0d4c407824d0dfe088409c810d17ca145c11f8839051e01744c780e70482) (q (ReplayFast.packedGroup 6 0x865f183291ec60744500877112cd00165f1800301a6012c0108be304be00e40024021803e006c02f40119e5a0cd47cb819d1332008c459811511da013c04081d1048900365f1800d0dee2fa40018794801f2f8c3978187041d00365f48be30006007c52e800d01a6006c0ea83530f2a270c028817500ae0a64005822106fa0082006cbe301a6006c5f5828703ba00341b78be906a6000c05d80510d9e098c2de86a3033d0036076801f003629745f4861317c60044007800d06a621a200acbe317de026c194869f002a06ac033401f97c600cc004801f0006098c62580bb17d1007e5f18027003600cc5f58287001216f435186f718962fbc06983290136007c1b78a2900ae184c0168035044221340128756805b2f8c5f78329013606bc36780d3044a019c05f808b0d5e11cc1d48483028200b408b402797c62fbc194809b003600cc5f5828701a21b3c00485bd0d461bdc62580d30006007c1b78a290bba184c02e8be30652009c33f405d8116163c04a8be880672f8c00480030f2a2fa200fcbe300122fbc00184ad044a026c00d8329003e2f8c00480d300060ca400d813506320d4c5f4401f8d3e06bc11e80cb0712221421b80bf0fb22fa45f181db003e034c1a9879500aa21a436781050ba200cc4ad40218042007402e401597c600245f7801b012e005426e405d8bbe1c6a028cbe300360ca409a831c803f2f8c06986ed06ae0c4a00dcbe917c6025c1088bef013600241948beb050e1a7c049824b0206102c0c582a100de0144131809900ba006c11f80550f9626245f2837b10421fdc1b9401b97c6025c31f82110126062c5f7869f0652026c15080830172289c00d862700e6093c004801f047a075439783830a5a204c2fc84fb024a15bc485409997c60ca404b821117de026c049818b0d3e18fc513801b0c4e020c03980b9049e0a84004823d03aa02645f1821117de025c34f83290136024c1508263031618fc513801b0c4e020c039840b0012040c11e81d500062fac143823f01ba262441084470c0a181c37682f7192208c430e811c81331cbc1c1852d102617e427d81250ade08c2049c093031902565f18be5001602ec11082790199024e108863f17c6025c5f7869f0652289c004860110b60ea41108473106a040406e80370cfd0246104802e81172f8c194809b044a0e0c03340578862145c52a404f809e05a402b4087829e07140608f62810b081c0ce400b80162f8a040c19b0312082c03c407f95662fc201bc03717c5008e0af802280fb070c5f14079833202f45f740779ca62a4c0b6815a808f20ec0234071839e0212034c0d3029501967ba880d0e25018e543817080c32a4c0af405997da024c04680870441015e7ba80ef02ad01260b0893102e1011e0178be8807b18dc052803b8c360242018c9ef140216f2017c00300572f8c0508031031a022c0de8339052a00ec5f287ef0176034c1a68beb050e00ac371802f0042024c053803d0c4e143428e817d0c1215a2017c6ef0dc600c40c6829504c60a1c2de86a3024e1b3c5f18be50116132407a80470e5e13941e4402b814200c40de8be300762f9405d861b04be063414a8263069a2fac14385bd0d46049c3548f191ca6381439480d705a23a4c1908d9104da11b44db87510d9e399c06987ef0f9a022c19c8f9714ba14142188d7f05b2151407288ad007a132407a802f089606345f1808b0d523c647eb85f100562ca44cf8191012a265c0bb84bd07120b0c7b1854f02b6060c099402f805e267c1e4809503e21cba023c18d17c6022c264844b015600bc069833903e2031411386a5012a12140cb81230372267c421827b145100f6050809300ee057403888c8807700c405488cd17c600ec5f680a1148e2fac1438031031a0a5430d8339007a024c0ae8237040601fc03881e10f6624240718618807b2f8c01d8bed0d9e063404581bd0672132401e889d063613945f68637043e0a2a01ecbe30bda18dc30d825f0d9e1cbc398844907420e4c0eb8226807700c411b8203025100c65f7813d001100be5f18b290eaa073426440239eca2fbc222817080172f941a9818e800708dc1018002801308245f18023007a025c004833917de026c005818d0d3e04040d5806709ae01e414d4023812e00245f1833917de026c005818d0d3e040414d82c108e604ac27d850100462fa45f18339012e1a7c04d818d05360b6c0de803080472fbc5f18097031a1a7c004800b013606ac19c8067020211cc01182c1053601e4017800117c600ec5f187d904560af44ee80f905262fa201dcbe501a62f8c110814909dd00be04a8be8804709c408380150d9e0daa004cbe317de03740118bef0412037c5f48be301360ce40e480dd0d3e00dc004823f0c262624101400997ca01541a986cf005e240c414823500c2132404088470e660022018c0970d3e06345f18339013601cc100860917d215bc5fd86350a65008e53282048017002c0ca40158e8a026c19c82630c9204640684003910e000a005cbef086a2f8c5f7869f01360ca4005863f0d9e080c11b802f002a1ecc5f28023006e1fac33f845d06b20dba011cbe317de025c3a2825d017d005604b874504aa2fac143869f031a026c1948a4d016e28a410287d70ed201dc08084d6801718fc5f180e101ba034c5f2818d007500260a38b0c8007) (ReplayFast.packedGroup 5 0x2fa470c81b30586153c04280231166003478c80790efa054431b8248801b23b408a85df0f2900060008be8801702341504001800a006c5f5886b0316000431580c90d9e1a8c2e280470b2a2ca431c877c8003000431b805b06a600140058be304be061a005c1270b8a065c1068071002601d2000cbe30002097c0c3400197c600141a980d3003a2f8c79680970f863a4c0028beb003621ac0c58fd7001a399c72987ad05a6092c1438001037a02ec13186cf024e16f4351802f0b8a065c51d859506b20dac78c874300322ca40628f630ac60c8424b86fb0b6e35fc3348e1902e61dd44a38639002206cc0fe801700c60b0c03c8249001500760e789c300aa100c1194013874214fc08f400f97c600ec2248378801b2fb400286370d9e049c3be400597c6034c00d801f001a00145f6800f17d20d4c02d802d002615fc00e861b06de10e40a28685015100765f18beb003621ac00e84bd02ee3c647eb8f2f17da025c72983291cce00bc31b861b07362c9c079840908461bc43798d7f00861d3c4cb854d05a6035c50586630cd200c45f1832900b2134408740319f2e02a4001868902123a4c48f86fb136e02cc4a3895714021dbc5498f6307da04ca016cbe3000a2fb45f4805b0036003c069802d06c600c426a803f044218dc01e804d025a0eb2018cbe3000a2fb45f481cb0a422f8c00e800517d20d4c069806c805b2f8c5f4800500d22fb2013c0db041d00962248392802710c428d8504801f2f8c5f480030fdd00160028be8801707141958114800b02446bf8be3001a009400f800f01d608dc5f582870036098c2de86cf000a3c6408580971ca6399c0b9866300063a4c4db87511c3200643a1886b1fae158c0b180110ada06cc0d688ad0026268c3bd82c30a9e01dc030800a8027001400f800f164e1bc4423400b97c63c642a78b2700fe158c1a980d30016009c0ec8021049a004c04082210656121c08a849b038a04fc1244027809e0cac08a88ed010e3e5c12484e50c6e22ba008c8370251003e002800d003e38643a1817f143609fc59f82030022003c094807c801f2f8c00c80031d26058c04b8e53035a399c4cd80d30586003c131804a80232fac73e8e7f118a009a007cbe3000a3c64006810b012e394c00f81730cc6000c74989b70ea2158c456854f00c22c9c012820300fe18e413f817f17d6006c435861b1fae0d4c06982870b7a1a8c0078f190216025c72981730cc61d445938beb10d63f5c1438f6303a20084018869d0021003e0098081065604540de818d02b223b40e28f970492139409487b103ce01ac0f8800e804f2fac2b5851f03c900960018be30fdd))) (q (ReplayFast.packedGroup 4 0x2c2de82291232038473380011b1e28d40d38be50652144c0018e930642004c59380111e5e080c52e88cd001a1b3c11b89b70f660e9430d8637011e038c3a88957130a294c3be801700022f94076801b00122fac143800b046e1ecc4c28a7f0b7a23bc1d286cf071e07847ba8f2f0a263c647eb82291232363c51a80971ca6058c73386e30dde13940038411080e1d6c029880d00ca012419581150a7a3de41f6876f128e1bec70c84f6802f18341ba872f0e621e4c1cf8025080e0e3411082c70d12091c0a189c509761e740888736802300440aa8137028500460088202802703b40048beb050e006c00585bd11de00aa008c00117ca03b40948008801b025c72980011b1e28d406b816308da386427b400b97c6098c5f5821904360edc076800117ca2fa444e886b005e08dc15e800b01da2fac00482370002086c0948be480172fb40f684e5132a1d02002cbe3012e0ca412f800a80032f8c002801b012e0ca40008bef0012026c466869f054202e404181350d9e09444994001919a1b3c0008005001a094c48d85c5046e06945f4802f032e2c9c31c83de801b2f8c0028beb0002246c2e2809703163f5c0018e931f2e399c72987ad05a6006c14385bd0d461b3c51d89331afe3c642a680a90642035c0848a0b0df626dc4a38751115a) (q (ReplayFast.packedGroup 3 0x160018be317d60a1c00d800b0b7a0ca40038f63013606bc27986a301c210d40068323095a12a401480050ef10036076800917d60a1c00d800b0b7a001c5f4801317c603845938020800f2fa45f180ed00122fac143801b001616f40008be50652001c27a86a90952186c11b82030f66003c5f68a7d14ae27ec3f882bd028600440204007800e00345f6400f97c603b45f582870036002c101800117ca08dc3d980090b7a23bc35186cf1186186c25486a90652144c14683a5001e022403d808d11820af402280408023010c11f8026801b03b4004800117ca09cc3dd87bf13b9001e5f18f1901da00245f582870036) (ReplayFast.packedGroup 2 0x17d22f8c0008003069600141d581bc800b00145f782590002000c5f48a46800b2f8c00080970652026c12a89708003001c002800117ca02a40044007800e00140008be50036002c5f68a7d1495002e00380050036002c00a8a5d1499002e5f18be901ba00dc0dd400780022f943df87bb0285))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000808080024000000400010000000000400a0008000000820200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000808080024000000400010000000000400a0008000000820200000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000808080024000000400010000000000400a0008000000820200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 59, 87, 101, 103, 114, 156, 174, 202, 205, 219, 227, 235, 250] 0x4000808080024000000400010000000000400a0008000000820200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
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
    exact (j8.mp hpred)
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 113 ≠ false
    have hv : Q7.OrbitH7.ext p d 113 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j9.mp hpred)
