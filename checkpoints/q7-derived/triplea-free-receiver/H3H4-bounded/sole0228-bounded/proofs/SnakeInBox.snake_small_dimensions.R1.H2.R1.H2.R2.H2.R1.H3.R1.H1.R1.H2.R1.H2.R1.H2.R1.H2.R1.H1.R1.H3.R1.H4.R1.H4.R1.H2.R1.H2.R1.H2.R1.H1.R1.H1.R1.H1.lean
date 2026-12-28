import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1857032aa)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xba16c2981b) (leaf 0x1f23643c859))) (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19222443885) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0x19e32c6388f)) (.fork (leaf 0xfe1c43786b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x1c62cc51883) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x202304588a1)) (.fork (leaf 0x1c619c32863) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e23bc768d1)) (.fork (leaf 0x16e25c43817) (leaf 0x11361f43c)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xf21dc34859) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x5b036)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1458da)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1f62ec5983b)) (.fork (leaf 0x1be1842f857) (leaf 0xb0559232))) (.fork (.fork (leaf 0xe21041882d) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1a625c4a893) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1be3646b8d3)) (.fork (leaf 0xfa1e43a865) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x1ce2a453827) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b232462849)) (.fork (leaf 0xf21a432829) (leaf 0x120810))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x1ba2744a81d) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xce0dc13807) (leaf 0x1141df)) (.fork (leaf 0xfe1dc3785f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x19e23c2780f)) (.fork (leaf 0x1762dc59833) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(inc h 60 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [44, 60, 108, 124] (by decide))⟩⟩,⟨⟨(up h 22 [21, 18, 6] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 120 [119, 118, 104] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(prev h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 47 [48, 43, 111] (by decide)),(inc h 0 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 56] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 100 [98, 108, 36] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 51] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x1f22e45a899)) (.fork (leaf 0xc21742681d) (leaf 0x1722dc548a7))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d239c648a9)) (.fork (leaf 0x19a2744688b) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1e238468851)) (.fork (leaf 0xe21bc34851) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x2023f47a8ed)) (.fork (leaf 0x16a2b452885) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1ca32462885)) (.fork (leaf 0xee1a433863) (leaf 0x11e88c))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1fa3846e89d)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xe218428849) (leaf 0x1201c02803)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1822fc5b83f)) (.fork (leaf 0x1c21842f851) (leaf 0xb6d662ca))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fa3c47686d)) (.fork (leaf 0x16a25449885) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1f23846c8d5)) (.fork (leaf 0xfe1e43b837) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0x1da334658c5)) (.fork (leaf 0xe21b43582d) (leaf 0x122814))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f23a45c879)) (.fork (leaf 0x1c23045089d) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c234450861)) (.fork (leaf 0x14624c42883) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0xb215c24819) (leaf 0x1762ac1d82b)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x1706d95b0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 98 [100, 114, 66] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 95 [96, 91, 31] (by decide))⟩,⟨(up h 48 [47, 40, 112] (by decide)),(prev h 1 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 124 [116, 92, 60] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 112 [104, 80, 48] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(cycle h [21, 29, 85, 93] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(prev h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x2b3)) (leaf 0x1722dc54899)) (.fork (leaf 0xfa1842e85b) (leaf 0x19a31446885))) (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ee39c718a7)) (.fork (leaf 0x15226444809) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x1a233464851)) (.fork (leaf 0xfe1c43784f) (leaf 0x124898))) (.fork (.fork (leaf 0x820fc18821) (leaf 0x1181fb)) (.fork (leaf 0x16a2b4548a5) (leaf 0x12d6534a4))))) (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x400608be1782e058040)) (.fork (leaf 0xd219431845) (leaf 0xbe57523a))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1e23b4688b1)) (.fork (leaf 0x14226444819) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfe1f43d86b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xc214426849) (leaf 0xf3)) (.fork (leaf 0x1622bc5388f) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1be1fc2f857) (leaf 0x11a884))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1a62cc4d893) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ee35c69897)) (.fork (leaf 0xfa1d432835) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1d22c4548a5) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d633c668cb)) (.fork (leaf 0xf61b435863) (leaf 0x121812))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1f23d4748d9)) (.fork (leaf 0x17e27c4d88f) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c23746c861)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x14226410819)) (.fork (leaf 0x1722d452835) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(start h 1 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩,⟨(up h 46 [45, 48, 62] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩⟩,⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(bitC h 60 1 5 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 4 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(up h 120 [118, 104, 88] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 47 [43, 63, 111] (by decide)),(pinD h 1 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [82, 88, 116] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 112 [110, 108, 48] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1ba1f42e81d) (leaf 0x1fa3b46e8cd))) (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1f23c4748a9)) (.fork (leaf 0x19a2b44e88d) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1b2354698c5)) (.fork (leaf 0xe21a428831) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0xca12422805) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe21a433849) (leaf 0xc4581300))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1422744d81d) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1fe3846f8db)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xf0dda3b2))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xb21240c809)) (.fork (leaf 0x16e2d459893) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x118a2f)) (.fork (leaf 0x1c218428821) (leaf 0xb956b2d4))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3d83c0768ea1c83305606c)) (.fork (leaf 0x1aa2744a885) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f236464899)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0xe55c3250))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x2023f4788e1)) (.fork (leaf 0x1762b45582b) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1da3344684d)) (.fork (leaf 0x1da1f43886d) (leaf 0xd259d338))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x1c62ac528a3) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1da3a4728e3)) (.fork (leaf 0x3104a08c11021441004) (leaf 0xfa5ed25c))) (.fork (.fork (leaf 0xc216424819) (leaf 0xc216428849)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 46 [62, 14, 110] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 56 [52, 40, 24] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(prev h 18 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 48 [40, 16, 112] (by decide)),(prev h 2 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 118 [117, 120, 114, 102, 86, 54] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 54 [56, 62, 118] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 21 2 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1578fe)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xb614c2581b) (leaf 0x1f23a43c869))) (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1922a444885) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x1e2384688cf)) (.fork (leaf 0xfe1c437867) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x27c2f82003f0740d81701e) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x15229451885) (leaf 0x12c6514a0))))) (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x400608bc1702c050040)) (.fork (leaf 0x1c619c31823) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e23bc58871)) (.fork (leaf 0x1b22644b819) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1f636c6989b)) (.fork (leaf 0x1f21e43a869) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc3)) (.fork (leaf 0x1622b44682d) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1be1fc3085f) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xe210418829) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1a626c4b893) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xf21d432835) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x1622a453889) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0xe21a424829) (leaf 0xca58d240))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1f23dc74879)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1c237c6c8a1)) (.fork (leaf 0xfe1bc2f83f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1322540c815)) (.fork (leaf 0x16a2cc52835) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(pinD h 62 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [52, 60, 116, 124] (by decide))⟩⟩,⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(up h 104 [103, 112, 120] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 15, 95] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 120 [119, 88, 56] (by decide))⟩,⟨(up h 76 [75, 108, 12] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 47 [48, 63, 111] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 56] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 112 [111, 108, 80] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x1f22e454899)) (.fork (leaf 0x1ba1842e81d) (leaf 0x1822fc5c8b7))) (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1f23a4728c9)) (.fork (leaf 0x15a27446885) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1b635c69853)) (.fork (leaf 0x1e21c437831) (leaf 0x12581a))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x1ca2d452885) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ca33462845)) (.fork (leaf 0xde19c31827) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x1fa3746a89d)) (.fork (leaf 0xfa1d43685d) (leaf 0xefdd8256))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0x11221404805)) (.fork (leaf 0x1e2304588a9) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0x1c21842e821) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x1da394668ad)) (.fork (leaf 0x16a2644a885) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f23846c8c9)) (.fork (leaf 0xfe1dc33837) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023fc708c1)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1da3446688d)) (.fork (leaf 0xe21b43284d) (leaf 0xd159b244))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1c230450899) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x1ca38c51863)) (.fork (leaf 0x3105209411822042804) (leaf 0xf8dea3d2))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1ee2dc59837) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(up h 92 [84, 76, 124] (by decide))⟩,⟨(up h 46 [48, 14, 110] (by decide)),(cycle h [91, 92, 95, 96] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 56 [55, 24, 120] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(inc h 18 2 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 48 [46, 16, 112] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(prev h 20 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x2bb)) (leaf 0x1822e45a899)) (.fork (leaf 0xc21742a84d) (leaf 0x1722d44c895))) (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x19623c45883) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e234466851)) (.fork (leaf 0x1de1c43782f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x16a2a452885) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ca334648c5)) (.fork (leaf 0xea19431825) (leaf 0xc057923a))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x17627c4e89b) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1fa3846e8d5)) (.fork (leaf 0xfa1ec3583b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xc214426811) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x17e2bc5388f) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x1822fc5d83f)) (.fork (leaf 0x1c21842f85d) (leaf 0xb4d622c2))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x13225449885) (leaf 0x10c611420)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1b235c64899)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1921a424809) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x1622a444829) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b63346584b)) (.fork (leaf 0xde1ac3182b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f23d45c879)) (.fork (leaf 0x1c23045089f) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x1521a414809) (leaf 0x1c236468861)) (.fork (leaf 0x14621c42883) (leaf 0xf6de625a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1c628c31823)) (.fork (leaf 0x1ea2d44a835) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(start h 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩⟩,⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 55 [56, 23, 119] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 4 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 110 [112, 106, 126] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(up h 95 [96, 93, 31] (by decide))⟩,⟨(up h 48 [47, 46, 112] (by decide)),(prev h 1 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(prev h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [52, 4, 100] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 84 [88, 68, 20] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 124 [122, 92, 60] (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [4, 52, 84] (by decide)),(up h 112 [108, 104, 48] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(inc h 20 2 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x1be1842f85b) (leaf 0x2023f47c8f5))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f23a454869)) (.fork (leaf 0x1a22444788d) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ba35469895)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x16e2a453887) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x19231c43847)) (.fork (leaf 0xf21c434865) (leaf 0xc6d8630a))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ba2844e88d) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fe37c6b85f)) (.fork (leaf 0xfe1ec3785f) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0xb215429845) (leaf 0xda1341680d)) (.fork (leaf 0x1762d459833) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1822fc50841)) (.fork (leaf 0x380400610bc1702c020) (leaf 0x11c888))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x16e2644b893) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x1ba36c698cb)) (.fork (leaf 0x10c177) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2023e4708c1)) (.fork (leaf 0x1762ac4582b) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x1320640b815) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfa1b43282d) (leaf 0x123896))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x1c62cc538a3) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x1560ac1180b) (leaf 0x1da394718a5)) (.fork (leaf 0x18e23c44887) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xf216424819) (leaf 0xe21b42884d)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 47 [48, 45, 111] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(up h 96 [95, 80, 32] (by decide))⟩,⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(pinD h 3 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(up h 85 [93, 69, 21] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 76] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 5, 85] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x188f0a2ac)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xf617c2d853) (leaf 0x1ce38c33863))) (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x15226444885) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0x1a233c668c9)) (.fork (leaf 0xe21bc3582f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x15a2a4528a3) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (leaf 0x11e0440780b) (leaf 0x20230458841)) (.fork (leaf 0x1c619431823) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e23bc688b1)) (.fork (leaf 0x1422644b895) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1f636c698cb)) (.fork (leaf 0x1f21e43b859) (leaf 0x1298a2))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x60040)) (.fork (leaf 0x1da2c4568a5) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1be1842f84f) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1a625449883) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ee3646b8d3)) (.fork (leaf 0xfa1e43a835) (leaf 0x12689c))) (.fork (.fork (leaf 0x10c145) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x1d22a4538a5) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0xf21c434829) (leaf 0xc958b240))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f23dc7a879)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1c237c6e8d9)) (.fork (leaf 0xfe1dc2f83f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xea15429845) (leaf 0x3a06c0a813)) (.fork (leaf 0x16e2cc49833) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(inc h 61 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩⟩,⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [8, 5, 71] (by decide)),(up h 96 [88, 128, 32] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 120 [119, 104, 88] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [48, 39, 111] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 112 [111, 110, 108] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(up h 89 [91, 73, 25] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e02403803) (leaf 0x1f23045c8a9)) (.fork (leaf 0xfa1842e81d) (leaf 0x1e23a4588a9))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e23a4728c9)) (.fork (leaf 0x15a2744888d) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1b635469853)) (.fork (leaf 0xe21bc28831) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x1ca2b452885) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1aa33462885)) (.fork (leaf 0xee1bc33863) (leaf 0xc257d23c))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1b62744d81b) (leaf 0x119e2c26e)))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1fa1f43d86d) (leaf 0x12b826))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x3205404805)) (.fork (leaf 0x1822c456831) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x17e2ec5b83f)) (.fork (leaf 0xc21742c851) (leaf 0x11b886))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x16a2744c895) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0x1b235464899)) (.fork (leaf 0xf21dc2b837) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x1da3346584d)) (.fork (leaf 0xda1ac2682d) (leaf 0xd0599244))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x1c22844e821) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ce39471863)) (.fork (leaf 0x14621441803) (leaf 0xf85e93d0))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x16a2cc1a833)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 1, 7] (by decide)),(up h 92 [96, 84, 124] (by decide))⟩,⟨(up h 46 [48, 62, 14] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 56 [55, 40, 24] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 98 [102, 106, 66] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 5 2 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 30 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 48 [46, 44, 40] (by decide)),(pinD h 2 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(prev h 20 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [25, 26, 89, 90] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03404805) (leaf 0x2b7)) (leaf 0x1f22e45b899)) (.fork (leaf 0xba16c2681d) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x15623c4688b) (leaf 0x1005f925e)))) (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x1c234466891)) (.fork (leaf 0x1de1fc3886f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x12de544a6))))) (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0xea1b432863) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1e23a4688b1)) (.fork (leaf 0x1b226444819) (leaf 0x11662526c)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fa3746d89d)) (.fork (leaf 0xfe1f43d83b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xa213424811) (leaf 0x2702e03c04005006)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x107109) (leaf 0x1822fc5d89f)) (.fork (leaf 0xc217c2e851) (leaf 0xb4561234))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x10be10266)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1f23846c8d7)) (.fork (leaf 0x1ea1f43a835) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1d22e4588a9) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1d636c668cb)) (.fork (leaf 0xf61bc35863) (leaf 0xccd92242))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f23d46c8b9)) (.fork (leaf 0x1822844f89d) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0x1c237468861)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x12d82a))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xc21741081d)) (.fork (leaf 0x16a2944a835) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 34] (by decide)),(start h 3 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(inc h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 76 [68, 108, 12] (by decide)),(inc h 29 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 3 (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 48 [47, 46, 40] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 26 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 108 [107, 112, 124] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 84 [88, 92, 116] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 124 [122, 108, 92] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(up h 112 [110, 104, 48] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xfe1842f85b) (leaf 0x2023e4788e9))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1f23a4648a9)) (.fork (leaf 0x11518d) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1b235469895)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x16e2bc548a7) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ae32463847)) (.fork (leaf 0xf21a433849) (leaf 0xc5d84306))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ba2844e895) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fe3846f85f)) (.fork (leaf 0xfe1ec3b85f) (leaf 0xf15db3b4))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x11e22c0780b)) (.fork (leaf 0x1762d4598a3) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x1822fc58841)) (.fork (leaf 0x380400610bc16028020) (leaf 0xba56d2d8))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0x1f23644c859)) (.fork (leaf 0x106a0b) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x2023f4708c1)) (.fork (leaf 0x1762bc5582b) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1da1c43684d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x1c629451883) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x3105209411822042882) (leaf 0xfadee3da))) (.fork (.fork (leaf 0xf21842c819) (leaf 0x19a32c2684b)) (.fork (leaf 0x1ee2dc53897) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 47 [48, 45, 63] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(prev h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(up h 96 [95, 88, 32] (by decide))⟩,⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(prev h 2 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(up h 108 [124, 76, 44] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 98] (by decide)),(prev h 21 3 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 91 [83, 75, 123] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x158880)) (leaf 0x1822e45b899)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x19231444885))) (.fork (.fork (leaf 0xda0c416825) (leaf 0x1de39c718a7)) (.fork (leaf 0x1922a448889) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1e2344668c9)) (.fork (leaf 0xe21bc3382f) (leaf 0xd65a5246))) (.fork (.fork (leaf 0x10b13f) (leaf 0x10f1fb)) (.fork (leaf 0x15a29451885) (leaf 0x12ce524a2))))) (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x400608be1782c050040)) (.fork (leaf 0xda1a432863) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e23b4748b1)) (.fork (leaf 0x1b22644a819) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fa3846e8db)) (.fork (leaf 0x1f21e434859) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xe214427849) (leaf 0x6604c)) (.fork (leaf 0x1da2b44682d) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1be1fc2f85b) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1621c418829) (leaf 0x1d638c658ab)) (.fork (leaf 0x1a62cc4b893) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1ea1e43a835) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xce12423807) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d22a453889) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xf21a424829) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1f23dc6c879)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0x1c237c68861)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x13225c0c817)) (.fork (leaf 0x16a2cc4a835) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(pinD h 63 0 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩⟩,⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(up h 76 [74, 108, 12] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 110 [109, 112, 126] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 47 [45, 63, 111] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 24 [20, 56, 88] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 58 [60, 26, 122] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 124 [123, 108, 60] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(up h 112 [111, 104, 48] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x17e2ec5989b)) (.fork (leaf 0xfa1742a81d) (leaf 0x1a2334648c5))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1d2394648a9)) (.fork (leaf 0x13a2344280d) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1b634c49853)) (.fork (leaf 0x1e21c436851) (leaf 0xdadae24a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1161a5) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ae33c648c7)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x1422744d88d) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fa3746685d)) (.fork (leaf 0x1fa1f43a85d) (leaf 0xf05d93b0))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x9a11406805)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15aeae55a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0x1101bf)) (.fork (leaf 0x1c21842c851) (leaf 0xb85692d0))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fa3b46686d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10f617268)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f23846c899)) (.fork (leaf 0x1ee1fc3b837) (leaf 0x128820))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x2023f47c8e1)) (.fork (leaf 0x15a2ac5182b) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x1da3346288d)) (.fork (leaf 0xfa1c43684d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x1c230450891) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ce38c51863)) (.fork (leaf 0x3105209411021441004) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xa213424845)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 56 [54, 40, 120] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 110 [102, 126, 46] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(prev h 18 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(bitC h 30 1 1 (by decide))⟩,⟨(up h 48 [44, 40, 112] (by decide)),(prev h 2 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 27 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 80 [72, 96, 112] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x2bf)) (leaf 0x1722d454899)) (.fork (leaf 0xc21742a81d) (leaf 0x1822e450899))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13a23445885) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x1c234464851)) (.fork (leaf 0xe21bc36869) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x16a2a452825) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (leaf 0xa20840880f) (leaf 0x19a32462845)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x13a26c4981b) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1fa3846e8cd)) (.fork (leaf 0xfe1ec3583b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xe214426811) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1822c4578a9) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1822fc5b89f)) (.fork (leaf 0xc217c2c821) (leaf 0xb5d642c6))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x13a25449885) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f23646b859)) (.fork (leaf 0xfe1e43b867) (leaf 0x12781e))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x13ee764ea))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d63346584b)) (.fork (leaf 0xd618c2582b) (leaf 0xced96242))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023e45c879)) (.fork (leaf 0x1822844e899) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c236450861)) (.fork (leaf 0x14622c42883) (leaf 0xf75e73cc))) (.fork (.fork (leaf 0xf21842c857) (leaf 0xe21a418829)) (.fork (leaf 0x17e2dc598a7) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(start h 7 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(up h 104 [100, 112, 40] (by decide))⟩,⟨(up h 56 [55, 54, 52] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 16, 40] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 48 [47, 44, 16] (by decide)),(prev h 1 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 124 [128, 92, 60] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 112 [108, 80, 48] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(prev h 20 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x1f62ec5989b)) (.fork (leaf 0xfe1842f857) (leaf 0x119802))) (.fork (.fork (leaf 0x620b414811) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1622844888f) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ea35469895)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x16e2a453827) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1ce35c63847)) (.fork (leaf 0xe21a432829) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1181f7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1fe37c4f85f)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x12c828))) (.fork (.fork (leaf 0xb215429815) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1762dc598a3) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1822e4588a1)) (.fork (leaf 0x380400610bc1702c050) (leaf 0xbb56f238))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x114a27)) (.fork (leaf 0x16e25c49817) (leaf 0x112e1e26a)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1ba36c6989b)) (.fork (leaf 0xf21dc3a859) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x42004)) (.fork (leaf 0x1da2c4568ab) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfa1b42682d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1c62cc558a3) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ea394718a5)) (.fork (leaf 0x18e23c43883) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x1ae34c2b853)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 47 [48, 43, 63] (by decide)),(pinD h 0 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 8] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 111 [127, 79, 47] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 96 [92, 88, 80] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 3 2 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 28 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x15687c)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xbe16c2984b) (leaf 0x1ca38c32863))) (.fork (.fork (leaf 0xda0b415825) (leaf 0x1de3a4738e3)) (.fork (leaf 0x19224444885) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1de37c6788f)) (.fork (leaf 0xe21bc3584f) (leaf 0xd4da2342))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fe3ec758db)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1822c450841)) (.fork (leaf 0x1c61ac32863) (leaf 0xbc571238))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e23bc748d1)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1be36c6989b)) (.fork (leaf 0x1f21e43b869) (leaf 0x129822))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x5d03a)) (.fork (leaf 0x1da2b45582d) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x1f62ec5589b)) (.fork (leaf 0xfe1842f84f) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1a626c4a893) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b235c698c7)) (.fork (leaf 0xfa1e43a855) (leaf 0x12681c))) (.fork (.fork (leaf 0x107145) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x1622a4538a5) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0xf21c434849) (leaf 0x120890))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1f23dc7a8b9)) (.fork (leaf 0x1ba2744681d) (leaf 0x11f63746c)))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0x116a2b)) (.fork (leaf 0xfe1dc3783f) (leaf 0xf3de03be))) (.fork (.fork (leaf 0xba15429815) (leaf 0x3205c0a813)) (.fork (leaf 0x16e2cc51893) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(pinD h 61 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩⟩,⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 68 [66, 72, 100] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 96 [88, 80, 32] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 3 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 60 [59, 52, 124] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 47 [48, 39, 63] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 84 [83, 82, 88] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 124 [123, 122, 92] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(prev h 19 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(up h 89 [91, 81, 73] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1822e454899)) (.fork (leaf 0x1ba1842e84d) (leaf 0x1822e4588a9))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23c4748e5)) (.fork (leaf 0x19a2b44688b) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ae35469853)) (.fork (leaf 0xe21bc34831) (leaf 0xd95ab354))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x2023f4768dd)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1306594b0))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x19231442845)) (.fork (leaf 0xd219c31827) (leaf 0xc1d7c23c))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1762744d81b) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1fa3846e85d)) (.fork (leaf 0x1fa1f43d875) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xe214424811) (leaf 0x10a20c02803)) (.fork (leaf 0x1e2304588ad) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1c21842f821) (leaf 0x11b806))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x13a2644a885) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1f23646a8c9)) (.fork (leaf 0xf21dc33837) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x3a0580a914c29044028) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x1da3346588d)) (.fork (leaf 0xfa1b43582d) (leaf 0x122894))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f23645c879)) (.fork (leaf 0x1822844e821) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x12621441803) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xe21b41882d)) (.fork (leaf 0x16e2cc53897) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 92 [96, 84, 76] (by decide))⟩,⟨(up h 46 [48, 38, 110] (by decide)),(cycle h [84, 88, 92, 96] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 56 [55, 52, 24] (by decide)),(prev h 11 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 5 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 110 [112, 126, 46] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 48 [47, 16, 112] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(low h 84 [83, 82, 88, 68, 116, 20] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 124 [108, 92, 60] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x2b5)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xc21742d81d) (leaf 0x1d232454889))) (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1922a444809) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x1e2384688cd)) (.fork (leaf 0xfe1c43782f) (leaf 0xd75a7248))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x2023f47d8ed)) (.fork (leaf 0x15a2a452885) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xd219431825) (leaf 0xbed7623a))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1e23b458871)) (.fork (leaf 0x1b22844c819) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfe1f43d85b) (leaf 0x12a824))) (.fork (.fork (leaf 0xe214426849) (leaf 0x7f07e)) (.fork (leaf 0x17e2c45788f) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002403004) (leaf 0x1822fc5d8af)) (.fork (leaf 0xc217c2e859) (leaf 0xb3d60234))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1a62cc49883) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1c23646b8c9)) (.fork (leaf 0xfa1d42a835) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1622a452829) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x19e3346584b)) (.fork (leaf 0xda1ac3182b) (leaf 0x121892))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1f23d474879)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x1520a412809) (leaf 0x1c2374688a1)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xf5de43c6))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ea2d452895) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(start h 2 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 4 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 120 [118, 88, 56] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 20, 36, 68] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 48 [47, 46, 44] (by decide)),(inc h 1 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 84 [82, 88, 20] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 84] (by decide)),(up h 112 [110, 104, 80] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 19 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xc217c2d84f) (leaf 0x2023e4708d9))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1e23a4648a9)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1e21c428831) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x15229c51827) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x1ae32463887)) (.fork (leaf 0xe21a433829) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13a26c4a88d) (leaf 0x11d633270)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fe3846f8d7)) (.fork (leaf 0xfe1ec3b86f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x1322240c809)) (.fork (leaf 0x16e2d459833) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1822fc588a1)) (.fork (leaf 0x380400610b816028020) (leaf 0xb9d6c2d6))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1131ed)) (.fork (leaf 0x13a25442815) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f236464859)) (.fork (leaf 0x105177) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x2023f4788c1)) (.fork (leaf 0x1d62b45582b) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe21b42682d) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x1c62cc528a3) (leaf 0x128e4a492)))) (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x2904a08c11021441004) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0xe21a428849)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 56 [40, 24, 120] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(up h 99 [100, 107, 67] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 96 [95, 88, 80] (by decide))⟩,⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(prev h 2 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 108 [100, 124, 44] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x18c7112ae)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xf616c2981b) (leaf 0x15229444885))) (.fork (.fork (leaf 0x620b41280d) (leaf 0x1de39c718c7)) (.fork (leaf 0x15222442809) (leaf 0xfddf425e)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x1c2344668c9)) (.fork (leaf 0xe21bc3384f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x10613f) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x16a2b4528a3) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (leaf 0x11e13c0880f) (leaf 0x400608be1702c050040)) (.fork (leaf 0x1c61ac31823) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1e23b4748d1)) (.fork (leaf 0x1b22844c895) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1f21e43a859) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x64048)) (.fork (leaf 0x15a2944682d) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1be1842f81f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xe20c414811) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1a625c49883) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1be35c69897)) (.fork (leaf 0xf21d42a835) (leaf 0xdedb636a))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x1d22c4548a7) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x360680c918c31044048)) (.fork (leaf 0x1d21c434849) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f23dc6c8b9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x120e3a272)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c237c6c861)) (.fork (leaf 0x1fe1fc3785f) (leaf 0xf4de23c2))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x13a2540e815)) (.fork (leaf 0x1ea2d459895) (leaf 0x14d8ea)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(inc h 62 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩⟩,⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(inc h 22 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [8, 39, 71] (by decide)),(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 120 [118, 116, 104] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 47 [48, 15, 111] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 24 [20, 8, 56] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 124 [123, 108, 92] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 112 [111, 108, 48] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(prev h 19 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x17e2ec598ab)) (.fork (leaf 0xba1542681d) (leaf 0x1f23dc5c8b7))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x19a27446885) (leaf 0x104e02262)))) (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1ae34c49853)) (.fork (leaf 0xe21b434851) (leaf 0x12589a))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x3483905a0ac14a28842024) (leaf 0x13165b4b4))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x19a31442845)) (.fork (leaf 0xee19c31827) (leaf 0xc3d8023c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1422744d895) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1fa3746689d)) (.fork (leaf 0x1fa1f43a86d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x5a09406805)) (.fork (leaf 0x1822c454831) (leaf 0x157ea854e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0xc216428821) (leaf 0xb8569236))) (.fork (.fork (leaf 0x105133) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1aa2644a885) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1c236464899)) (.fork (leaf 0xfe1dc2b837) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x2023f47c8f1)) (.fork (leaf 0x1762b4558a3) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x1da3446684d)) (.fork (leaf 0xe21b43282d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1822844c821) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1d639c71863)) (.fork (leaf 0x3105209411821441004) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xb215424819) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x17e2dc53897) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 24 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 56 [54, 52, 40] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 82 [81, 86, 90, 66, 114, 18] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 5 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(up h 88 [84, 96, 24] (by decide)),(prev h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 48 [44, 40, 16] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(bitC h 24 0 2 (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x2bd)) (leaf 0x1f23045c8b5)) (.fork (leaf 0xfa1842e855) (leaf 0x1722dc4c897))) (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1962ac4788b) (leaf 0x1015fb260)))) (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e2384688c9)) (.fork (leaf 0x108a0f) (leaf 0xd85a9350))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x1fa3ec768dd)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0x19a32462885)) (.fork (leaf 0xca18c22825) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x1762744d893) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1c23746a89d)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xecdd23a2))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x790da1ac35061092)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x153ea053e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1822fc5b8af)) (.fork (leaf 0xc217c2c851) (leaf 0xb55632c4))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1e23b4728cd)) (.fork (leaf 0x16a2644a893) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1f23646b899)) (.fork (leaf 0x108175) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x1d22c454829) (leaf 0x13e6754e8))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1d63346588b)) (.fork (leaf 0xf61ac3182b) (leaf 0xce595242))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023e474879)) (.fork (leaf 0x1422744c891) (leaf 0x124641274)))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x2023846c861)) (.fork (leaf 0x10e21441803) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x15229c14827)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(start h 6 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨(up h 46 [48, 42, 62] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩⟩,⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(inc h 23 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 11 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(up h 126 [125, 118, 110] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 48 [47, 44, 40] (by decide)),(prev h 1 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 84 [88, 116, 20] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 124 [128, 116, 60] (by decide))⟩,⟨(up h 80 [78, 76, 72] (by decide)),(inc h 33 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(up h 112 [108, 128, 48] (by decide))⟩,⟨(up h 65 [66, 67, 1] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x1f62ec598ab)) (.fork (leaf 0xc217c2b84f) (leaf 0x2023fc7c8f7))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1de3b4758e3)) (.fork (leaf 0x14224447889) (leaf 0x108609264)))) (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1aa34c62895)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xca15422805) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x1ae33c63847)) (.fork (leaf 0xe21a432849) (leaf 0xc758730c))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x1422744681d) (leaf 0x11e635468)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1fe37c6785f)) (.fork (leaf 0xfe1ec3783f) (leaf 0xf25dd3b8))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x12223c0880f)) (.fork (leaf 0x16a2cc51893) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x2023045f841)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xbad6e238))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x14218410819) (leaf 0x1f63746d8d3)) (.fork (leaf 0xf21dc3a869) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023c4708c1)) (.fork (leaf 0x1d62ec5582b) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xda1942682d) (leaf 0xd3da0246))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1c629c51883) (leaf 0x129e4c496)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ea394718c5)) (.fork (leaf 0x14e23c43883) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1b216424819) (leaf 0x1aa34c2a853)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 25 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 111 [103, 127, 47] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(prev h 18 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 89 [90, 81, 73] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(up h 96 [95, 128, 32] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 3 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 48, 80] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x15787e)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xbe16c2981b) (leaf 0x1d638c35863))) (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1d239c718a7)) (.fork (leaf 0x19226444885) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0x1c2344678cd)) (.fork (leaf 0x1de1c43786b) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x16a2a4528a3) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0x20230450841)) (.fork (leaf 0x1c61ac33863) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e23bc68871)) (.fork (leaf 0x1422644b889) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1b634c6589b)) (.fork (leaf 0xf21d434859) (leaf 0xe8dca252))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x43)) (.fork (leaf 0x1da2c45688d) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xfe1842f81f) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1a62cc4a893) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b235c69897)) (.fork (leaf 0xf21d432855) (leaf 0xde5b524c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x15229c52829) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0x1d21e438869) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1f23dc748d9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x11fe3846e)))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0x1c237c6e8a1)) (.fork (leaf 0x1fe1fc3b83f) (leaf 0xf45e13c0))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1a624c29813)) (.fork (leaf 0x1762cc51893) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(pinD h 62 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩⟩,⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(up h 96 [80, 128, 32] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 120 [119, 104, 56] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [48, 63, 15] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(up h 84 [83, 82, 20] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 124 [123, 116, 108] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(up h 112 [111, 110, 80] (by decide))⟩,⟨(up h 63 [59, 31, 127] (by decide)),(prev h 19 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 89 [93, 81, 73] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x1f23045c899)) (.fork (leaf 0x1ba1f43085d) (leaf 0x1f23a45c8a9))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e23a4728a9)) (.fork (leaf 0x19a2744888d) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1aa34c49853)) (.fork (leaf 0x1e21c437851) (leaf 0xd9dac356))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fa3d47687d)) (.fork (leaf 0x15a29442825) (leaf 0x130e5a4b2))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1ca33462885)) (.fork (leaf 0xde19c31847) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17626c4981b) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x1ba3546689d)) (.fork (leaf 0x1fa1f43d85d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xe218428811) (leaf 0x9211404805)) (.fork (leaf 0x1822c454891) (leaf 0x1576a754c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0x1c21842e851) (leaf 0xb7567236))) (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x1fa3b47286d)) (.fork (leaf 0x1aa2744c895) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1dc33857) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x2023fc788c1)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x1da344668c5)) (.fork (leaf 0xfa1c436865) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x1822844c891) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x1d639471863)) (.fork (leaf 0x12a22442883) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xf21842c855) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ee2dc59897) (leaf 0x173ee05be)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(up h 92 [96, 76, 124] (by decide))⟩,⟨(up h 46 [48, 62, 110] (by decide)),(cycle h [84, 92, 116, 124] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 56 [55, 40, 120] (by decide)),(prev h 11 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 88 [84, 96, 72] (by decide)),(prev h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 48 [46, 40, 112] (by decide)),(inc h 2 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 9] (by decide)),(up h 118 [114, 126, 54] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [76, 72, 96] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 66 [65, 68, 74] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(prev h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a11404805) (leaf 0x2b9)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xfa1742d81d) (leaf 0x1422744c895))) (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1f23c4748e7)) (.fork (leaf 0x15623c45883) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1c234466851)) (.fork (leaf 0x1de1c43784f) (leaf 0xd7da834e))) (.fork (.fork (leaf 0x18210418821) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x15a2a452825) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0x1aa334648c5)) (.fork (leaf 0xea19431845) (leaf 0xbfd7823a))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xec5d1254))) (.fork (.fork (leaf 0xe21842884d) (leaf 0x670ae13c24045086)) (.fork (leaf 0x17e2bc5588f) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b109) (leaf 0x1fe3045f8bb)) (.fork (leaf 0xc217c2e821) (leaf 0xb45612c0))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13a2644a893) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1f23646b8c9)) (.fork (leaf 0xea1942a835) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x19214424809) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1d22c454889) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x1b63346588b)) (.fork (leaf 0xde1ac3184b) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f23d46c879)) (.fork (leaf 0x1822844f899) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x1c2364688a1)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x1422741081d)) (.fork (leaf 0x1ea2d452835) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 34, 66] (by decide)),(start h 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩⟩,⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 55 [56, 39, 119] (by decide)),(prev h 11 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 4 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 17 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 5 (by decide)),(up h 95 [96, 93, 127] (by decide))⟩,⟨(up h 48 [47, 46, 16] (by decide)),(prev h 1 2 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 4, 100] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(up h 112 [108, 104, 80] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xc217c2d81f) (leaf 0x2023f4788ed))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f23a464869)) (.fork (leaf 0x1622444788d) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ba354698c5)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xca13422805) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1ce32463847)) (.fork (leaf 0xf21a433829) (leaf 0xc6585308))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23dc5b877)) (.fork (leaf 0x1422744a81d) (leaf 0x11de34466)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x1fe1fc3d877) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xba1340e80d)) (.fork (leaf 0x1762d459893) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x2023045f8a1)) (.fork (leaf 0x380400610bc17028020) (leaf 0x11c808))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x1aa2d44a885) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x1be3746d8d3)) (.fork (leaf 0x108177) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x2023e4788c1)) (.fork (leaf 0x1762ac5182b) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1da1c43682d) (leaf 0x123816))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x1c62ac538a3) (leaf 0x12964b494)))) (.fork (.fork (.fork (leaf 0x760ac1180b) (leaf 0x1da394718c5)) (.fork (leaf 0x12e23c44887) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1b21842c819) (leaf 0xc21742884d)) (.fork (leaf 0x1ee2dc53837) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 72 [71, 70, 88] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 99 [100, 115, 35] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(pinD h 3 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [56, 22, 118] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 5] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x18ff182b0)) (leaf 0x1f23045c8b7)) (.fork (leaf 0xc21742d84d) (leaf 0x13a25446885))) (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1922a44c889) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1a233464891)) (.fork (leaf 0x1de1c437867) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x10ca17) (leaf 0x110a1f)) (.fork (leaf 0x16a29451885) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0x400608be1782e050040)) (.fork (leaf 0xea1a432863) (leaf 0x11d88a))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1e23b474871)) (.fork (leaf 0x1b22844c889) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1c23746d89d)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0xeadce252))) (.fork (.fork (leaf 0xe21842884f) (leaf 0x73)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xfe17c2b81f) (leaf 0x11a804))) (.fork (.fork (leaf 0x1621c420831) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x1a626c49883) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ae34c63897)) (.fork (leaf 0xfa1d432855) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1622a452889) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1b633c668cb)) (.fork (leaf 0xde1b435863) (leaf 0xcbd90240))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f23dc5c879)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x1520a413809) (leaf 0x1c23746c8a1)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xf55e33c4))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xc216410819)) (.fork (leaf 0x1ea2d459835) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(inc h 63 7 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩⟩,⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 104 [102, 100, 72] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(conC h 7 (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 120 [118, 116, 56] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(forced h 56 0 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 24 [32, 56, 88] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 124 [123, 92, 60] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 84] (by decide)),(up h 112 [110, 108, 80] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(prev h 19 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xfa1742681d) (leaf 0x1f23a46c8c9))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1f23c4748c9)) (.fork (leaf 0x19a2b446885) (leaf 0x105603404)))) (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1e21c436831) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13e8cc))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x19e32463847)) (.fork (leaf 0xf21c434867) (leaf 0xc458123c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fe3e47b877)) (.fork (leaf 0x1ba2844e89b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fa3744e85d)) (.fork (leaf 0x1fa1f43685d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x11e21c07807)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15b6af55c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1171bf)) (.fork (leaf 0x1c21842c821) (leaf 0xb8d6a2d2))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1fa3b45686d)) (.fork (leaf 0x16a2744a885) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x1f23846c859)) (.fork (leaf 0xee19c2b837) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x2023f47c8c1)) (.fork (leaf 0x1d62ec568ab) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x1da3346284d)) (.fork (leaf 0xfa1c43682d) (leaf 0xd259d244))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x1c629c528a3) (leaf 0x128649490)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1d638c51863)) (.fork (leaf 0x3105208c11021441004) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xf21842c849) (leaf 0x19231c24847)) (.fork (leaf 0x17e2dc53837) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(prev h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 56 [54, 24, 120] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(inc h 5 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 110 [126, 78, 46] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(bitC h 30 1 5 (by decide))⟩,⟨(up h 48 [44, 16, 112] (by decide)),(prev h 2 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 118 [126, 86, 54] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 54 [56, 62, 22] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x63e)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xfa1842e84d) (leaf 0x1622b4548a5))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f23a4738a9)) (.fork (leaf 0x15a2744688b) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e234464851)) (.fork (leaf 0xe21bc36851) (leaf 0xd8daa352))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x1ca2a452885) (leaf 0x12fe584ae))))) (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x1aa32462885)) (.fork (leaf 0xde1a433863) (leaf 0x11e80c))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1fa3e47a875)) (.fork (leaf 0x1762744d88b) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x1c23746689d)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1822c4568a9) (leaf 0x1546a1540)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1fe3045f8b7)) (.fork (leaf 0xc217c28821) (leaf 0xb65652c8))) (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x16a2744a893) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c23646a8c9)) (.fork (leaf 0xfe1e43b857) (leaf 0x12789e))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x19a32c4584b)) (.fork (leaf 0xe21b43584d) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f23a46c879)) (.fork (leaf 0x1822844e891) (leaf 0x124e42482)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x20238468861)) (.fork (leaf 0x11621441803) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x15a2ac1682b)) (.fork (leaf 0x17e2dc59897) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(finish h)⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 46 [48, 38, 62] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 104 [100, 120, 40] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(prev h 11 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(up h 98 [100, 106, 66] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 48 [47, 40, 16] (by decide)),(prev h 1 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 9] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 124 [116, 108, 60] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 112 [104, 128, 48] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x1762cc4d83b)) (.fork (leaf 0xc217c2b81f) (leaf 0x119882))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1da3ac718cb)) (.fork (leaf 0x340580a012223044010) (leaf 0x108e0a412)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1fe3ec7b87f)) (.fork (leaf 0x1ce2a453887) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1b2344648c7)) (.fork (leaf 0xf21a432849) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x13a2544681d) (leaf 0x11ee3646a)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x3bc3806f8da1ac3384f05e)) (.fork (leaf 0x1fe1fc3d85f) (leaf 0xf35df258))) (.fork (.fork (leaf 0xba15429845) (leaf 0x15e23c1780f)) (.fork (leaf 0x1762dc59893) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1822e450841)) (.fork (leaf 0x2003085e0b816028020) (leaf 0xbbd70238))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1e23bc768e9)) (.fork (leaf 0x16e27c4b817) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1be36c698cb)) (.fork (leaf 0x1f21e43b875) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x4e01c)) (.fork (leaf 0x1622b45582d) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a233c6588f)) (.fork (leaf 0x1da1f43682d) (leaf 0xd45a1340))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1c62ac51883) (leaf 0x12a64d498)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1ca38c628a5)) (.fork (leaf 0x18e29c47887) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x1b634c2d853)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 0 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(prev h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 127 [125, 123, 63] (by decide))⟩,⟨(up h 83 [84, 67, 115] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 100 [99, 104, 108] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(low h 111 [112, 109, 107, 103, 79, 47] (by decide))⟩,⟨(up h 63 [61, 47, 127] (by decide)),(inc h 19 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 96 [92, 80, 32] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(inc h 3 3 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 120 [119, 118, 116] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 54 [62, 22, 118] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ce627813397523142009c01302670adc099c2cd0267007c099c2cf02670af4099cd41026703d4099cd21026734fc099cd29026732a4099ccbb0267332c099ccdb026733c4099cd0b026733ac099cced02673384099ccd902673324099ccb90267329c099cc9f026704cc5bf40f5803e03d615580f584be03d615b80f5859a03d615e80f5859e03d600b80f581ea0b460ab82d199de0b4663f82d19a120b4664a82d19a460b4665482d19a0a0b4665d82d199d60b466658cda803f007c168c2cf19b9007e00f82d1857a333200fc2cd003f007c65e42cd856e0b361688cac856f0adc166c25f192d0ade15582b7859a3212155c24f05570adc635424f98c6093e1278c6482af055c688401380260aae16782ab857a0aae00f82ab85a20aae12f82ab859a0aae69282ab9a4e0aae68882ab802e0aae68482ab81ea0aae67782ab99ba0aae66682ab997a0aae65682ab992e0aae641815798ee055e5d98c7881eb344407acce101eb2f2467140179a22005e67b8017979a33e2009c013002f0b4400bc01f002f0b3c00bc2bd002f097c00bc2b7002f343400bcd0f002f33dc00bccf9002f055c00bcc97002f32b400bccbd002f333400bccdd002f33bc00bccf1002f338400bccdb002f332c00bccbb002f32a400bcc95002f005c07acc6b01eb31fc07ac0f518ed005e6318017802e31920abc2cd02af0adc0abcc8302af32140abcc7902af31ac0abc15718c9004e1558013859e004e15e8013803e004e168801384be004e1668013856e004e153801399e6004e67a801399c2004e66e8013999a004e65e80139956004e6568013993e004e64b80139906004e642801398ee004e636801380260bd66278c5485a3097c168c2d11931097e646825f84be323a155c2cf05570aac66f42cf99a20b3e0018cd285570af4155c2ab199d0af666082bd84ce330a155c01f05570aac65f401f85ee007e168801f995e007e658801f993e007e64c801f991a007e00f8c8e85570aac15ec2f719650aae15e82ab8556327215ec2cf057b0af464542cf85ea0b3e1678c7485eb0bfc17ac2f518c10bfe80e82ffa036313217bc2ab05ef0b4464d42ab857a0aae1558c88857b0b3c15ec2bd18e50b3e17a82cf859e317a17ad01b05eb406462542d185560b461668c8685570af4155c2ab18e10af616782bd857a3172167d019059f405c62442cd85560b3615b8c6e85570af4155c2ab18b50af680b82bda02a311a15bc2ab056f0a9c62c42aba02a0aae8098c44854f404c153d01118850a8e7f582a3971e3fa2005c00b1da90a860058ed2853f002c768429b9d9e002e5c38ec880130024005cc0700150a5e0048297980a002a003c009000f300c0054005800a001e5ff800685230014148cbfd000d0a16002828597f6001a13cc00904f32f640054003800a000e5e3800680030004001cbc1000509d60008275977e000a136c00104db2ef400142678002099e5dd800284bf000412fcbb50005093e000824f975e000a126cb91049b2e245cf424b971e092e5c38b9c84932e24124cb911735091e5c38247971e2e62122ca4d0015090e525800a84832924005423f948e002a11eca45001508ee520800a847328fc0054237947a002a11aca3b001508ce509800a84632844005422f941e002a116ca0d001508ae504800a8453281c005421d940a002a10bca03001508464fc800a841f27dc005420d93e2002a105c00b041727bc00441ff801607fe4f5800883fb002c0fec9e7001107ee4c4800683f3261400341f79306001a0f9c981000d078e4be800683af25ec00341d592f2001a0e8c977000d07364a780068397253400341c39296001a0e0c949000d06de4a380068367251400341ab9286001a0d4c941000d067649d8006832724bc003418b9202000a0c4c7970005061e37f800a830b1bf400541838df6002a0c0c6f9001505fe37b800a82fb1bcc005417b8dde002a0bcc653000d05d6326800682cb192400341638c8e001a0aec645000d056e321800682b3190400341578bee000a0aac4db0011054e26c800882a31354004414f89a600220a6c4ab001104f62548008826b129c004412d894a0022095c49f0011049e24c8008823b1254004410789260022082c4910011040e247800882030024080c48b001503fe00480ff8906002a07cc40b000903de203800481a7101400240c988020012063c3ff000902ee1fe800481670f5c00240af87a60012056c3d1000902ae1e6800481530f2c00240a787920012052c3c50009028e1e1800481430f04002409d877e001204dc3bd000902661dd8004812f0ee40024095800a02561da800681270014049c3b3000d024600280918762001a047c005011f0ebc003408d800a02361d6800681170014045c3ab000d02261c18000810f0e04000408586fe0002041c23500010206119800080f708bc0004073845a0002036c22b000101960c3800880c7061400440618306002202fc181001101760bf800880b705f4004405982b20002023c157000100f60aa8000806f054c000403582a20002019c14d000100c60578004805f02ac002402d814e0012015c0a5000900a60508004804f0274000402581320002011c063000100860308000803f0174000401d80b6000200dc0590001005e0198000802b00c4000400f805e0002006c0270001) (ReplayFast.packedGroup 6 0xcfc205c7a908171d7c205c05108170424205c40b02150cfe1d0833f8a6a0cfe239833f8b5e0cfe595822994da08a627a8b8c80231314008c40f00232e4c008c41b00232bd4008c43100230934008cb81002310cc008c7b1002300440e442179726085e5a782178872085e1d0847483932e4c0e4cb5b03932e040e4caad039309240e4c1b703932bc40e4c217039308a40e4c40d169d06de5c981b7970206de0db81c9835207263fd81c9845a2d3a008c40f00232e4c008c43100230934008cb8100232ab4008c01103931cec3fd4011970200465c980118836004657a8011881e00462188011849a004621980118f6600463d88011852e004657c801195ee00465ad8011955a00463f180118022072650f8af0838f053c0e3c1530a7900465c98011970200465568011980200461ff801192c200464b18011971600460bb8011809a0046085801182120046014801185a20046076801181ce004613d801184fe00460ed80118b1e004619f80118aee004600881c78392071e0e3843780c210de16a8437819210de07b847888672e4c219cb8108672ab4219c73b100110c65c98431970210c655683808837103c20dcb9308372d6c20dcb8108372ab420dcb550837106c218cb8d086310c4219c381049910c653b843194f610c626284278a7a109e5fc853688372d6c20dcb8108372ab420dc41b084f2004213c7af084f0934213ca77084f29ec213c4c5084f14f4213ca6d084f13bc599441b9702106e556841b845a106e1c0824c883305643ed440f9726103e5ad840f9702103e556840f95e6103e5aa840f94ea103e11a840f94f2103e262840f8a7a103e2778b32881b2e04206c801081b1fec206c7b10387070c124440b80520b42201cb9308072d6c201cb8108072ab4201caeb08072bb4201c40308172e4c205cb5b08172e04205caad08172d54205cc2f08172e2c205ca390817101c200440993620922203ca75080f29e4202c3a10a6d100e5c08403955a100e5ad840395da100e57984018702100650f824c87ff2e041ffc96707ff256c1ffc24907ff1ec41ffc6790ffd0ff61c083d98e7609321ebc67d0ffd0f565c983d5966a0f564e28b5287a709241e9c9b107a72bd45a943d1943e0f46515824c879f206c1e7c809079f2e141e7c2df17010f3616f83cd85f60cd21e5c4ef0a690f2655b83c9955e0f265c083c98ada2e4a1e2c90b17190f0e05f8280878313141e0c4c7077f183c3ae43bd884a2dfa1ddc72307771c2c12643b9807e0ede0628108876b151459943b38e2a0ece382824c8763108423b41a7834e086a1d7c597075f2c245c943ad84460eae0f283ab83da092a1ccc96f073325b41ccc969073304241ccc04d17150e5603e8b8c8713174c5c943878ef60e1e0f48387849a0e1e14b824a870b0f9c1c2c3dd048d0e0e2e88b9287032e041c0c73107031ebc400437f970a0dfe0b6888886eb05bc1bac17306e722245c2437195d60dc661a8ae886df403c80f400180023d2a1b6c0011e910dae0008f4681eb03d470a436781ea384a1b1c0f51c210d6607a8e0e8027004c6d140f381e6363a1abc0f31b190d460798d8a859b0b346b4434f859a359a1a6c2cd1ac9007e00f8d54856f0adc69c42ab8556340a1a5c2ab1a010bde17b8ce6859f0b3c66b42bd857a331a099c133196d04be0978ca484bf097c649424f849e31a2153c2a718ad0d261538c5486874044620434197222c2a19fcb8f0ae10cf65c3833e84d32e3c134433b97260cee284833b8ace174a19bc51f066f170423e433591222e12159c2b317010cc61d0833189de14d2197c81b15d90c9640a8317955a2b9a189c4730627029c23b431181d20c4605f831187c6043a186c733061b1d04126411581c6045601d81148607141c181c50f04950bfe05f828680033d04000c0011e8503d670380f584ea382200fc2b7003f34f400fc01f01e90b4607582d181da0b465c082d1848e0b4634182d1850a092215bc2ab056f0adc168401f856e007e00f8d0a85570bdc155c2ab19d10ade15582b7856e33b217bcce105ef338c061c0c316fd0b4668382d19a3a0b4668f82d1802e3402155c2ab05a30b3c66c42ab85560b4615e8cc8855704cc155c2ab197104ce09781338266329a097cc9f025f328403fc07f16fd004e079801380263642079cd8301e709e46c24013802603ce00f80f3856e03ce6bf80f39ada03ce17a80f3825e03ce69080f39a1203ce68580f399ee03ce67580f381e63382097c2cd025f004c097c133025f0aac097c2bd025f0adc097c2cf025f35fc097c2f5025f3604097cd69025f3514097cd55025f34ec097c2d1025f329c097ccb9025f04bc17bccc905ef336467642f59ade0bd66b682f597a23442097c133025f0aac097c2bd025f0b3c097cd6d025f34ec097cd3d025f34a4097cd1d025f341c097c2d1025f329c097ccb9025f3324097ccd9025f33a4097cce1025f04bc5bf42d19a520b466b682d1993e0b460988b7e80270b34009c0131ad50b366ae82cd84da357a009c013059b35646a240f581ea348200fc2b7003f007c67842b7856e0b361678cda856f0adc166c2bd19950ade15582b7859a32ea009c13300250aae09982ab856e32a2099c1330557097c64a4133855604ce1278133854e04ce63f8133990204ce63b813398f204ce634813398aa)) (q (ReplayFast.packedGroup 6 0x14a64ac852992ca0922292cb850a4b05bc18c452396e6148e52f8b2a8a2f0654145451590ae223a287c2d917050dde1bb8b8c838b071412544fb80ea13ee212813e89f32be427cc5a1172513d651884f587922bb2273c60f0ebd0de61bc8b8c89c70f24271c56115d905260a48b7e89bf2e0426fc2b109bf1ee426fc265170513764b984ce89b724645c642b185622e0226cc2d91705065e0cb821a89af067c26bc1a309af2df426bc6050eb913565c984d596ca135655684d590be2d52269c32906ed13464af84d192a60922267ca2f15c9131e09f8b7e898313cc10d40c1971a030652980c1848223f2058c0c1016302c412344bf8e1e12fe3da87da896f2e0425bc7ad096f219440044b585d612d616f84b585da12d65c984b5970612d657b8b5489572e4c255caf70957215c255cb5f16a912a61728322894f29dc253ca7504990abe1578b80894b29e4252ca7b04990f6639883d88947246c251c91d0a6912865c284a196f612863d18888893f1e7c18c449d913617a224dc3930a691266277853487fb2e041fec3fd1001125e5b68ae4892b13bc10d43fb92e60fee1fd8b8a862f2d8c18b44939716124e44d84938c12124e51a84939216230a247c48f1ee112462478f72891b12347df448f9ed6123e1488f6c891b3ee4246c2971f750ffe3b783fe891710d4245c41108f11226175848997021226175848985ca12261798489970612263d687fe886f10dc7c24487886e3e1a242cf93090b11247ca44839fb2120e28a8fda855b2144156c857055b2164156cb81055b2e4c156c561055912065b78ae488fb14d423ec53908fb040c235447b8a7e11ee235846d800e1272235c50908d71404125446990ae2242231c84917050ad615a8b8088bf1514140440f9726103e2e6840f881e117e284824a84d715d41354361872e11da1afcb8b06bf0d7c1b0cbf306c10fae1f5845f87c2091a22ec851112111661f88b8a86e30dc422ccae508b3087422cca230499115e1f4845787be091a229c59508a71684229ca6b08a72dbc599444f970a113e5b280a990be2242053cb93014f029c054c0a90ba1112e5b78ae484d32e0c134cb8104d31f0413441bf8e7a06fe0df8b80888b0894222c2c7051510fe4c6843f9332092221dc251051510de7bf8437800a3e02219c60508631c243b344238dd2108e4118888870f1ddc1c3441b85d60c8a20ccb85083305dc18c440f8b9a103e0a885d0881b0944146440b96fa102e062840b833e0062203c99d080b29ac5954403934a24fa200cb5317250ffe3b5824c879f25b40e4438181860e0633482e1827e085e03a8b7c83a32ba40e8cc3b15c907264b881c992ea07265c580a3874211ca014c029014706dc051c0a308e50116003804594b60722008c2e500230b7c008c2e700230f3c008c011008b28ac02241a9827a092a022c177008b2e4c022cb81008b2ab4022cb5b008b2bb4022caf1008b3004022c319008b01140d4c71b035306a40e8c1f303a3074410bc3ff042f0e0410bc043042f1d7410bc7a9042f0d6c10bcb8b042f0e8410bc4c3042f11cc10bc2e1042f0cfc10bc217080326b45c6438182120e0605f8b7e808b0c64022cb93008b2d6c022cb81008b2ab4022caf1008b01141c0c9dd070307cc1c0c89507031d4c0d440458e3601120e8cb9303a32bd40e8c1d107032d4c1c0c9b708e90d6e4b1835b92ae0922022cb93008b2e04022caad008b2d6c022caed008b2bc4022c1a9008907465c981d195ea07465a981d1936e07460e8835b88f20d6e59b835b97ee0d6e5318b8c808b01141adcc0106b72e4c1adcb5b06b70e041adc47906b70e841ad4381800e0e065fb8381971a0e06531838194020e0644c838187422e2a022cc01008b2e4c022cb5b008b11d4022c473008b01141adcb8b06b7258c1adc95706b709241adcaf506b726dc5a94045800e0116266804585c20116500804591820112170ca5905c3299c29a4045800e01165008045842e01165c68045914e0116454804596fa0116022835a842f108c10bc41f1655010e02182178c162df20f9c955042d07264538a00836f11d40dbc473036f02bc0dbc0bb048d06a65c081a98f6206a620c87fe80230f3c008c2e700230b7c008c2e500232e4c008cb5b00232e04008caad00230b84008c403002300440d4c1a9036f30240dbca35036f10040dbcb8b036f2bcc0dbc40716a906a65c981a9970206a655681a9870206a65ad81a995e206a60db81a9849a06a65c981a996b606a65c081a9955a06a657981a996aa06a653a81a994f206a611a81a996a606a60d481c9980207261e981c9971607264b181c992e207260bb81c9966e07260e881c9849207263d881c98ffe072633e81c996fe072605f810e836f2e4c0dbcb5b036f2e040dbcaad036f2bc40dbcc01036f1cec0dbc1b7039320040e4c7b1039307cc0e4ca77039329ec0e4c21703930f4c0e4cb8b039310140e4c963039110160bb84059726101657a840596a610160e88405936e101623c8405966210162128b7e87a7130c20242179726085e5ad821792c20f4a0f9cb8103e72e4c0f9caad03e71cec0f9c80103e71ec40f9c7fb03e72d6c0f9caf103e730040f9cb4f03e72d540f9c1f3042f103410bc3ff042f064c10bc961042f258c10bcb8b042f05dc10bc319042f130c10bc2170817) (ReplayFast.packedGroup 6 0x1aa638c8b7c8d4b1ca4352c70f04991a8e17f86a3817e1a8e147810e8d431c74350c7190d43085c24a469f8c121a7e309869f96fa1a7605e810882f71d7c0bdc17b0eb91a6e51886998f521d722cecb7f0b3b01fc2cec62f0b391a565768691955a2e4a346c3d90d1b0934346c7090ec11a2e116824c8d1308b4344c18304991a0e16f83208d0328c4340ca390a6919fe032828c82c3058433fc10f0cff011c191467582fe0932339ca5d171919c60bb8472814705bc051466f87b21d9a333c23f049919965c986658b2a2e0a2dbc3c90b6f16dc5ab466382d2197e05f81088cbb117c32ec05f050d195e0cf8b7c8bdb17b45be465585da19564348b808c172e04305c24d0c170f64305c7c310010da638b83698e220a021b2c36506d30da45ca4349818e0d2607c8146868702ec1a1c0f7028d0bd60cf828c859b245c166c91309310a9e5bf82a78a8e0a9e0a2825f8252091a0abc60502af182c0abc60902af2e2c0abc0bf02af05ac0abc3f1021104be128812f84ba04be5c0812f902604be55680fb87b22002079c5711725005e00b8d188027004c00fc0f3003f055c00fc2ab003f0bdc00fc2cf003f0af400fc133003f04bc00fc25f003f093c00fcc7d003f31dc00fc01f01f735ec07dcd6d01f70d2c07dc0fb19ed055e0ab82a7856e0a9e00f82a79af60a9e17a8d1882af007c0abcd7d02af0d3c0abcd451aa1005e0ab8017802e0a9e1a58d1a82af055c153c24f054f31f4153c25f054f04bc153c133054f0af4153c2cf054f0bdc153c01719f9093e12782a7854e0b361a182cd987e0b3661e82cd86920b3662782cd9746314200fc2cd003f007c6a242e78caa0b9e5c182e78cae0b9e5c282e79d460b9e1738ea08cab195432ecb930cbb3a8c32ec8671d41195e75186578a823a8232acea30cab0bcc75046539ec2194e1428f628ca32dfc328cf8b0ca310a47c4464f9f62193e0038fb28c9b3f0c326c4cb1f81192e7e4864b80123f2a323cffd0c8f3ffc323c6470c932c045c146479ffe191e27c8ffc8c8b3fcc322c3c91fe9165e51a85968c871094321c429165d1906125864188d61906259853683972b9c0e5c1cb118d18fe41385248afb1964124413f88d60e22083c535020f088c083c539020f041c09fc18f0af9026e5bf809b8286026e09f809b978a026e239809b88ee026e189809b813618fe07b82468b8f0f242e3caad070506f63cf855a836b06f40dac1b51729169e76b85a7913a3b6224fcb81077b03741dec0e3172908ee24f823a82e71c443ae4095956a2baa049c3a101270e5c049c3a90127024c04acb7f012b05cc04ac429012b02541dec60d16f908ee3cf8b84812b2dfc04acb8b012b2e3404ac23b012b091404ac89b012b23e404ac07f012b02fc09f4093872e024e1d480938476024e12280938486024e2d380938b66024e597809380fe024e5be8093877a024e5bf809382e6171a047c095011f024c047c08f0be118f638883c08c771ffc5c04639970618e635386398f6e118a31bc60916f918d65c68635913618d631788f88c67091c319c0ad0b1d0c7618e8b848c632dfc318c07f0c6318bc318c4c70c6302f45be462b970618ae428862a84cb1ecc132c265170106960c881a5834a11aa316d009201518ae3d684628c332e4c30cc4d50c33185c30ccb850c3321a418e42db85b62e0a26dc7b709b71ec426dc4db170106c605f8618835b06c40d6c1ad1729136e5c184db85f2136e13282da87370e6c26d43f38c020fce1f98ae48c530a04314c28b0c53154c314c255048d189e05c8627828a189e01882828c4b0654111462389de088a30bc617172518860cf862180ea089230fc003049104ae29c812b825614d230ecda50c3b1cf46d345778aee088a2fdc07d0bf5132e265861d946e2e2a30dc4130c3710741234619809a04222f4c5e916f9185e55686028c2b0f24301461184be04ba306cb7f0c1b01d42e3460396aa2e4a300c3ef08e5100e45284028bff094428b45fd9dae17f64558ed88bf72e342fdc07f0bf701d42fdc8f90bf3226c5be45f796fe17de5c185f78ab217de2f885f78b360b522fac251051517c65bf85f18ab217c22e2cb7f0b8b0f942e2c5c50be3091c2f8c0b9028917ae1ed84748bcb11dc2f2c4730bcb0f942b845b38b66169a2f1c3a10bc7171423945df842614e22edc0b90bb703442b845d396fe174e26385d38286174e06885588ba319e42e8c67b0491173603f85cd80fa169a2e5c0770b8f033426345c587b617161f285588b832d5c5c945bf89de087a2d9cb8d0b67304447e45a791ee2e322d0cb51172516762638599819a2df22a3cb7f0a8f02e42a3c121028915062a385408b2f1c4c2cbc6090eb9160e29c85838a6a160e0a8857d8256092a2bcc545166115de5d5821e8aeb28e42baca310a7915ce42b857390be15ce5c1857384a22e022b8c4350ae310f4123456f8eee15be3b582228adb01d42b6c191043505c64488171912a05c60b883228abf16240e8455d816a0a1a2adc60f0ab728d43ae43c189860f061e08b8a8ab3047c2acc125048d06e64b681b987922baa0d7c1b9035f06bc125455584a20a222a6c8d10a9b236c5cb454785f6151e42c8b82860b109426342f385e60c161828547970a15064308b808a6701f409f453195ee14c65ad8b328a5f2e14297c2eb0635))) (q (q (ReplayFast.packedGroup 6 0x654366c6cd0f171e2c10d479193221e365358b368dcb1ba4372cb6f0dcb3074372c6eb0dcb166c372cb7f0dcb1094372c3cf0dcb1b943c6cae50f1b28d45c5478b80fe17a2378cb7d0de301d437846f392e2133a378c0cd06091bbe2a886ef835e0aca373c3a117151b961d086e587b611ca24ec60709391b564dc86d48dc702cc15a46e18c0a1a6a36fc1950519011651180448dbb1c6436ecb7d0dbb2dfc36ec6eb0dbb109430646db87ca091a251c47909472fc423b4117807a045e08b84a28c8f2d9419a41b5971606d64b881b5971606d644d81b5945e06d63038646835b06b40dac1b5049519465c18651875e194633286508dab26dc12446d396fe1b4e21286d38742026a368cb830c9b07d43aa46459df6191677b86458c8a1932367caa915d91b3610d86cd89fa1b3603a86cd971a1b365be86cd91361b365c586cb87421b2e26485348d932aa4578464d9e1e1936785864d9e4a1936790864d86da19361b5864d9eaa19367a9864d8c9a1b2632486c99f4a121a332c8510ccb217c33241dd83ba092a363cb930d8f215c5c146838a721a0e2dc84768ca70e5c04d46518f5a1d52300c3a10c01193e382864f8e82193e0c9864f83aa0922323c90d047d033e05b80cf819e091a28dc57109470e1423c43a589460e961d28b8a86972e341a5c99d0697245c3824345838e0d162708222839325b40e4424f8d062e12099c24f0265005e1278016861f21c458842b7861e0d1202ac51b00a9005e00b82b682670d2c099c1331a691236323900485473f7c1514487891a3f5a21bc487086d19362438f9c80033cac00046459e521912308ceff1e25002e0058ee686cf18441b3464b9c6e393207acded01e90d5e6f683568027004c6e9434d8026374215bc2b7069904ce0998d14886f10dc7cf4649886e3e62099c13319f9005e09980168c8f3fec32342a39fca0a8a246cfa90919121e7ac848680033cfc00046459e7a00021b6cf3906d90dae79a836a80173b1400542a19d820a8214fcebd053d0a6e75c829a86cf3a441b343639d160d8a1acce8706b10b9e74182e68c2339a436f45c59cc61b82248ce5f0dc5123e72d86f081eb380c07a43579c0a03d217bcdff05ed0b3e6fd82ce857b37dc15e43519af20d5a1a7cd7706a10d366a8834e855735341a640178556005a1a5c34b002d093e127861086df40341b742a38c8a0a8e15186c6891b192c246c64d091b1234247cfaf0c9d121e24386cc886f10dc32844878922121a21bc48f086d12462488f7c891f123c7bd44918c921242247c5c5091d19267af86ce8b8b3d7432943678daa1b221b1c6db0da10d6636e86d285cf1bbc17340f581ea1b2a17bc3670dc90b3e1b186e6857b0d64379413385ee04ce167813382660af227cc4f90c9105c60b8832087b70f6c2e246b3852a1aca218c04d08610c163758304883f13b420f46a18e221a822eeca5f0bb91a7e307869e89af065426b47878a2a2e122afc4cb0abd100e142840288bb11745c2442388462e121a1c34316fd0d261a48b7e8b6f2be42db478391222e1216ec2dd17050b5e16b8b828eff21345c1477d911e2e1213ac2750f351de64468b848eeb222c5c24773908a2e0a3b6c84717050d761ae8b8a8ed32d3c5c947598ff62e023aac84b17051d3e4018b808e9b20045c047498ffa2e023a3c8fb17191c0e13c870285a3036c1684743918e2e2a2e7c5cf17250b5616a8b828bab17545c9474191f22e3239fc8fd17191cde4668b8a84cf001c500409f84ce027a18dc31b17090c861908b8486330c645c2431f863e2e122f9c5f316f917be2f78b7c8287050c5bf4145828a2dfa0a3c14716fd0dee1bd8b8c878f0a141e3437d86fa2e320a0c14116fd006600c8b7c8e67232c5c5472f918a2e2a1c3c8c9171508fe4618b8a845b08fc11641f583ea0e1a396c2570e5b1f045c0472b97061cae0bf872b8302212a391c19f04351c761c98b8a883f107c2d84715872e14d2387c0db0e1f02d4087470591e62e32380c0c50e03010408443af89f20ebe1d78b828dff28b437fca2104991bf606c86fd81d2091a37dc285127d1be616f86f985d619d65c1867595ee2e4a116c22d0ce912b614b84ac8def0e5c23946f58ede1bd652b878e89bf1eb426f424f849e31f2379ce171c3d1bc67358e708ddf3a4c74c42e785ce3aa2373ce171c411b9670b8e228dc739ac73946e19cd639d236fce6b1ced1b767498e9a8db73a4c74e46d59d263a7a369c2e71d551b461738eac8ca7194c7b346cf8ca63da2328c6511f1d1b363288f908c9f193c7db464d8c9a3f1a325c64b1f9d1b2e70b8e248d930b9c75746478c8e400200fc01f1b411b1e7f78ff08c8b19147fb4013802636ea362c7a30a691b0e5c186c395521b0e42b86c3849a1b0e3b78846877f20741df46c194c60e5235fc18d0d7f066c12546bd8a6a1af629e86bd87161af60418b948d7707ac35dc067044910c6020843180a210c62188b7c8d7325b435cc81515d51ade03f86b780fa1ade03a86b7971a1ade5be86b791361ade4ce88f28bbb29842eeca5d0bbb0e5410d45d98bba17662ec8b968d6b013435ac04f118513f603e84fd89fa086a359cb830d6703a4359c29d05b3156416c46b18a8a2b92357cb7f0d5f105c357c12502891ab622f8ae48d571c64355c7110d572df4355c075034d) (ReplayFast.packedGroup 6 0x1c7c0dac709036b1ea40dac1b5094f129c300ca970bb906d637581b58dd206d65bf81b5884a06d60e081b58c4e06d60d181b5864a06d630681b596fa06d65c981b5850206d62ed81b5894606d60da860186c22e322afc7130abf1c5c2afcb7d0abf033414141c396fe070e21281c38c1a070e5be81c388e6070e30081c387ee070e358855e82cb05940e1463383021d62313c5a30c4f1bac313cb7f0c4f1094313c3250c4f0704313c60d0c4f2df4313cc1d0c4f1b84313c1950c4f02fc140460196fe1806239860188ee18061898601813618060698601848e180603e860187ca18060da8b8c8bdb2df42f6c5ed0c0330442f945bd955a18ea2afc62716fd0c9637483258dd60c965bf8325884a0c962af83258c020c965c5832583820c962a28325879e0c9619285bd946a16f630085bd96fe16f60d185bd8c1a16f65be85bd8b7a16961d485a5872e16922dec5bd0c6702e414045a58db62e322afc5a50abf157c319c6eb0c672dfc319c4250c670f3c319cb8b0c6728d4319cc1d0c672dbc572455f8dd2157e375855f96fe157e212855f8c66157e0e0855f8172157e0a2855f8062157e1d0855f879e157e192855f983a157e0d1855f8506157e198855f8abe1a0e5c98682864b13bc19246db97161b6e303858d913608fa192c6e9064b1bac192cb7f064b1094192c3250b1b0f3c2c645bd88e616f623b85bd81a60e122c6c6010b1b2e2c2c6c60f0b1b28d42c6c60d0b1b2df42c6c58d0b7b0ea42dec3970b7b16f411f458d88e616362c68534864b1bac192cb7f064b1094192c3250db718345be46cd943a1b32369c25305150c9627783248d9b28a41264633894618ce1d0863381a618ce239863386261b6a2adc0c30ab703342f4428984a60a22192c3250ab70e842adc6eb0ab72dfc2adc4250ab70f3c2adc3a90ab72e2c2adc6070ab70e5c2adcb8d0ab7226c2adca35047d0c962ad83258dd60c96374832596fe0c962128325879e0c960e08325983a0c9629c832588ee0c9604d83258b720c965c9832596ca0c96319832597160c9619286cd946a1ac2192c607064b2dfc192c3cb064b0654192ca35064b12fc192c4bd064b0c94366c0c30d9b160c366cb810d9b094c1414633899214d22adc6eb0ab72dfc2adc4250ab70f3c2adcc1d0ab718142adc55b0c672204319c6330d9b0ea4366c3970d9b0e84366cb8d0d9b2e2c366c89b0d9b28d411f46338d022b922adc6050ab730742adc55b0c671d74319cb8b0c67132c198457d830e09321e0c66b0af909ee332833481a3034431941c189de07065bf81c1884a070637581c1838209ee3068b7c83830f040e0c1c104f71b7413dc6eb04f71ba413dcb7f04f7109413dc38104f7180413dcb8b04f7181c13dc4bf04f70c1413dc09b04f70e5c13dcb8d04f7226c13dc27b0d9b1e24366c60d0bd109ee13d821a8d8712bc361c4b904950f065bf83c1884a0f0637583c187821b0e3068b7c87830f04361c6e90d872dfc361c4250d870704361cc1d0d871b74361c6eb0d870e04361c6c30d9b1b34369cb8b0da7181c369c4bf0da7026c369c3970da706d45c646cd8a8a1b3621286cd87de1b3625186cd899a1b3606986cd8fb61b360ca86cd97ca1b3614686cd8b1e1b3605c86cd81a21b3605682468d873074370454794660efa25fc07f097f01f425fc0750d850f0637583c196fe0f0621283c1878212fe3068b7c87831bac1e0cc1d07831ba41e0c6dd07832dfc1e0c425078307041e0c60107832e2c1e0c55b078312fc1e0c3c10a8f2dfc2a3c4250a8f1bbc2a3c1950a8f1c542a3c2270a8f2e342a3cbdf0a8f18bc2a3ca6b0f1d12fe5bf84bf884a12fe1c084bf8c1a1b3224ec49d16f907060e084bf8f5212fe60e84bf96fe12fe21284bf838212fe44084bf8dd612fe1e784bf95ca12fe26584bf8a6a12fe1d084bf946a2e2a0e0cb7f03831bc40e0c6e503832e0c0e0c6e903831b740e0cc1d038319a40e0c547038312fc0e0c6eb03832ddc0e0c1c10da71bcc369cb8b0da72dfc369c4250da70f3c369c6d30f170dc43c5c07f0f1701f43c5c6f51719151e5bf8547884a151e37585478a8e1e2e3068b7c8b6b2b942dac21d15d5151e37585478dd2151e5bf8547884a151e1e785478382151e37285479706151e60e8547875e151e3348547897e151e2a385b5971616d65b785b48ddf01fc377c6070ddf19a4377cb7f0ddf1834377c07d0d8717a42dec89b171916d660e85b596fe16d621285b58dd616d61e785b5946a2b922a3c4a30a8f0e842a3c0d30a8f14e42a3c4730a8f0c4c2a3c5b90a8f0f942a3cb930a8f091c2a3cb650a8f07442a3c5470b6b2bac2daca2b0d85070637481c196fe070621281c18dca07065c181c18dba070660e81c18dd607061d781c18702070630681c18fb607065be81c18e5a07063da81c18f6e07063d681c18f1607065bb81c18dc2070637981c1832a07065c581c1894607062da81c19726070642b81c189fa07065c681c1808a070625381c18b42070630181c1838216f64db85bd849216f64b385bd94622b922dacb810b6b16442dac5db0b6b16f42dac5b50ddf1bbc36f478b983a1e2e374878b96fe1e2e212878b8dd61e2e1e7878b8d9a1e2e5c5878b89461e2e1d0878b86621e2e29c878b89961e2e2dc878b83a22e4a366cb7d0d9b156c366c6070d9b)) (q (ReplayFast.packedGroup 6 0x93436eca350dbb15d436ec6810dbb0f6436ec2790dbb1ef436ecb8b0dbb144436ec3a30dbb11ac36ec74f0dbb1f0436ec1a10dbb039c36ec6dd043512de5c084b7970612de05f84b787f612de08484b7808612de46284b7918212de59884b795be12de56684b7846e12de1ec84b78ec212de25b88c78e9a231e0d188c78e5a0a2a462c229118b001c462c6c1118b298c462c21b118b2e34462c18f118b11ac462c3970a7123065c088c19706230659888c19182231611b88c5958e23161e888c587b2230e3de874c91832cc4460caed118308dc460cab30d1922f65c188bd972622f657b8b3091772e4c45dcb8311772bdc59848b98c1208fa45bc417116f10b437e48b58f8222d608788b592de124a459c07d098d22be147810e8a6710bc29948ad851622b615c822291530fec454c96908e9139627288a983da087a452c1a1113f063c235489383ca224e0c7822490ab21543b24891972622462b0889184a604fa447c4cb0a7d2236095888d8a72223625c884c900f063c42646278a6a189e29b862789d6189e27086268f571c7c3d5c8a704cd0ff640383fd8f5a0ff2144c18f051109865c1826184c21eaa445ca2b110d22261c9888989e614d2072c6f901cb0b7c072410b8052042a341c6830605221e4098887955a2bc23cbceeb0f2f2fbc77444b59dae12d619c8ed8816b02d425ac28b096b00bc08744518086114630484518f2e04220facdd703eb07d46ea430785720c1a226c451089b113412340e581ca12d639584b5896a2206118824c90ff33dc43fc0eb19f121ee3f7887b8e321d82035c1eb00d701ac10f419983320a0243ccb8d10f318bc41648779dae21de4518ed890e32894438c8a104cd21b60ca82808f9f01343e7486785820522432c5a110cb08ac20048639436218e513824c90c3369c430c30d1b4919365c1864d8f6e193242ec07f10bb207c263485b87b22e0242cc7011715215660987668cdf201c33748538df22cc2168c67d05a1213e2ac884a8ec71d8c427cc210eb921360a9824a90970524425cbb70289212633e8248908f1d9c423cc250ec12116033884582460522421c81f10872674421c53317191fbe30487ef80861fbe5c587cf87f20422345c4150d1710ac123443195fa10c657987c286bf0edc1afc76506bf162c3f742ed8df20bb617687ce81cb1cac345409d8862042200ac0e5002b005404ec247013b02741af47b980961ee2420c90d10111aa602186a980821aa6354875c907f1bf4087483d8142156241bc709049915ae5c0856b8dfa15ae158856b8ad6091a41acaf7166120b65c6882d92160c2a410c7c70c49207e4d6881f96fe20262108b8c900b09542ae47bf97261efe57987be90072bdc401caf3100704bc5c143d787ae2e02391c0750e4520061868801801207123ffc3fb0fff25843ffc10f0fff09243ffc0050df91ff653587fd94de1ff65c687fd873e14e23fdcab315d91fe657287f998562bba24dc4c909351fce44f86fa813f0e7404fc049013d01a603487f380e22e523f8caf716651fbe38987ef8f2e0da23f5c6f916651fa607682468fc70ffc3f1c7bd0ea9185e5c086179706185e5c9861795ee185e55686178c2e1f8e3aa87e3845a1d323f0caeb0fc3309c57747dd946a1c7638e86808fb329543ecca650499195632a8b928faf0fec572460b9026182e1ec840a876f102c1dbc75f076f2df41dbc043076d07de5c981f7970207de55681f795d607de57681f783e607de4e481f7943e07de51581f7880207de579860a82cb07dc0b2430b91361c12183c073060f0194183c307061709a4135c26b06151f4e1f881b08fa301fc10d4085970a02160bb831880470de4011c3770047008c042c08517291f3e12b87cf84a2118a3e5c23304990d96071836581ba0d961b286fc8f93043c3e4c7c10f9313745c547c5933a2e321ebc7c507ad1f1e00887c78572145a3e1cb930f870b945c1450b8a161f0e281824a8f83043c3e0cbb102250f8607483e187c2043a062c0c50f83067c14547bf846a185a3dcc03b17291c0e0f7870285c31984170440b8eca102e605875e80f32df403cc04100f30ca403cc07908151ece5c187b384b21eae0f282da8f4b293c3d2ca5907b11e762798b8c82eb1d640bac1750e990cae76b832b86563b623cdcdd70f3707bc6ea479995fa1e665298b328dcf28d43734797818a2df23cacb850f2b05dc18c43a589960e961d286808f272dfc3c9c55902890e061c08b7e8f17215c3c5c5730f172e0c3c5c2fb05651e262358789860613523bdc77b0f131ddc12641c1971a07061c981c08a7712c429dc3930a751c5e4cb8717914a1bea1e2c3c517151bce1798b928de313245c546ef89921bbe1d083ca8dcb19a4372c21716fd153e277854f874204aa0ddcda7037706ec6d2432d8a9e0cb6196846c8dbb019c5ca4409936610220e2c1bf03891a0e13c84a48c4f04b41254601833e18060c78601834218065be86018b06134e1d085a4894f28d4253c6e70d010c9607e82b083832e340e0c0790381070e5158ae48383134c5c641b58dd606d65bf81b5884a06d619281b596ee06d660e81b5946206d60da81c1879e1ac20dac6e9036b0c940dac6eb036b30740dac1c1036b2ddc0dac627036b068c0daca31036b070c0dac39b036b2dfc0dac425036b18340dacb7d036b) (ReplayFast.packedGroup 6 0x95e03982578436095e033825780de095e3df8257971a095e32a8257817e095e58e825794c6095e52982578f8e095e5c1825784ae0bc65c082f185d20bc630b82f18eaa0bc61788443888618662da877a85d31cb4174c7ad0515095e5c182578646095e0ca82578446095e03982578436095e03782578caa095e05f825785d2095e2da8257849a095e3bd82578eaa095e12b86198f6a0a2a174c32305d30ba430cc3fb0c330e6430cc10f0c331864460c4250ce30e3c33848bd970622f61ff8754917706542ee46dd81ce1b7636e88bb94be22ee53788bb94d622ee5c688bb917622f626288bd872e14d245dc0bf1177039c45dc6dd1177297c45dca6b11772e3445dc8b3117729bc45dc49b11772e2c45dc7dd117728d457248b387f622ce1cc88b3884222ce1cb867091530fec084482195da20866178aea8dbb0c8c36ec0e70dbb02fc36ec1950dbb177436ecb310dbb13dc36ec6250dbb208436ec21b0dbb01cc36ecb830dbb01bc36ec0670dbb2bdc36ecb930dbb0bc436ec4430dbb1b74454c4c5115314d4454c53d11530224454cb95115300e4454c1131153003c0ed4443817e110e1fd84438212110e0d884438072110e5c58443972a110e22188a9871e22a236ec3230dbb02fc36ec0e70dbb065436ecb310dbb13dc36ec8210dbb2e0c36ecaf70dbb2e4c36ec2f10dbb086c36ec6c10dbb189436ec0730dbb1be436ec6550dbb1f7436e48ad831a1b4a43dc70d0fb1216e03e84c68fbb209418c47bf832a13f23a6c12d05650d7e532835f94aa0d7e1af885a89ff215427fc76509ff2e2c27fc4cb111108360d1820d8d560a02097c5830b61039e18c80e7825e039e073820d904a0836278820d894e0836532820d8646083611d820d817e083610684ff970213fe27f874d8d621d361b4874d8eca1d3652a83d88b7710bc5c644ff847613fe1fd84ff876e13fe52a83d8841b08ec106c0bf041b083427fc3fb09ff1ac427fc36909ff1d941afc65506bf2954072420d821e0836084820d851e0836021820d841a1d72073c12f01cf02fc073c0e7065b1b04196ca63065b2e34196c42f098d039e09780e78646039e32a80e789fe039e18c80e7904a039e05f80e781ce0cb620d832d85ca0cb65c1832d86be0cb651a832d8aea0cb6340832d97160cb62dd832d8a120cb6280832d8f820cb61c9832d971a0cb6529832c8e3b063c145432d946a0cb65c5832d89960cb65c0832d87b20cb61e8832d84f20cb63de832d84960cb63a7832d8aa20cb60d0832d81da0cb606d832d8b620cb6196871d882e091a1afc0bf06bf0c641afc82506bf04bc1afc4ff06bf1c8c1afcb7d06bf039c1afc41b06bf2e041afc2e306bf0f641afc35f0e3b1d8438ec0430e3b1fbc38ec7d702110d7e350835f83460d7e384835f88be0d7e3fd824c81cf0c8c073c65501cf13fc073c0bf01cf2e4c073c35f01cf28d4073c57501cf1a04073cb8b01cf020c073c08901cf1f04073c3a301cf011c073c61901cf2e04073caad01cf08d4073c3d901cf0f44073c75901cf1d34073c0e70e3b1ef438ecb950d7b2e0c35ec0670d7b07ac10f461981c618665ca861980ce186610f86198042186645b814a86bf0c8c1afc65506bf13fc1afc72306bf2df41afc0bf06bf0d7c35e4235846a186611b86188d7b2e4c35ecb810d7b2ab435ec7bf0d7b2bb435ec3d90d7b1fbc35ec87b0d7b117c35ec1a311790d7e05f835e896f1bf445a435f86460d7e32a835f85c60d7e072835f86be12de1fd84b795ca12de3f784b790f612de22f84b783461d821afc10f06bf04241afc28f06bf010c1afc20d0ec10b8e52982e3971a0b8e21788b2841b1a84106c1a3051504be18c812f904a04be05f812f825e0836518820d94be0836530820d8bba0836391820d834608365be820d8d3608363f7820d80860836084820d87f62b92097c319025f02fc097c229025f0834097ca55025f2994097ca6b025f2e34097c12f05c7106c171cb8105c70f64171c7dd05c71e7c171c82505c70d7c171c3b705c70fec240412f8f3e04be191812f8caa04be412812f972604be45d812f85be04be008812f825e0b8e5c082e385160b8e1ec82e383460b8e42a82e38e3a1d92106c323041b1954106c229041b0c64106c825041b02fc106c4b7041b0b8c106c2df041b0044106c2e5041b22b4106c18f041b068c106c1a1041b083435ec3230d7b0b7c35ecb810d7b0b9435ecb930d7b2ab435ec8250d7b129c578420d970208365c9820d955a08363df820d845208361fd820d821e0836084820d80860836006820d917a08361ec820d841a1af636086bd94c61af657686bd843e1af65c686bd85721af60f686bd83d61af614386bd84961af62c486bd82561af61ce86bc917b129c3b0465585e6195225bc229096f1c8c25bcb7d096f0c8c25bc319096f209425bc0bf096f22f425bc41b096f0bbc25bc2f1096f12dc460c8c1118f1fbc463c8c3118f001c463c20d118f1b04463ca63118f083c463c21b118f2e34463c18f118f11ac463c539118f0e4c463c39f047d230e5c188c39702230e59888c3846e230e1ec88c3918a230e56488c391860f42462c3d9118b2bc4462c761118b2acc41b48c1904a230646088c5841a2b92460cb831183209436ecb810dbb08a436ec0bf0dbb2cc436ec5b50dbb2b9436ec2370dbb)))) (q (q (q (ReplayFast.packedGroup 6 0x23065c088c18ac6230609e82b291732e2c45cc89b117122ce10d88b3844622ce00e88b380e62e52443c90d110f244429a46f7872e1bda441c077110710bc263488180fe220631788818b76131a43bc3c910ef2ab41c4485b808e1ee2426c593109b105c2d841a9972606a6556876882a7054c0d4480788d6095a3eec711034d1f1e53482668de3242c378c6f105991efe43c8b7c8f3b14243cec4b30a7912262e884898492122655a848883bb07840ee4737970a1cde0b483188df7225c37d472d80ba092a37bc4c50a690d3657f8b2e83831e740e0425d84ba0d363968b828027007c009c34d002736f4009c0130def369437bcbdb1b4d005e0288017802e351236ecf750dbb0fdc7bb46d39fa61b4e1148fd0803f007c309cd930c27068c6ca405198f2014602886139716184e3098c7680a331e4028c05118ed004e6db801286570cac369c87717151ae603f84c68d4f0fd42784671817e19c60828671800e19c65358671971a19c640f885a83eb1e6c0fac1f5170504a609486718d4e19c61238671852210fa0bdc82902f705ec338c75f0ce322045764105820a19c60038671817e19c640f867194ba19c65c6867180fa131a052c8571129008e071802381ba008e37e8023814a008a27bcaad0d710416003810589ee041640f8105986204165c68105872e041603e81058a6a041609581058a7204161bb81058436041610f8105820a201a1e0c255078118064b6860192ea08d22ccc68b171915be0ab8b7c86d31c4c1b4c59906d10cce76b833386663b6216cc2d91705139e3fb841f90020aca00dc4c70037006c0a243c181b20ac21c8c85111290d7e0bd835f80860d7e084835f87f60d7e2c58ae486530424194c113065302ac194c02f048d04fe09f8b9285e3033414042e3805a0ac200ccb7d00330ca400c4239831e1b4a0aec8e302bb23842f740e78bde039e0ae85e8800f039c003c0070473298411cca5f0473177411cc8bb04731c8c11cc1a304732df411cc23905c71b8418c4235872208d62108472800f001c11ac0e7046b29bc11aca6b046b2e3411ac23505c70c64171c32305c70b8c178c4c505e30e5c29a42e394d60b8e5c682e394de0b8e41182e38f3e0b8e1af82e3872e0b8e1cf82e38a6a0b8e5c582e38996139a11ac0e7046b001c11aca6f046b29ac11acb8d046b08d4171c23905c70e5c171c53505c7132c572428387ee13c211ac96d046b25d42784007800e0c8a108c4250391083e0328282841b04ac106c84d0a71001e073800789ee001e391800796fa001e2b78007873e001e1788007800e08360ca820d898a083610d820d8a6a083603e820d875208365c6820d894e1b6a003c20d000f2e04003c0e7000f13dc003c723000f2df4003c56f000f0e7c003cb8b000f181c003c2f1000f129c003c211000f083c003c887000f08fc003c0071725084627b8211894e084610682119702084607382118e4608465be82118ade08461cf821197160846303821186320846411821185e2084632a8211878208464418211842208d61728235846a2312106c4f7041b15bc106c39f041b0bc4106c723041b2df4106c0e7041b0834171c19505c71314171c21b05c714d4171c07d05c70ea4171cb8d05c7129c36d420d8ade083627b820d8df2083618c820d8af20836073820d8e4608365be820d873e08365c5820d8c0e0836411820d85e20836253820d841a0b8e36082e394c60b8e59882e384360b8e5c682e38c02107a106c6f9041b15e4106c0bf041b1be4106c655041b0834171c76105c70394171c2e31661186629c86198a02041a30bc77b044515be178856f81ce15be31f856f89ee15be2538ae485e313dc178c0e705e30bc42b7c39f0adf25c45c544f188421bda1e0c40b0783135c1e0c3d90783086c1e0ca5307290e7e261832d874214d2178c3f705e3039c178c3cf05e318fc178c96d05e325c4178c42505e32e2c178c3a105e3095c178c53505e311d4178c4cb05e31724178c32d05e30bc45c0432d97260cb65568aec85e31be4598400789ee001e00382f18d820bc653182f184360bc65c682f1831e0bc61cf82f188d614e2108c0e7042302fc108c4f70423129c108c72304232df4108c60504232e04108c21105e30b8c178c32d118908463028211970608465c082119186084610882f195e20bc659882f18ec20bc655a82f195fe0bc63fa82f187821a5a12bc53904af2fcc29e4239904e0c62073c0e7047322ec11cc0e704731b7411cc4f1047308e412bc25705e31314178ca6b05e31c545c642578472095e52f82578472095e36e82578fba095e0738257817e095e278825794d6095e5c682578936095e45982579716095e51a8ae48473039c11cc8bb04731b7411cc4f10473039c11cc1950473086c11cc067047301bc11cc07f0473088c11cc72304732df411cc7bf04732e3411cc32304731f7411cc0bf0473095c11cc7cf0473151411cc45f0473131411ccb8b04730a3411cc5350473226c11ccbe504730ae411cc3a904731d1c11cc23905e30c8c178c07305e31954178c2f10adf2e0c2b7cb8b0adf13c42b7cb1d0adf298c2b7c7550adf15bc30bc77b0c2f1b3430bcaf10c2f08bc39b444384f211aa178c3fb05e30e64178c16105e30424178c03905e31094178c6711729095e191825789e2095e0ca82578446) (ReplayFast.packedGroup 6 0x2e340f1c4f103c70e5c0f1c1e3076118ce5bf8633966218ce2ad8633903e18ce5c68633811e18ce278863386c2078e04c857082fb2dbc0bec6c902fb00140becb7f02fb2bfc0becb3302fb2cc40bec55b02fb29540bec78102fb207c0bec1e302fb2e340bec4f102fb0e5c0bec31302fb05f4319c55f0c6702642f8417d92e205f6319817d8ee605f62c5817d82fa231e3668ae48d930974364c2510d932e0c364caff0d932ccc364cb310d931e04364c1e30ee51a161c284f08c67157c5bf45cb96fe172e21085ca8ab729ac2adc991165d06163cf818486ef2e041bbcaad06ef18cc2de418596de06161bb818596660616579818596560616374818596fe061621481859242061611a818592e2061660e81858dd606163648185971a06160c2855b8ab61a163068b7c830b26940c2caf3030b075c0c2c4f9030b2dbc0c2cb7f030b10a40c2cb83030b25c40c2cc1d030b1bac0c2c8c7030b2bc40c2c6cd030b2e0c0c2cc1d030b1bac0c2cb6f030b23240c2c59d030b1e3c0c2c917030b05fc0c2c1850d0b061c342c60d0d0b0b6c342c6851213230c484c3cd0e9d231e55688c7967a231e5c088c791fe0cd2364cb6f0d932ccc364cb830d9325c4364c6c9118f2bc4463caad118f2cf4463cb81118f23fc19a46c996fe1b265b786c988521b2626586c9945e1b261cb88c68ab71c342adc7250ab71b244844377846a0dde4b883778dd20dde5bf8377983a0dde375837796de0dde5358377923e0dde5c6837788420dde1bb855b8e1a156e2e58b7c86ef29ac1bbcb8d06ef0e5c1bbcb7f06ef10841bbca6f06ef0ddc2adc07f01350dde5c6837792460dde5be837796fe0dde303837780fa0dde5bf8377898e0dde2ad837692472dfc491c0cd124701dc263492196fe248660e89218dd624865b7892195ee248642b89219666248618d89218f3e0cd248fca55123f1f64364c6cd0d9108d65c5823587e208d212fc12104bd23f659e8aea918f23f404d4235971608d637482358dd608d611a88c7971a24721d9ca1f07651a1e5c08687869a1a1e41d88c6869b26441a646858d0a1a1e34385f2923b29ac48ecb7f123b2dbc48ec429123b0e842394919955624664ad8aea922f2f7c3c74235971608d6374823596fe08d63758234922b110448a45bd8b7a2e0248ac439122b1b5448ac003048d24465c1891195ee1d52487caf50491172e2e58b7e92131f64484c24d12132bcc599484190821b4a016c02d048d241e1d0890787e211ca482c3a908e523e614088f98a9623e622f88f9851623e620388f991f2146a3f1cb7f0fc7131c3f1c1490fc710b42ac431b863619c23b8c81f0c191926207864981a604fa309c7350a790d3e1a786128b931bf4158433986722df2243cdd7090f1dc46ea44379eaa10de21b84878c92121a18dca6b06370c6c2e4cb8d0b932db42e4c3f50b9305dc2e4c4f116fd0c6e5b6831b96de0c6e5ad831b97260c6e52f831b94d60c6e5c6831b94de0c6e18d85c98b921f8e1cb85388b930fdc2e4cb8d0b930e5c2e4c1770b9311d42e4c5c9063d0c6e52f831b94d60c6e5c6831b872e0c6e537831b863614d2085c04302171824085cb8b02170fc4085c10b02110c6e265831b96de0c6e5ad831b97260c6e589831b94ca0c6e52a831b82ee0c6a297c75f0a5f307c3b0431b863614be29787e38caa1f8e17287e397021f8e5c187e390261f8e57487e395661f8e3f1824c8e73255439cc96104911cd65c087358a021cd62358735835e1cd612982b2896b05a4338432b896a0cae1958b7c890f3e94243469d807e1a72333cab315e1156e451855a8a9b21942a6c6670b41120e39a84838e72120e2a683d885473f8c151c4830545240e516826692032e04480c7ad0e9d23fe16f832291fb086429a48fb96fe23ee21488fb96fe23ee23988fb88ee23ee04d88fb87ce23ee2ed88fb8ae223ee0a288fb806223ee10a828a91f300c40a248f780ea23de5be88f78e3212fa47ac3d90e9d23ce06188f3870223ce37288e791ce0522478c3dd11df10f423a48ed80fe131a475c3d90ec123a621084c691cf10742ac48e58a8a2caa097c4ef025d238e51a88e392e22b92470c9d508e5237e214847291bb214446ec85711bb2e0446ec5611725016e5c0805b84a6016e145805b80b60aca274c53709d314d4274c4e908d5236e26088db843e236e02e888c91b308a429a415380c2054a276c4ed0e29235e26588d78b122b9246acb8511ab20941b946dd85e61b76175877c8da7247c369c91b08e5053e112814f829e086a322c43508f10e6e1cd8645922611ca1abc10906af010c34d4351833e0bc207ac6d301eb1b743224013802603d2099c01306ad01460288132802f005c1a844378dba10da243c6d3090d192636e86488c27184c6ce48d38c26367a00fc01f1b7119ce21086738ce610a20a7c14f11a70194125480992362022072c65501cb0f64072c0e517012346412869a885310a4468c4251655233e38c869a919b13cc466c07d119b087c466c4c1119b063c4464809923e20264868809901211ca446c88d0a69232e5bf88cb8f26232e2ac88cb903e232e42588cb971a232e53588789193209c464c25d11930944464c57311932e04464caad118f174431d48c594be2316530821a91870bcc461cb931187217c461c85711872e04461c3cd1705)) (q (ReplayFast.packedGroup 6 0x98e2038b8c846b10fc59541859c4e061612e8e2882fb213c5bf40ab821202ae0558112816f2e0405bc2510b9102661f680998a960f1a04bc109012f044c04bc097013302ac016408f94d6023e4c88b2a80571ba4015c02b011f1bac047ca6b011f02dc5c6402b830a00ae5c9802b846a00ae374802b983a00ae375802b8056023e04780998f3e0262067cab10491026e44d80e681332dfc04ccb6f01330cd404cc41b013305c404cc2e501332e0c04cc09901372e3404dc42102f902665c080998132026e595809b9666026e067809b934a026e1ff809b95661a1a047c6e9011f0614047cb93011f08d4047cb7f011f3074047c6eb011f2dbc047c08f01370e5c04dcb8d0137026c131c1a304c71c4c131c71104c70da4131cb7d04c7162c131c0cd04c710a4131c64511f1026e60e809b846a026e5b788e2811f2e4c047cb6f011f238c047c71111f500ae015808f830a023e11a808f8dd2023e60e808f8dd6023e36b808f90e6023e047809a83c723c40f1c61b03c711cc0f1c47703c710d41c241d789f204fa0dec513172906263a18189985a1cba05bcb7f016f10840c4409b96de026e599809b89f2026e5b7809b96fe026e214809b9726026e179809b92e2026e04d80b790a202de57e80b7970202de30680b796fa02de38680b78e4e02de39080b78d9a02de57280b789c602de1c180b7831202de21a80b78bb602de47c8b8c813713e404dcb6f01372dfc04dc42901372e4c04dc2f3013725c404dcb830137183404dcb7d01371c3404dc72701371c8404dc59701371ecc04dc09b016f1b3405bc0b7037b2b940decaf1037b2e040dec3c9037b15540dec549027d026e004809b8482026e0c4809b971a026e31a809b8752026e486809b813606f632081bd843206f625e888683132dfc0c4c07d0ca502de38680b78e4a02de36680b78cce0932047cb93011f0bcc047cb7f011f2dbc047cb2b011f2ccc047c429011f13e4047c0cf011f20cc047c189011f090c047cb83011f0d04047c08f016f0c3c05bc0b7037b21bc43540cf96fe033e21480cf8f1e033e42e80cf8b3a033e2ed80cf86c22e3205bc099016f2dfc05bcb6f016f2ccc05bc429016f02dc067ca1d019f05f4067cb8d019f033c0dec60d16f9033e30380cf8c1a033a0becb7f02fb01f432940cf8b3a033e44d80cf8f1e033e2f780cf848615f205bcb6f016f2ccc05bc4f9016f2dfc05bc429016f2cac05bc971016f2b9405bcaf1016f171c05bc435016f1a1405bc385016f1dc405bcb8d016f11cc05bc91d016f16945be4099945202661338099913202664508099971a02662e58b7c80570614015c23500573074015c6eb00571ba4015cb6f005700ac04cc0b701330264067c55b019f2dfc067cb8d019f1084067cb93019f0d84067cb7f019f176c067cb8d019f1084067c07d098d02665c9809985e602660de8099800a02665b7809992e202660eb809995fe02665c18099965602665bf809989f202665c9809996de026652f809994de02665358099971a02662788099872e02662108099814e026629c8099811e02662f880998a12026628080998d0a026604c80cf812e033e35f80cf8b6a033e57280cf8fb2033e26580cf84f211ea05bc235016f307405bc02b016f06f405bc971016f2dfc05bc6eb016f2dbc05bc0b7019f156c067cb8d019f033c0beca5f02fb0e5c0beca6f02fb2dbc0bec67102fb0cd40bec6c502fb1bdc0bec4cb0895033e5b78b32816f2bfc05bcb83016f307405bc185016f2e4c05bc6eb016f1e7c05bcb6f016f0cd405bc2e5064500ae5bf802b983a00ae375802b96de00ae01580b7819e02de0eb80b7816e2caa067cb6f019f156c067cb8d019f172c067c71316f902de3c280b7800e0cd2015c00500570614015cb93005708d4015c97100571ba4015cb7f00573074015c6eb00572dbc015c17d00571c84015c70b00572df4015c02b016f02dc067c1d7019f2bfc067cafb019f2cac067cb83019f0eec067ca6b019f16d4067cb8d019f13c4067c3dd019f0f9c067c421019f01dc067c0cf03c715640a340b785e602de00280b792e202de5bf80b796de02de59980b7966202de2ad80b794aa02de3ec80b7903e02de5c680b78d9a02de2da80b78d0a02de27880b780ee02de57880b78b0a02de05b81e3828e078e55982e280571c84015cb7d00571c2c015c00500572dfc015cb6f0057078c015cb3300572cc4015c55b00571f64015c81f00572e34015c5b500571a14015c077005700ac131c031028d078e38581e3800a078e5b781e383ae078e57f81e395f6078e59581e39706078e1dd81e38d9a078e53581e38b6a078e57881e3971a078e55981e38d0a078e1318b8082fb00140bec18502fb2e4c0bec23502fb25c40bec6e902fb2dfc0becc1d02fb1bac0becb6f02fb05f40f1cb8103c721440f1cb8303c7078c1d8c25b0763157c1d8c1d707632cac1d8ca6b0761157e002855f96fe157e5b7855f9666157e2ad83b1971a0ec62e583b18d0a0ec65be83b18b6a21ea0f1cb8303c72dfc0f1cb6f03c7078c1d8c6330abd078e5c181e385e6078e5b781e389f2078e0eb81e389b2078e59581e383c6157a0becb9302fb0bcc0becb7f02fb2dbc0bec6c902fb05f41d8cb830763157c1d8c633076313e41d8c1d7076313641d8cb2b03c7047c0f1ca6b03c7) (ReplayFast.packedGroup 6 0x1544056c0ad044f2dfc113c227045b1ba4116c3a1045b1094116c211045b0514116c5e3045b0c4c116c5f7045b0a9c116cae5045b21a4116c7ad045b2144116c77f045b118c116cb93045b090c116c4ef100d089e40d8227845a089e1fd82278b6a089e43482279726089e116822787f6089e40d82278d2a089e0e1822787e6089e19a82278ce2089e31182278d42089e2e4822787fe089e27782278f1e089e03f8226845b206c116c701045b0424116c1b1045b2df4116c043045b1c64116c695045b0fcc116c335045b199c116c767045b19c4116c623045b287c116ca2b045b0f64116c6c5045b1e3c116c3ff045b08b43a8c2430ea3172426a46958f3e188a23fcb7f08ff0e8423fc42508ff11fc34ac02d028904b61d0812d87e204b62128472815b168c056c81b015b09dc056cb7f015b02b4096c7a9025b0fcc19a40ad803a02b63a680ad8a8a02b6056812d825a1a563748695884a028a1f9c85107e7230c16d412d8e9a04b600e812d8a8a04b6056812d8dd204b65bf812d884a04b640d812d94620fca056c81b015b09fc3a8401d8e9a00762d1801d9036007613b801d84fa0076096801d803a02b605686958caa1a5634a88948ea3220443d46958f3e188a056c2db015b214443c401d825a00763a6801d8a8a007640d801d84fa007613f801d815a007603d801d918e00763cf801d892a0076277801d8646007600e86958d2a1d4646787518dca1d463a8875784222dfa3a8cae50ea32bac3a8c7570ea31d443f3c6970fcf1f9c3ed48cf87e2216a34ac0890d2b144434ac6810d29231e40d88c7912a231e09688c78e9a231e32a8322815b04b4056c5a3015b206c056c277015b154c056c8c7015b2254056c655015b217c056c851015b1364056cb83015b0e24056c5cf015b02b4467c55916fd231e3d488bd89de095a096c5a3025b206c096c277025b1544096c77d025b0ec4096cb83025b0bec096474d8e9a22f65c588bd8b4622f613b88bd8aa222f640d88bd82da22f618a88bd82ee04b2016c0f7005b02bc01648a195da22863f68764913307942e5412d88f604b63be812d876204b642f812d970604b616d812d875604b6437812d89de04b609682568e9b15143a6c3150e9b05b43a6c81b0e9b15443a6ca350e9b05dc3a6caed0e9b0ec43a6c3c90e9b2ab443746f38e9a0eaa0f4c7a903d31e7c0f4c25703d3088c0f4c1e908d50c5640d83158fde0c5618a86f291071edc3ed488187f622065188ae490f7042443dc70110f7013443dc04310f71a145be48798efa0c8a375c43d08f1036e37e80db81b61baa42dc7c110b7216c0844869955a21a65b28aea85f70bec434c2f310d32e04434c869172521be5c1886f972621be2ca886b8f6604fa427c03f0211212e40f884b8842212e212884b880a2e32424c16906fd20762a28aec900f132c403c3d1100f110c29f47ff80220c8a18ac3150fff05b43ffc81b0fff2d943ffc7870fff1fbc3ffcb830fff21a43ffc2fb17011ff64ab87fd92ba1ff64ad87fd83622e2a3f7c16d0fdf0c543be47d980fa2dfa3a6c1530e991f161fb87c582d611ca0e6c0eb039b07343e2c84917011efe5ba87bf933a2cba3cbc189171519d62b0867584a219d237dc66d0df51e2e28881bc88bb203c22e43df82d60f7e3c583df8c360f7e1ef88ee87d30fa41e3478b88ee1e2e239878b87d215c23c2c3fb021d1e0601f8781809a1e063df8b8a8ee701f42604771809a04323a1ca5f1665164e2c98b9289d313a43a1c46b0e872fe429e472f96ea0dca393c2dd0e4f055426c472585b61c9607c82dc8e2f3c0c38bc7971e011c3640088468e172dfc385c0bf0e170fb43c941ff970607fe0ff870b95fa22f2363cb7f0d8f174c363c68b0d8f10ac363c0b902f917e630d85d28b0b1e4c2c2c2a70b0b16145c145e9809a17a62f48b8a8b37164c2cdc59b0d8d17a602185e9807e17a62fc85e88def182434d43578aaa0d5a375c2470dd71bf4375c0ed0b791ad62fc86b481b7036c2de46e196fe1b8626386e182921b861a486e1885a00b236bc1130daf02ac01646cd807e1b26021875c81a302e406843f397e20fca00fc01f1b9d139e00f8dcc802f005c469416d82da2dfa0e5c9550ffd04a64ab81ca81af0f24273401581ae0052085c6050215048609081288d8b22045bf46bf90be1e2a08bc033022d1aa640e88e28d0f220c5bf46859036233a228c60f08a1199e02686a88ca7297c3fe46358c0a1fba319c9610e2d155641386e081971c6c2aa4099819602622f8c84b16fd172e277880684cb099416d45c99706172617285c98b2a0b6a198c4cb066328c419845a79216169e5c585a789860b322d2c4f91669161657b846283a30fd40e8c3f703a115f642b830e8abf0d6c57841ab870e06ae0d5823e87fb0ff45c0455b8b9e156e5f485d488f711ec5c2455594c6155644c890288f71ea423dc81706e511be195846f8b4e2e321eec8d907b90f9e2d183e789f22cca1eec53507bb16ac1eec4f307bb1f1459543bb970a0eee37483b1970a0ec6428877c86d32db41b44385946a0e164128ae486d30fc41b4cb8b06d30fd41b4c3f706d30da41c2ca3515c90da62378369904a0c621b0c4f916610d065c283418dd20d064138372861f2e4c187c2f307050b8e5c282e3901a0b8e42f877c84cf2e34133c99d10f1))) (q (q (ReplayFast.packedGroup 6 0x9e2a9802784fe009e01381cb862a072e0f381cb8dfa072e0e581e9862a07a61fd819c83970fec0e5cb810397072c0f4cb830d5d079e2a981e784fe079e4b881e787ee079e5c5847e804f009c0f3cb9303cf00740f3c5a303cf15140f3c81b03cf09dc0f3c55303cf09fc0f3c1e703d30f240f4c82103d32e2c0f4cb8103d31bf40f4c1e903f725b40fdc0fd044d07a65c081e983d207ee37e81fb87f607ee40d81fb844e07ee0e581fa844f104448341e9970207a637e81e9903607a60b681e983d207ee5c181fb89b207ee0928b7e83cf09dc0f3c01d03cf0acc0f3c02703cf2e4c0f3cb8103cf168c0f3c55303cf09fc0f3c1e703f71acc5bf41e79702079e0f381fb864a07ea0f3c81b03cf079c113c16d03d305dc3c341e787f6079e40d81e783960672013c01d004f2e04013c5a3004f206c013c277004f09f4013c553004f09fc013c551004f009c0f3c1e703d307a4113c29d044f089c116c22d04870fec121c6fd0487090c152c48b039725a40e5c1cb054b2e2c152c7b7054b1c04152cb7d054b1c64152c6610fb5090e40d824382da090e21a824382ee090e2be877c845b0a74116c227045b206c116c1fb045b05b4116cb7f045b0dd4116c16f045b1e1c116c389045b054c34a422785b6089e26c822782a6089e01685d683f725b40fdc3f7033907a65c081e9903607a615881e9862a07a636e81e98d261e120f3c02703cf00740f3cb8103cf15140f3c81b03cf09f40f3c27f03cf15440f3c3c903cf0a940f3c4e303cf20840f3c4cb03cf2e2c0f3c22703cf0fec0f3c77103cf04340f3c04103cf010c0f3ca2b03cf2df40f3c80103cf1c640f3c76703cf1a540f3c1531179009e00e80279702009e2d180278a8a009e40d802784ee009e13e80278aa6009e13f80278aa2009e0f480279716009e0fd802797d2009e27180278ad2009e15a80278996009e113802787f6009e37e8027804e079e24581e78e02079e0e581e796fa079e38c81e78cc2079e3ed81e789b6079e3db81e787562e0a013cb81004f2fa4013c2b5004f0374013c0e3004f206c013c4e3004f22f4013c81b004f132c013c513004f11ac013c511004f009c0f3c69503cf21245bf402783ce009e5ca8027804e08b62778534844f0fdc113c96d044f0e84113c32d044f14dc113c5a9066d07ee5c081fb903607ee15981fb855e07ee18a81fb85e607ee36e81fb85d607ee18081fb866a07ee34a81fb917a07ee23581fb8a2207ee0f381fb83f6089e1fb82278dd206720fdc3fb10b507a65c081e9903607a641081e987ee07a64b481e9879207a615981e9855e07a618a81e989161bf200ec545003b00740f4cb8b03d307a40fdc3f7070907a62a281e9903607a600e81e9971607a647181e98a8a07a613f81e98e9a07a608781e9803a07a65c581e9903607a62a981e9946a07a657281e992d206765bf819d884a02b60a280ad805a11e2055c3fb10f500765bf801d815a007600e80ab8b4602ae40d80ab84ee02ae2a980ab8aa202ae055819d90e6067642f819d90a20676461819d9706067626c819d8ab2067619d83aa81571514055c81b0157056c055c74d01570074055c0ad0157154c055c27f015702ac0cec227033b28c40cec7d710f5056e50f87fa81570074055c74d01571514055c27f0157154c055c0ad0157089c055c12d01571b64055c6ed01571f04055c81b015709f4055c551015702ac0adc96f02b725540adc96102b70e640adc9d702b7273c0adc70102b704240adcb7d02b71c640adc15b033b14cc0cecb8d033b08b40cec1e9033b28ac0cec8a7033b1f1c0ce41e9971a07a609681e992de07a638081e996fa07a60f481fb958e07ee0fd82438e96090e2418243866a090e33885b2845b0014116c091045b105c116c6af045b0924116c2a7045b1ec43bf41fb8dfa07ee3ac81fb8e1e1fa20f4cb8d03d313bc0f4c71903d3010c0f4caed03d31d840f4caad03d30f640f4c7e503d3120c0f4cb9303d316cc0f4c23703d3095c0f4c75503d314241d5419d971a0676277819d8e320676021819d94560676453819d95da06763b0819d955a06763f2819d9726067610d819d8fb6067603f819d8cc2067612b819d8e8e0676124819d88d606760fc819d83ca1d520adc81b02b713bc0adc1ef02b72e0c0adc77b02b728ac0adcaed02b7199c0adcaad02b707a45c940ab803a02ae3a680ab8a8a02ae13f80ab8aa602ae05680ab844e02ae09680ab8db202ae37680ab8b4602ae40d80ab8aa202ae57280ab91ae02ae57580ab90d202ae0e180ab8156056e5c1815b97262262055cab501570f24055c12d01571f04055c81b01571eb4055c77b015702ac0adc81f02b7105c0adc42f02b71bf40adc15b033b0b0c0cec1e5027d056e5c6815b8f5a056e3aa815b8efe056e0fd815b85a2056e480815b8e8a056e1ec815b8906056e3ed815b846e056e0ad819d84920676166819d833a1cfa055cb9301570f24055c7c101570514055c01b01570b4c055c035015700b4055c77f0157171c055c5d501570a9c055c07301571444055c7b90155089e40d82278dd2089e1d08227884a089e1088227828a089e2f182278626089e15382278b6a089e0e182279706089e3d682278ef61dfa056c01d015b1d34056c5a3015b1514056c81b015b09dc056c27d015b154c056c27f015b) (ReplayFast.packedGroup 6 0x2e02009c01f002704cc009c1bb00272e0c009c0130667121c6f741bb803e06ee3cd8132803f005c00fc01f037736cc0ddc33303772e040ddc4e7037706ec6de4333802e0cce00f83338c3a36ca195c46f06572e2c195c32b06670ccc5c641339bce04ca27dc5151709138e10d84e3843e138e02e820c802f005c26dcd6f09b705b46b643338bfa0cce1998b7c899b132c266ca31111112365bf848d817a13ea244cb6f091305bc18e42a38546123223fc4f308ff0e5c46d43fb82de0fee2128380843b08743b043cf8dfe23aa1e2caff078b2bd43e143bf94660efe3d083bf8e220efa1d9c18f076706841d9c24b076711ac1d9c4af0a790e460aa822086771ca443843399136193a18ac8a306710bae7a782eb87523d32166c319059b0c8c166c79f059b195444a407985d601e6409807882ef068c3b24079867601e60bb807980f20b365c182cd85ca0c8a03cc2eb00f30c5403cc3a900f301e4166c9d9059b277c166c9d5059b0214166c851059b1fe4166c4cb059b0b341c8c8d916550dae3cf8390866f235c46c432194aa0c86532832187b20c86297832187661d9a175c17705d70cec175cb8105d70bac191431580f20c564ef831593b20c5651883158ff20c5619d831582ee0c565c0831585d60c5618a8321904a0c7a18ac079062b277c18ac9d9062b28c45724079864201e64898079971a01e648d8079971601e61e7807987ea01e619d8079862a01e64ef807993c201e64ea807982ee01e603c833786d60cde47283378b1e0cde2b08337866e2e021b5c4cd06d710641b5c63506d70fd41b5c8e506d50c861e7832187ea0c8619d8321862a0c864ef832193aa0c860bb832187520c8619083c586460f1623183c5878a0fee29a83fb8a720fee30c83fb89720fee23583fb80ba19fa1e2c3a9078b0f141fd432186760c864ef832193c20c860bb832186460c8618c832188360c8632a832186422e021fdc3fb0a6d118e2a28b2a87f714741fdc5c30b1d0f3e11483cf879e0fee5c683fb92260fee48583fb873e2e2a1e7c177079f277c1e7c229079f0cec1e7c9e1079f0f3c1fdc3a907f714e41fdc3fb08c7106c5c043fb84520fee1e783fb8e2a0fee25c83fb88d60fee18c83fb831e0fee19183fb8caa0fee3ec83fb8642086a1e7c319079f0c8c1e7c41b079f19541e7c32517010dae153836b8d0a0dae0d1828086af096438e43218f3e0c8219dc9d506770f3c19dc17706770cec1abc9df06af27341abc35706d70c641b5cb9306d70dac1fdcb8307f70fec231c76908c7118c14e43c589860f1627983c488c708a4231ca8108c70ea4231c8d908c714e4231c12b08c712e4231c50708c71a0c231ca6508230eac08343fb97260fee0bb83fb86460fee1b583fb97060fee16f83fb955a2e021f9c77317190f3e0bb83cf93be0f3e1ab83cf86460f3e1b583cf97060f3e16f83cf97020f3e18c83cf97260f3e4ec83cf955a0f3e40783cf859a2bc21b5cb9306d72bdc1b5c33b06d727541b5c9df06d727341b5c35706d705dc1b5c31906d70dac1e7c9e1079f10041e7c5a1079f2b3c1e7c895079f1e7c1e7ca85079f169c1e7c3a9079f13bc1e7cb8d079f236c3ec436b97260dae57b8b3086af05dc1abc65506450cee1ab833b86760dae5c0836b97260dae4ef836b93aa0dae1b583cf97060f3e57b8b3086d705dc47f435786760d5e1ab836b82ee0dae5c088fe86af2e0c1abc08506af0d5c1b5c9d906d7277c1b5c82515c90d5e5c98357810a0d5e42b8357904a0b3626582cd93be0b364f082cd912a0b3654a82cd89da0b361668b8c86772e4c19dcaad0677276419dc9df0fc10cde0bb833788320cde19183378caa0c963d483219016225218ac0bf16fd0b865bf82e181860b82180c80f10d108de5958237846e2cc217ec71905fb198444142d396620b4e6188b32856b05ac3e942a7904a0d5a152cef1054b0dac152cf0d1e410a765ba8b2a84871e8c44a422d83f21d1a113c2eb044f12245c041fb970a07ee12781fb864207ee5c081fb85ca07ee0fd8b92803b089c00ec01d0631089e00e822782ee2e120fdcb6309ed07a64b48b8a83cf2db40f3c96d15c9073e0b681cf8d1e073e02188a883970bf45ca41af970206be15a81af97d20aba0cec3f7033b05ac23c410182d604060ce810e81fb2e4c07ec10101fb164409f401d96de0072055c3f10e01009e5c080278566009e0d78027838a1d9200ec545003b206c00ec01d004f2b94013c8d7004f1b9c013ca310931007607e801d804e007613f801d803a02ae4b480ab93ba02ae5c580ab8156072e0bb847a803b03f400ec545003b0fec00ec027003b00740e5c81b039709dc0e5c553039709fc0e5c55103971ea40e5c4f5039728c40e5c1cb039f2bb40e7c10f039f04240e7c043039f07a40e7ca31039f1ea40e7cb81039f206c0e7c2b3039f073c0f3c69b03cf1d7c0f3c71b01ad072e0b681cb82ee0dca07ec01d01fb2e0407ec55301fb072c07ec6fd01fb03f40f3c411079d072e2a281cb9036072e01381cb803a072e13b81cb8396079e27a82b083970c540e5c21116fd009e01381cb803a072e2a281cb9036072e13b81cb84fe072e0e581e78562079e1e481e795da079e27784a683970fec0e5c3150397043c0e5c971039725b40e5cb8b039704b45bf4027803a009e5c080279036)) (q (ReplayFast.packedGroup 6 0x2ec063c383018f03e4063c0c7028902ee05d86af81ee05121e0c3c117011a861f1883e8d2b0cd434acc1d0ef11a4e436869390862392347c31102f91a1e1148b2a8bef203c2fb468584ba1a162b989108cff05b43bc466d94ba089a334c445029111365c9844d84b6113615c844d889a0e0a133cb8d04cf29ac133465b844e2e32325c80f07611636026858d80861636518858d8b1a2e2a322cb850c8b206c1b9463d970a18f640d83348c5b05b4316c1690ef9187640f861d933a1876263861d80fa2e322d0cb930b4310242d045fd87322b922fbcaad104116865c985a18b4217de3b485f795ea17de55c82488bd700e42f5c0e302250ce65c683398cc20ce22ebc99d0f1907a626581e9899207a60f4844a8b930f8c2e4c3ed0ab115b630d84c68913109c244c53d09132e34244c229044d03fe21f80ff89120922034c51300d3144403440fd81fe03f201fc75b007f00fc2b641af84aa06ba2bbcb6f1709111e2098644855705ac155c44705570354155c61b08f106160c282ab855635122b6c8b916f914a642785298d6a04220e0ca2103831a7c3ae411b8382046e334811b96fa046e08d8529971a14a603b8529818615b20e0c529038315dc0e0c11b038319a40e0cb8d03832df40e0c42103831aa40e0c1c1171515de5b78b848a6305b4298c6e9063114a6334852996fa14a608d8529971a14a603b8529818614a629485318ada14c2132c265170514c65b5853196fa14c603b853188f614c60b685308a5319a4294cb7d0a53046c294cb8d0a5301dc294cc190a53030c294c5290adb05bc474452996fa14a65c68529970a14a65b785298ada14a6343852986fe14a63cf85288adb2e342b6cb7d0adb01dc2b6c27b08fd14c621084c68a532e34294c07708fd09ee13d8b8489132bd4598446988d22e12052c6e9014911a637484a0863b0c745c24437970a10de5af8468814b2da4052419780ea065a1c0c16b0259046e08d8381884a0e060b5838086fb2bfc3c842a3854618b2182c4f30e290a7e14f8304869f25ac1a7c90b13c50c76374872e857b2db4203427b8f3e09ee5c2827b96de09ee0158372844f267414e41a5857a10da0c4cb5f03132bdc169411b9832046e336811b8cb6046e08d818982de06260c481a584f606965c981a586fa069653581a5834a089e18e8227844e0d3e008834f869e2e0a1bec65b06fb19b41becc1906fb06241bec27b06fb2e4c1bec66906fb046c1bec16f06fb2df41bec38106fb207c1bec37d091310a4244cb2d09131224294c3c5044d0df6114872284f72d6c29841a594d606965b781a5885217220c4c11b031305bc0c4c66903132df40c4cc19031319b40c4c65b0313030c0c4c1a503130c640c4c323031301d40c4c381031305040c4c81f031310740c4c4af031313140c4c4cb0313130c0c4c5e3031301d40c4c4b9031306440c4cb83031319540c4c18904f708a439141a5823606960b781a58632069613d81a5823606960b781a58cd206965be81a59832069633681a58cb606961be81a5972606960d28529883614a65c085298a5215b65c1856d869e15b6428856d8f5a15b6124856d8ba215b655a863a8a532e4c294c11b0a5305bc294c2e506450df608d837d82de0df6336837d8cb60df65af837d85a60df657b837d95ea0df65c1837d84920df614888f282372e1408dcb6f0bad045e08d811685370a6c1be425f8aee097e2b6825f82aa1b0a0c4cb8b0313183c0c4c0cb03130d3c0c4cb2d031309240c4c52903132bf40c4c2910313062412fc25f0bd722c42f5c24d0bd71ed42f5c7070bd71dfc2f5c17f0ec117965f585d48bc71e7c31e45d78bae178e42585c88baf19a42ebcb7d0baf175c2f1c16b0701175e03a85d78852175e11485d7833e086a0a0c141029106461d581918b8606460c8822482832f540a045c98186172637285c982d6131a2e1c3ab0b87092c2e1c4e1043d14c648c8531921e0b4a26dc1190291069611481a594d6069629e81a5834a0fee03a821a869f2bfc1a7c991165909ee1a7827b87f609ee5b5827b869e09ee13d84db89b614c65c9853185ca14c65c1853194ba14c660c85318cda14c632d8531869a089a26dca5d09b7136c298c5311705136e1a784db802209ea1a7c27b069f2e141a7c541069f30641a7cb73069f1ea419a432b9462079a0c2c4db069d002e195800a8027004c0c2c1850c9510de0c28e3086fb0cac770401f803e379a1b6c1851c650c7e0c28e34860b0cac77142eb86563b9200bc0171b6509ee175827b87f609ee13d830596e60c16372830585d60c1613d830581860c16182847a85d709ec175ca5d05d705ac175c2eb063f207c1c042eb96e62caa152c8e7098d09ee5c2827b82d20c7a07ac27b1709000617580019df6000677b80019e220006792800186da000600080f5886e03d607a82a59ea60a9638b82a486f30df41bcc3790b870e2c03445a784a2164605f828a8a5f25a41c2451d8a821dd228ac25105fd04361f5810c8a0f1b8c15944cf92d2133a273c0bf09cf2e0c273c25109cf0acc273c2b109cf02dc273c6b309cf031c273c125028110ce411843289b305b426cc6e909b30c44363448780fa087a237c1950ee50cce1d48333903e23820ddcb830377096c0ddcb830377047c26c4133826606ee30d85e4826710f42f540fb81f6) (q (ReplayFast.packedGroup 6 0x1efc1a1cbf3068712c41a1c3430a0b170c282c24b0a0b142c282c0670a0b01bc282c50507791efe1d083dc8bfb2e0c2fec3e10a290be65c182f997260be617c886a8abb2e4c2aec46b0abb124c2aec55d0bfb095c2fec4f90bfb13842fec3890bfb15a4125455d8926107e3df841f8452095a1f0c96d07c3308c1f0c8d707c314bc1f0c3dd07c30e845c5436d80fa0db627984e2868714dc1a1c5df068712c42e142f3896214da0ebc89303af086c0ebc22903af13ac0ebc1d71669029605f80a4818f0eac11240a59702029606380a58bf2029611c80a585e6029603e80a5814a0d0e1b6834387c20d0e421834386220d0e598834389f20d0e57b834397260d0e23583438ab60d0e2f88343898e0d0e1a1841f8856107e345841f907e107e018841f8aba107e2c384e887c305b41f0c16911a90db6063836d85e60db603e836d97020db62fc836d97060db616c836d89b20db628a836d97260db62a5836d82d60db6421836d91fe0db61b68778814b2e04052c823014b0f84052c0a5083f05a418e43e197020f865c183e187c2107e0b488fe85e72e04179c0c705e717e4179c23905e72e34179c99d05e705ac179c41f05e72cac179c18905e72cc4179c00705e72e4c179c4f905e71584179c13f05e70bcc2fec825066917e60d085f98a920a0220fc16b083f2e3420fc99d083f2e0420fc0c7083f2e0c20fc251083f10ec20fc287083f152c20fc8ff083f0f8420fc311083f156420fcb31083f13e4100c2d5040308040a443e190460c721b6cb8106db0d840a642d997020b662b082d8863f2e0418fc57f063f1c5420f40a5814a0c7e211831f88362e4a063c16b018f210c063cb81018f14bc063cb8b018f031c18fc07d063f2cac18fc007063f0d0418fc5f1063f131c18fc0c9063f10ac18fc6fd0f81031e29780c79716031e0b580c79086031e5c080c7971a031e18f80c78472031e3e080c7818e0db60d0836d86da0f860c483e196560f865c983e184520f86235825686db05ac1b6cb8106db2e0c1b6c8ff06db14bc1b6cb8106db20941b6c16b06db2e341b6c31f06db08e41b6cb8b06db1f041b6c0c706db2e0c1b6c0d906db0f841b6c36d0bf327742fcc5f90bfb2b942fec213094d0db64128372818f1644063c5a7018f0a04063c299018f0a3c063cb83018f0624063c2d3018f13e4063c13f018f031c1b6c5570df90c7e5c6831f82d60c7e421831f96560c7e211831f857a041217bca310bf9007e00f82f6802f005c6e442f785ee0c7a167c2cf06d91f863638b7e80ef01dc5bf437986f22e32080c10116fd1f5e5ad891e8f271e4c5bf41e9903607a22fcc5f916fd1b1661986c48557037c155403f809a00fa385c3e30e15005600680148f8b1f5c5c247918f222dfa3a6c96d0e99117622e8b848c97192c5c244db89b62dfa3bdc16d0ef5178e40c85e284f720a413d46fb92ca1bea0ffc9690f8907f60fe81fe8fb32d6c44546a18d422e12201c66b0805027e0b3809e8d2b1a545c2414182822dfa19dca590675156e2ad8b928d7f15043f745338a662dfa319c6770c65141e2fb8b928783115c41f42d987822e0a0fbcb9303ef2e040fbc85f03ef20940fbc1f705b31f643ba414d84a205362a0814d90ae053616c814d85b60536359814d8a0e05360a683aa81ff258407f46b38a821ace35f86b38d660ac23eccaad0fb320943ecc3010fb32bb43ecc1f30fb31d2c0ba47d790a20cd23c9c61b0f251f4e57984d48f8f2bd43d544e79706139e12884e68e1b289c386c71f0eb917b60d185ed833e17b626b85ed96fa17b651385ed8c0a1c322f0c7090bc317842f644338e6210ca3e1c50504951eae4c88b348807259c20147a18bfe1e863f88b82865720a4195479b82da1e6e0b48774858f2e34163c2c708151e4603e88e88da32e0c368cafd0da116f612e85bd8ae616f23c6c1a30f1b06543b0444d85921132175c19f05d7033414042a184ba0a8614980fa84b30a84175418d831a096612c828a8ea3257c3a847878a322e523c2c73915d51dfe02c8b94815302a45c244a1970a128637484a190321282054c80b0151027e038809e8ef701fc2e9475798521de23aac5c902911d464cc87f28e9b0fdc3a6c96910b115363aa854d8e56153235cc81f0d711d16114874584261d1632184c6898301d4260c6af0983067c260c4c10e8b08a43a2cb8d044d1cfe0d188468e5f2e14397c82304f51ca60ca83c28e4b294c392ca630499139e05b84e78e4a139e10084e68d431de4350cc230ef91a3e188868f8d1e1a863c986a1971a1a8640f84048117022c3504723970a1c8e3cf83348e3b1e7c42446cf849a1b3e1e886ce8e2f0684206459f8eb62bb22b5c1a10ad7154414043c197020f0612883c185f20f0628a83c185620f0615983c1878215ae2a5856b8d6615ae2cf856a8cdb1454336c54b0cdb19b438bc68f17191c56515871594c61eaa26dc15f09b50fee0cf83fa8a7713cc29d416382b2058e0b187488a771dcc29dc07d0a7714ec37fc1a10dcb063c2e146e384a21b8e17c86e38b221b8e10182da858f120c2d9407780ea01de0a48077858e089200cc7650033102c00cc75f0033068c00ccb7d0033010c00cc07700311b1e30e8b2a8d8b2554362c7390d8b10fc362caff16611ad633381088d5f067c1fd434986860d261a48382818f) (ReplayFast.packedGroup 6 0x29605280a9815208063cf82019016080629782019716080610083e182da0f8605f83e190860f8659583e193ba0f8611483e195ca0f861d0868084030ec4100c16904030414100c0bf0403210c59540a980d602a642880a9901602a63e280a9912a02a60b680a9817e02a625a80a990862caa052c0a5015301ac054c0a9040308041f0407980f2278a1f0c85f07c32ab41f0c80b07c30c041f0caed07c325541f0c74b07c305d407f439d96560e76572839d8452129a0f0c39d03c313840f0c4eb03c30e840f0439d84ae0e76179839d89760e761d0853485e71424179c89f0759080605482018f3e08065c1820180d608061ce8201817e0806297820197160806405820182b608065c9820193a208060b5820187c20806114820189c20806279820189d6080659a8201971a080610082f385e610465be84118742104638a841183c2104613c8411849a1046120841193b216ca1f0cb8307c3095c1f0c50907c314041f0c32d07c30e841f0c4bb08210e76035839d90160e76572839d818a0e765c6839d933a0e76253839d84522caa179c19f05e701d4179c867044902a605f80a985e602a60b680a9908602a6054839d896a2caa054c2f301532774054438b91560d2a054c0a9071713ac1c5c06b0717202c1c5c4a715c902a603580a981520e2e035838b90160e2e19a838b85e60e2e4ee838b85e60e2e2a0838b817e0e2e0b6838b90860e2e035838b90160e2e598838b95d60e2e27c838b879221aa179c06b05e7202c179c8d505e705a4179c32305e7150444a420182b6080610082f3831e0bce17983f284032e2c100cb93040311ac100c2010717095c1c5cbf3068713840f042f384f20bce3d982f38e4a1692100cb8b04032e4c100c46b04030e8429b41f1899607c651a81f18a6e07c61d08b8a83c311ac0f0c2f30495029605281e180d6078642881e1901607860f081f1817e07c631681f1908607c61f081f195ee2cc20f0c06b03c321440f0c80b03c31f140f0c89503c305b40f0c17103c319c40f0c6f91665055e0a48157907a131a052c06b014b2e0c052c0a502af2e340abc07d02af13cc0abc15703c31e7c0f0c77303c3224c0f0c21f03c306840f0c3970419055e06281579016055e2d381578346055e57681578fee13fa062ca35018b13345c540a5933a029603580a58a5e02965c580a5814a03165c980c5818a055e4ce815784522caa062c80b018b2ab4062c4a715d902965c180a58b4e02960d080a5817e029611c80a588d6029612b80a5845202962d286e280d72e04035c0a500d71e7c035cc2300d70d0c035c55d00d702fc035c06b018b1304062c0c502af2e340abc07d02af13cc0abc77302af23340abc48702af0e2c0abc39d02af055c0f0caf703c3215c0f0c62d03c3210c0f0c31103c315e40f0c80503c31a2c263415789e6055e03e8157817e055e11c81578bf2055e5c981578ac2055e23581578766055e274815782aa055e0f0815783e2055e1c48157877a055e35f8157821e055e1888157898e055e2c38157900a1a2a062cb7d018b0624062cb81018b02fc062c239018b17e4062cb93018b11ac062c0c502af25a40abcb8b02af130c24440c59726031623580c589260316261848880d70294035c79f00d72e04035c34300d702fc035c23900d717e4035cb8300d70944035c0c500d72e34035c07d00d713cc035c8cd00d7121c035c38b00d70e74035c5c300d701ac0abc1df02af12bc0abc56302af0ef40abc42702af054c15740c5814a03161a180c58aba03165c080c5817e03165c180c58876031628a80c58a96031610080c58bfa031612880c5818a055e5be81578bf2055e611815795be055e0ab86dd8f1a1b7618f86dd85be1b762a086a082af2e0c0abcb8102af09440abc0c502af055c5be4201970608061288201817e08060b682018622080616982018ab2080627c82008bfb26742fecb830bfb09442fec0c50bfb2df42fec4930bfb2e0c2fec5150bfb0e7c2fec22911c9157605f855d8f3e15765c0855d8bf21576374855d984615764b6855d8aba17f626085fd96fa17f62fe86dd83121b762828b8c8bfb08e42fec5f90bfb2e4c2fec5fd0dbb158436ec6dd0f872e343e1c13f0f8713cc3e1c7730f87121c3e1c155076515764b6855d970215762fc855d97061576128855d88761576143855d833e15762c4855d96fa1576282855d971a1576249855d87420f721a1c0bf068702941a1cb81068705ac1a1c84306870d0c2aec3e10abb2bdc598441f8a16107e5ca841f8a1a1f0a1f0c79f07c30f8420fc239083f130420fcb7d083f2e4c20fc7bf083f0a0420fc2ff083f068420fc41f0abb2e342aec39706d9107e5c9841f88d6107e45a841f851e107e14c841f8aba107e09f841f92d2107e27c841f883e2e2a3dfc2390f7f210c3dfc52f0f7f2cac3dfcb8b0f7f08a43dfc7c10f7f095c3dfc47d0f7f03743dfc0e30f7f14443dfc5130f7f11ac3dfc3a30f7f2e543dfc1a10f7f019c10d43e18f3e0f8626083e196fa0f8642183e198460f8637483e192da0f861f087bf85021efe0d087bf831e1efe28287bf971a1efe2fe87bf95ee2cc22fecb930bfb1b742ae4505872e0db21a1c16b068702941a1c79f06872e041a1cb83068717f41a1c5150687169c1a1c239068706841a1c52f06872e2c1a1c7c10687)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e54038c99d00e32e34038c46f00e3203c038c71d0c3900fe0b48200801f2e0c007c033001f00fc007c071001f0634007c795001f01e4007c195001f17fc007c6bb001f01dc007c3f7001f0e64007c169001f25a4007c15f001f059c007cb8b001f1324007c771001f0134007c345001f076c007c1f7001f003c08cc119027b13ac09ec535027b14f409ec089037904663208119871a06b203bc51700ef065403bc86d00ef203c03bc18d00ef235c03bc30100ef2bac03bc3c900ef01dc08cc4eb023314d408cc62502330ae408cc2c9023311841c14077972601de1a280778c8201de230807681231adc5c54079806601e603c809182d60e6203cc03300f301e4048c4bd012313ac048c5350123101c048c397171901e63ca807980f202460488119972604665c18119806604660c6811988d6046601f8119901e046608c813d884e04f6265848082330af45c64091901e024642f872280f31e5403cc4b5053901c64b6807183f601c60388079933a01e65c6807988de01e61808079972601e6397807985ca01e60b4832280e32054038c53100e30634038c07100f311bc03cc86d00f3145c03ccb8d00f313dc03cc1b900f32e4c03cc1e100f32e2c03cc34f00f3112403cc07700f313ac03cc55700f311343124077972601de23580778bca103a038c81500e307ec038c07100ef1e7c18e407183f601c60b78071800e0a7201fc033007f2e0c01fc079007f05ac01fc077007f063401fc4c5007f00fc038c81f00e32674038c01b00e3131c038c70b00e30514038cb8d00e301c4048c10f01230424048c1190123109c048c00d083d01de0cd80778a920f0a01fc7cf007f07c401fcb85007f063401fc4c5007f024401fc86d007f00fc03bc14100ef2e4c03bc85f0d4100fe107803f831a00fe262803f832a00fe1a2803f849600fe14b803f971600fe237803f971a00fe485803f8a2e00fe36c803f8dda00fe03b803f8cd200fe5be803f80fe00fe35b803f8c1200fe44d803f845200fe392803f8e8e00fe29e803f8c4a00fe3ce803f8e6200fe384803f82ba00fe181803f827a00fe0f7803f972600fe4b4803f83b600fe42f803f8e6600fe01f818b8316066613a85d881231f3c048cb8b012307c4048cb8501230634048c4c5012302440ccc199046b0f0c11acb7d046b066c11ac267046b109c11ac09f046b17c411ac123046b046411ac5c9046b107c076c039021102462a5809182820246472809182fa024634780919726024604880ed87c603b642f80ed821e03b655680ed92d203b640780ed8fae03b607682358eb208d60c080da84072e14101c16d04071d5c424417d8a9605f6203817d82fa2e320f8c16903e312d43494079806601e603c81f1970a07c637481f1970607c60f8820385c62e4a0f8c18d03e313140f8c14103e30a040f8c19b03e311ac24441418a9205062358488813b02745c24079806601e60a0807980f207c64ce81f1971a07c623781f1901a07c629881f182d20b3203cc14100f300cc03ccb8300f325b403cc16900f3001c03cc1f100f32df403cc60500f314c403cc32300f30b9403ccb9300f3001c03cc1f100f32df403cc07904072034101c697040719ec101c6790407001c11a40798cb201e63358079881201e20f8c8e5033105060b48318806700cc3ca4135970604d62b281358ac604d62ac81358e4e04d639682dc813b1e7c2114033814a00ce019809d817e02764b4809d97160276035809d901602765c1809d959a027656f809d898602761ab809d841e027604e813590be04d609a81418c5a05064b48141971605064448141971a050642f814192da05064b781419016050608481418e020506021814196fa050638a8141828207c629e81f18f1207c640181f195e607c614581f187b21e320a0c229028313840a0c3d50283092c0a0caf302830a5c346413585e20f4a04ecb93013b25a404ecb8b013b02fc04ec2f107a500ce0358033813a00ce0528033901600ce5568033828200ce5788033970600ce05f8033841e00ce1ab803390be00ce3ec8033899600ce51a8033971600ce0f88033894e00ce1d080338f1200ce285803389c200ce401803389f200ce1258033850e00ce1458033826a00ce28680338b1600ce101803386ba00ce16a803380660f8609187b88283202c0a0caad02832bc40a0c0bf0283210c0a0c4a7028308a4595409d814a02765c1809d9726027604e8141817e05063cf814187c205065c681418f3e05061ab814183c20506249814196fa05060cf814180ea0506222814087c301f41f0c4f307c313941f0c3b30ee50c865c18321841e0c86145832185920c8615c886a85e30d5c178c46b041f0684107c549050102765c9809d814a0276035809d901602765c1809d841e02760b6809d8dd2027605f809d86420276421809d853a027611b809d96620276082809d89f2027619a809d85f6027604e82f195e20bc61e482f18fda0bc643582f188160bc60d082f18a920bc61788b7c813b05b404ec80b013b28d404eca2b013b0f4404ecb8b013b0f6404ec3ef01390c8605f83218dd20c860b6832190160c862038321971a0c862f883218b920c86084832180860c8619087e0841f01ac107c80b041f2354107c375095108061728322815314d4054c619015312ec054c20d0153063c10740a580d6) (ReplayFast.packedGroup 6 0x1ce5c08073817e01ce4218073965601ce52e8073971a01ce03e80738be201ce2638073819201ce21580738dfa1f22038c0bf00e319c4038c843165500de5c2803782d20c62019c2a3172500660b58019803200ce3ca803380d600ce01b803394be00ce114803387f600ce5be80338bba00ce0d18032806f006401bc795006f01ac01bc7a9006f00dc038c0bf00e32cac038c84300e305b446a4037803200de5c08037817e00de0b48037831600de42180378df200de3388b2e806702fc019c63511a100660078019803200ce01980378f5200de405803790a200de3cf803780f200de114803787f600de5be8037823200de05f80378c5a00de1078037908600de01b80718ee601c61458071850201c61748071843601c61118071971a01c62bc80718d8201c616580718da201c60328071911a01c60c4807195fe01c61ec8071875201c65c9807180e201ce0a08073852601ce2658073898601ce2c380738e9e01ce5c58073917201ce08780738cfa134201bc033006f003c01bc80b006f01e401bc019006f1ea401bc851006f1e7c01bc119006f12d401bc229006f0fec01bcb7d006f02fc01bc62d006f18d401bc843006f083c01bc1a3006f063c01bc135006f0a1c01bc03700e72cc4039caff00e30974038caf700e313e4038cb9300e304fc038c89100e311ac038c3c900e314f4038c5cf00e318ec038c58100e302ec038c2d1021d00de1438037845200de1fd803796fa00de31a8037857e00de1498037806e01c603e80718d8201c65c6807194a601c201bc149006f087c01bc03700e700c4039c073027b09a409ec26b061104d60c78135801e04d6405813590a204d63168135817e04d64218135841e04d62a581358af204d611b813595ee04d627c8135972604d60a0813588d604d626581358af604d62c381358f1a04d62ea8135821e04d61ec8135805a04d636081488233003c08cc3bb023305a43384079806601e6007807990a201e64058079817e01e6316807990862caa038c3d900e30a84038cac90ec100ce5c2803382d20c6200cc00f00331e5400cc80b0033214400cc3350033225400cc16d003319c400cc0bf0033210c595400f801e00664128794801f0064007c00f006722ec019c7950067003c019c7a900670064019c0bf00671e54019c03300e301c403cc48100f305ac1cc4071970601c63ca807180e201e61b98079912a01e6424807985f60c8a038c01900e302fc038c16d0d2500ce518800e804f13cc013c327004f0684013c4bb08d9006600780199706006603880199462006603c80198f52006641280198032009e5c0802784a2009e05f802785fe009e2d380278346009e27a802795ca009e57680278d36009e3b2802787ee009e0e78027826a009e0138033824e00ce52c80d6804f28c4013c825004f1ea4013c1a3004f1d94013cb83004f2e04013c251004f02fc013c1a1004f067c013c033004f2df4013c2a7004f009c08cc0d702331c9c08cc715023304c408cc4e51719006600780199462006603c8019904a00663d48019803204662ee81198f4a05da00ccb83003301c400cc00f003328c400cc07900331ea400cc1190033062c00cc0bf0033209400cc4cf003313d400cc7f900332bb400cc03300332e2c00ccaad003304f400cc1cf00331dd400cc8a100331fb400cc1a30033302c00cc019029b2df40a6cb8d029b01d40a6c99d03ad04f6007813d80e204f6518813d80f204f6412813d95da04f63d4813d8d3204f63af813d835a04f63f687748233003c08cc07902331ea408cc0bf0233209408cc54102331e6c08cc843165501e65c2807982d20c62038c00f00e32e0c038c79500e30464038cb8100e30944038c07900e30bfc038c5a700e31524038c54b00e301c409ec229027b297409eca5f027b2e3409ec07d027b121c09ec4d9027b1a8409ec3ab027b0bec09ec56309cd01c65c18071823201c65c0807184a201c617f80718a9601c62a4807185b201c65c980718f2a01c6038813d87ce0532038cb8300e3003c038c071027b1e5409ec119027b2e0409ec13d03331ea40ccc0790ef104f605f813d82da19b208cc00f023301c408cc0bf02331e5408cc7a9023304f408cc119033305a4101413d801e04f63ca813d901604f60cc813d827a066e0c5819b8f52066e0cd81bd86e606b60d181ad970606b600781ad817e06b63ca81ad901606b60cc81ad806606b63d481ad82da06b636c81ad8dda06b642181ad8cd206b659a81ad80fa06b603a81ad971a06b65be81ad922606b638681ad8e1206b62d981ad858e06b612088628337202c34d41998bba06663d2873e827b02fc09ec795027b202c09ec00f027b04f40ccc2810333068c34d413d801e04f605f813d8f2a04f63d4813d901604f62a0813d8f3604f642188e480e302fc038cb8300e3003c038c13d00e32e04038c24f00e31ea4038c82300e30944038c43b00e30a1c038c12700e3152c038413d801e04f6292813d8f5204f6408813d827a066618e818b82d20c8a09ec00f027b149409ec531027b15041924071970601c65c0807184a201c637480718bda01c6038813585be147208cc04302330fd408440338e3a1b1a007c0bf001f00cc007cb83001f003c08cc5ff170101e60b488fe80ef23f419a4071970201c609a82b2801f00cc007c00f00e3)) (q (ReplayFast.packedGroup 6 0x10c04fc0e9013f1d7404fc1a3013f0a2c04fc5a7013f18a404fc299013f0a3c04fcb83013f10dc3244079801e01e605f80798ad601e611c807980e601e65c68079809a01e600c80798d6201e635680798a2a01e61758079900a01e617f8079834601e65c1807996fa01e63ae8079916a01e62498079808601e614c8079851e01e632f807987d601e621b864880e7003c039c0bf0a650136412873680330064026cb85009b05a418c4019832a00661e18019809a0062038c37300e32254038c655031500660078019803201c6413807192da01c6358807191ae01c637383ca809b0654026c019009b25b4026c00f009b209c026c0bf009b28c43564019832a0066026801982d200665c28019801e006605f8019803201c65c18071831a01c622f8071878601c62fa80718aa201c65c08071901e01c610180718d7e01c6316807190be01c63328071827e01c61e4859e809b0c64026c195009b02fc026c399009b003c026c019009b2e0c026c18d009b117c026c3c3009b0a2c026c5f5009b1544026cb81009b203c026c301009b235c026caeb009b2e4c026c3c9009b1654026c09f009b11ac026c13f009b0aec026c53d009b16a40a24019803201365c2804d82d20c6201fc52f1715006605f8019803200fe1fb803f873200fe4b4803f82da00fe0b4803f971600fe3b8803f832a00fe05f803f8c9600fe5c0803f809a00fe145803f852a00fe26481da8033006401fc073007f2e0401fc195007f214401fc80f007f01c401fc0bf007f003c01fc45f007f0f0c01fc2e9007f120401fc551007f16ac01fc8d7007f0c0401fcb93007f28c401fc53d007f00fc03cc46b00f307f403cc27907a101ce0ca8073803201ce0b480738ce201ce05f8073801e01ce1e18073851601ce2a980738b5a01ce19180738df201ce1768073966e01ce090814480e305a4038c67100e302fc038c00f00e30654038c72900e3062c038c56b00e3117c038c84300e30a2c038c4fd00e316ac038cb3700e32e34038c22300e3086c038caf700e31be4038c6f100e30194038cb9300e32e04038c6b700e31fe4038cb8b00e328c42e54019803201c605f8071801e01c60ca807188be01c6412807186e601c63ad8480803302fc00cc00f0033065400cc45f00330064038c87d00e31d6c2404019801e006639480198b46006605f8019832a0066145801988be00662b58019814a00665c0801984a600664128019866a00665758019886e00662a08019879204fa007c00f00331ca400c4037970200de06c81ae801f00dc007c00f00e30064038c4c900e32e2c038c5890a5d003e007807180e201ce23883dc80e3003c038c16d00e300dc038c16900e31ea446a400f80e6003e01b800f801e01c60828071853a01c605f8842801f0064007c073001f01c4007c00f00f300dc03cc11900f30f7403cc46f00f32e3403cc18900f30b4c03cc4f900f301e409ac135027b02fc09ec80f027b029409ec399027b1d6c5724079904e01e60dc807980f204f6230830e826b006409acb81026b003c09ac037026b01cc09ac46f026b2e3409ac189026b2e4c09ac071026b02fc3df41199176046614e8119817e210a052c80f0f89027e41282f680e700dc039c79f00e501e63748079904e1df2039c07300f305b403cc16911a901ce2038073971a01ce039807994be01e61cb88d880e700dc039c29d00e702fc4214071801e01c601b8071803201c60388073832a01ce0398079845201e645d8079843601e6111807980fa01e65c68079831201e65c98079828201e60328079817e0a2a039c01900e701c4039c03700e7089c039c46f171901c603880738f3e00da038c01900e3003c038c03700e301c4039c19500e701e4039c073013f2e4c04fc0bf013f0a2c04fc09f014b08a4052c8bb014b088c052c0650281027e01b809f8032027e113809f88de2e3203cc079013f05a43384079803201e60b48079817e1a4a038c54900e300dc038c00f00e30294038c07900e308a4038ca6500e3297c038c53d00e301c404fcb93013f1a0c04fc437013f2b3c2554071803201c60078071806e01c60528071880e01c65c6807180f201c652f8071813e01c611480718a7a01c622e8071970201c62bf80718a9201c630980718a2601c62a0807080f3003c03cc03700f3029403cc45d00f315fc03cc54900f3006403cc3e700f31fc403cc07902332e4c08cc54102331cd41c440a5896a029623180a5817e02960b4884280e3003c038c03700e30d04038c0bf00e32994038c22900e3101c038cb8d00e3162c038c54b00e30064038c77900e30cd4038c16d00e32b84038cae300e3197c038c1b100e30c44038c10f00e317ac038c83f00e3013c038cb8b00e301c4052c0dd014b0d94052c415014b0de4052c315014b08fc052c3a9014b194c052c06906f501e605f8079803201e63bc807982da1a4a039c85700e719fc039caf700e715e4039c0bf108501c62a58071972601c642b807195ee01c63bc80718af201c64e3807182fa01c640f807190ca01c603e807187fe01c60a3807182421db2035c80d076100de5c2803782de0c6200cc00f003300dc00cc82500330064035c16d00d701c4035c37f00d70ec4035c7a900d501c60b48019803201c601b8071904a01c6007807180e201ce05280738f5201ce3e280738846) (ReplayFast.packedGroup 6 0x23245c1400f96da003a039cb8500e7308c27d401991ba1a52007c09f001f01cc007c00f00331e7c39b400f8032003e4b6800f801e01e604f8079817e01e603c810789de041e1fd810796fa041e08381138cba044e1078113822604665c68119892604661d081348227027c089c107022701f423f407380e6044e04f8113822604663cf87368227003c089c019022701e4089c829022725b4089c4ef02270fec089cb7d0227044c08ccb8d0233124c08cc119027b129c09ec3a1027b0c5c09ec499027b2e0409ec4bb027b0a2409ac583026b10942d84119820e027a089c00f0227027c089c4ef022701f4089c4fd02270684089c3970227138c083c7a90e6d01ce007807389de01ce5c98073813e01ce03c8073803201ce4b68073801e01ce03981078f3e1cda039c3fb00e72df4039c0bf00e71cdc039c7a900e701cc083c575020f134c29c409f801e027e277809e81b7159c2ea409f8032027e414809f817e027e03c809f894e027e26b828081232bf42eb4079803201e6414807992da01e600780798d6201e627784a680e70a04039c56b113d00660078019803201ce51a807397160cc2026c0bf009b22dc3e0401982d60062010cb8300431504010c54500431544010c55300432bb4010c3c9004321bc010c85f004315cc010cb8100431acc010c59b016d00660268019817e0066007801980e6006600c80218476008639b80218316008643a80218f52008627780218ad6008603c802187ee00864b480218cc60086087802182c200865c58021807600860258021917a00860418021812200865c98021813e008601080db8282036e3dc80db883e036e1c680db8a06036e0c780db820e036e14580db816a0c1a04fc0bf013f105c04fc42d013f22dc04fcb81013f2ab404fc0db013f097404fc81d050d024627780918b9602462888091831e22ca03cc00f00f301cc03cc0bf00f3006403cc23b00f315ac03cc4ef00f31cdc03cc7a900f3041403cc04d00f31ac403cc6ad00f3063c03cc42500f316c403cc58300f30ea403cc3a100f30244263401980e600660268019817e006600c8079801e01e603c809f9702027e04f811387ee044e4b481138e9a044e3318113876e044e5c5811396fa044e02181138076044e02581138e7a044e3ae81138346044e38981138e3e044e24a81138c46044e140811388be044e14581138c16044e0338113840e044e2a8811380ca044e19181138012044e0b0811395da044e45981138496044e20f81138792044e1a38113896212b204fc079013f2e0404fc073013f013404fc0bf013f006404fc00f013f1ac404fc6ad013f0a1c04fc1a3013f1d7404fc043013f198c04fc113013f00bc04fc09f023302fc08cc4ef02330d4408cc5b102332df408cc609023318d408ccb8b02330c5c08cc59307d5027e05f809f882e027e216809e80f301cc03cc04d00f302fc03cc01900f301e408cc3f70233198c08cc10f0233010c08cc75d0233068c08cc59102330a3c191407980e601e60268079817e01e600c8079801e01e635880798d5a01e617f8079834601e63ae8079808601e60898079851e0c8a039c04d00e702fc039c00f00e72e14039c07300f32e3403cc07902331e7c08cc7a9023313bc08cc3fb02332df408cc119026b04f409ac3f7026b25a409acb8b026b22f409ac021026b050409acb81026b051c09acb83026b053409ac5b1026b165409ac13517250536277814d8a8a05362a8814d95da05361798690828f003c0a3c0bf028f2e140a3c079028f1e7c0a3c13d028f0fdc0a3c969028f2e2c0a3c7a9028f22f40a3c119028f00840a3c141028f2e040a3c9dd0c95050611c81418212050608a81418ad605063e081418096050606e841e8043019c010c14b004300842df413d823204f65c2813d80f204f63cf813d801e04f6277813d87f604f65be813d8f5204f6039813d971a04f6026813d817e04f6358813d892604f62d8813d917a04f61d7813d8e2a04f609e8141970205060a08147874202a20a0c0bf02832e4c0a0c4d502830c5c0a0c20f0d0504f645e813d82a204f611c813d8ad604f62a7824a826b2e0409ac85f026b2ab409ac715026b07cc09ac175026b1cc409ac3d9026b12943e9412187ee04865c0812182b6048659b812195fa048657f8121849a048634681218e7204863de81218086048600181218e9e04863f481108233109400740b3815e02ce059830e80f301cc03ccb8500f3013403cc0bf00f3006403cc00f00f313bc03cc07902332e0408cc119024304f4090c121026b16c409ac665026b210c09ac60d026b04d45be4121827a048608c812180f204865c08121801e04860398121970a04860268121817e048600c81218a8a04862a8812195da04861e48121955a04863e2812190de04862a08121908604863ba81218c1a048636c81218dda04864eb812182422df209ec425001d04d65c281358eea04d636c81358dda04d64eb81218816048639881218e7604865c681218e2a048639282c6823301e408ccb810233003c08cc4ef0233013408cc6b102330464090c0f50b6104660268119801e046605f81198032046620b8119885a027e358809f8d5a027e143809f8652027e0d186c880f3003c03cc04d00f302fc03cc01900f308e403cc56b00f301e404fc3f7013f042404fc10f013f))) (q (q (ReplayFast.packedGroup 6 0x3be4ad80ef92ce03be29280ef96de03be0e480ef827603be09b80ef81de03c65c180f186ae03c61d680f1875603c62c180f184de0b52077c00f01df0624077c2d301df2e4c077caff01df187c09940ab848217ea025c00f009700f4025c52500972dbc025c0bf009705ac025c7a90097129c025c82500971e7c025c11300972b94025caed00970464025c3fb00972e34025c3f700972df4025c7150097043c025c1090097010c025c00d009702ac025cb8300970d5c025c0d700972e2c025c3a100970cb4025c2570097012c077c47501df04ac077c10301df0164077c5c301df019c20f40d78a4a035e5be80d78226035e5c680d79136035e5be80d795ca035e1fb80d78a4a035e08980d7971a035e0b580d7817e035e16980d781ae03be5c080ef82b603be34680ef94a603be11b80ef848203be35c80ef86661d0206bc4f901af2e0c06bcaed01af0f2406bc16b01af149406bc8ff01af036406bc0e901af169c06bc25101af186c06bc1a301af049c06bc78d01af035c077c2f901df1504077caf301df1b3c077c6a101df060c077c77b0bdd02ae00780ab8a4a02ae3cf80ab87f602ae5be80ab8e2a02ae1fb80ab8f5202ae0b580ab96de02ae0c480ab8f3202ae16980ab972602ae57f80ab815603be5c580ef874203be12b80ef826603be45280b48157003c055c3f7015705ac055c447015702fc055c1090157010c055c52501571e7c055c3fb01572df4055c8250157129c055c35b0157226c055c00301570f7c055c3a901570e84055c387015708bc055c24d01571a34055c70901572e04055c0e701570f04055c07f01571074263409b87ee2b9201ec03d01372dbc292403d8a4a00f60b5803d807a026e413809b813602ae39780ab80560b3204dc0bf013700f404dc8270137238c04dcb8b01370e8404dc09b0157135c340409b8156026e145809b813603be5be83fa813703bc04dc8270137238c04dcb8b01370e8404dc6050137100c04dc7150137041c04dc1c90137207c04dc0f101372e0c04dc09b027b094409eca53027b2e0409ec17b027b10cc1e840f181e204f63388b2a820f209c083c8e3020f2e2c083c3a1020f2b9434040f1801e03c60c480f18f8a03c65c980f1970203c612a81328137003c04d40ef82262e32055c8270157238c055cb8b01570e84055c4c9015714d4055c4a7015722ec055cae501570724055c81f1655026e12d809b813e041a01ec03d01372dbc042403d8f2a00f6007803d82d600f605f803d822600f65c6803d807a026e425809b811e026e263809b920e026e2ce809b9716026e1c2809b86b6026e1fb809b8d3e026e03a805596fa0156389809a807b044c01ecb8d007b00f402ac82500ab003c02ac16b00ab02fc02ac11900ab0154055cb9301570624055cb83015703bc055cb8b01571f04055c0ab01e3241c078c3a101e30fc4078cb7d01e3207c078c41301e31074078c71501e3042c078c1b701e31bf4078c0b501e31c3c078cb8101e3068c078c15b01e3217c078c76701e30ddc078c3d901e31c94078caf3166903be41280ef82d603be51a80ef8bee03be0e880ef970203be34f80ef8b4e03be0d1875c80ab00f402ac11900ab003c02ac16b00ab02fc02ac05501df2e2c077c7c101df02ac077c90701df0e84077c3f101df2df4077c41301df1074077c3df01df042c077c6fd01df02d4077cb8101df068c077c8a501df223c3b14055807a015608c8055822601565c68055904a0156007805582d6015605f8055946a01561c28055904201561af805587ee01561e48055821e015608480558d3e01562238055876e01561558055801a01563ae8055846201560d180558e4a015605a805587be01561d380558742015609e8055970201563fa8055885201560ce8055815e0156077805581e2015602a814180a6050603a81a6827b02fc09ec28b027b08e409ec6fd027b0a3c09ec5a7027b155c09ecb83027b11ac09ec189027b0f9c1c44119801e04660b58119817e046615a81198c4a04660ca81199716046610d8119870a0466033811980de04661fb8119821e04660848119801a04660ec81198a6a046629e8119871e046603d8119877a04665ca81199702046615585068227003c089c16b02271084089c2830227241c089c385171500f6412803d801e00f60b5803d817e00f6518803d8f9200f627a803d95ca00f6576803d87ee00f6141803d821200f65c6803d801a00f652e803d822600f6291803d8e8600f640f803d866600f61f3803d833a00f6239803d803600f60a2803d952e00f601e8119871e04661d381198a4e04665ca8119967204661c48119972604662a0811985de1c8a089c00f022705ac089c0bf02270fdc089c1090227010c089c28302272e34089ca3102272094089c11302330d7c08cc75f0233234408cc2310233068c08cc0b50233046409ec473026b10740db411994ba04665188119875204661d08119952e04661fd8119843604665c5811996fa04662fd81198e2a046611e824c82272e34089ca5d022705ac089c0bf02270fdc089c1090227010c089c1b3022728c4089c2b502270ee4089c1d302270764089cb8b02272df4089c21b0227221c089c89b02271c54089c07f02272a5c089c64f022717ec089c22b0227039c089c23d106d041e0998b92813f062404fc7c700f3) (ReplayFast.packedGroup 6 0x16e5b7805b8a96016e2a4805b8afe016e1d4805b8742016e373805b9716016e4b8805b8c1e016e269805b847e016e5be805b912e016e03a805b813e016e112805b9726016e02d811380ca11aa083c00f020f00f4083c58b020f13c4083cb8d020f02b4083c589020f2974083c8d901af08a406bc3a901af0e8406bc6e701af2e2c06bc97101af22e406bcb7d0d5d016e145805b81ae016e02d81078062051207dc1a301f7065407dc19f01f715545be40ad96de02b601e80ad8b1602b62a580ad801e02b605f80ad82d602b608780ad821202b602180ad8d4e02b65c680ad815a03ee07d8107820e044e0898119885211ca089c00f022705ac089c6a702272e34089cb6f022702fc089c19f02272df4089c1a302270ea4089c3a102271b9c089c8b902272e2c089c9570227226c089c0e502271ae4472410782d6041e2c58107817e041e08481078086041e0ca81078346041e46881078b12041e11481078a6a041e007810782d6041e3538107971a041e52981078452041e0cf810796fa041e38a81078b16041e05f81078212041e0218107832a041e0d1810791a2041e1378107831e041e4128107821e041e5b781078b12041e2a581078a92041e1d481078742041e37381079172041e5c581078f1a041e566810792c6041e1ec81079702041e18f81078a7a041e188810781b2041e2a08107914a041e18181078c36041e5c981078ed2041e48a8478815b003c056ca6b015b10a405640fb801e03ee01e80fb8b1603ee0b580fb817e03ee08780fb8a9603ee05a80fb836e03ee37380fb874e03ee1c780fb875203ee14580fb81de03ee5c580fb8d4e03ee5c680fb904a03ee08480fb808603ee5b780fb8b1203ee2a480fb8afe03ee07d810780d6041e5c1810784a2041e5c08107820e044e28f811381ae044e2b98113955a044e3e3811387ae157a083c0bf020f0a2c083cb83020f0944083cb8b020f003c083c16b020f1a9c083cb8d020f2094083c3fb020f086c083c223020f2df4083c07f020f17ec083c321020f226c083c8b9020f1c14083c1d5020f16f4083c387020f258c0e640fb84ba03ee00780fb82d603ee35380fb971a03ee41280fb845203ee52e80fb94a603ee53180fb8d5e03ee10d80fb844603ee29e80fb96fa03ee03380fb80ca03ee23580fb80f603ee45c80fb877a03ee5c980fb959a03ee2b980fa81af003c06bcb9301af016c06bc4470a3501ae2a5806b801e01ae214806b876a01ae23c806b95ee03ca01ec525007b05ac01e404b96de012e0c4804b8f32012e5c9804b88860f4201ec03d0097012c035c82700d72dbc035c22900d7003c035c8e300d72e2c035c429120d012e5b7804b807a012e114804b817e012e0b5804b809601ae214806b8432131a025c00f009705ac025cb6f009700f4025c2290097012c035cb8b00d7241c035c81f1655012e083804b9702012e025806b807a01ae279806b971a01ae03580d7833e035e5be80d78e2a035e27080d7823a035e0c780d78496035e14b80d7817e035e41280d782d6035e5b780d7946a035e1c280d78c12035e34680d787ee035e08780d78f32035a083c00f020f05ac083c0bf020f041c089cb8b02271f04089c3a10227241c089c3f10227036409a410780d6041e01e81078426041e05f810782d6041e5b78107870a041e1fb8107821e041e06c810781d2041e30d84c680d700f4035c11d00d702fc035c4e100d72094035cb6f00d713cc035cb8d00d7003c035c16b00d708a4035c28b00d70974035c06b020f2e04083c0ef020f2e2c083c821020f0e14083c5f7020f0fdc083cb93020f043c083c109020f02d4083c447020f0f7c083c2ab020f0034083c025020f10a4083c38f020f147c083c3e7020f21dc083c541020f03c4083cb83020f1aec0e540f1970203c65b780f18f3203c61a680f185a203c630680f18e9e03c65be80f18e2a0f62077c00f01df05ac077c0bf01df1f04077c3a101df241c077c3f101df00bc09a406b817e01ae145806b801e01ae0b5806b847201ae2d3806b84aa01ae125806b970601ae0c4806b87ce01ae5c9806b87be01ae235806b8ad201ae2ad806b871201ae22d88ae809700f4025c11d009702fc025c82500972dbc025c4f300972e34025c00f009705ac025c22900970ad4025c19500972e2c025c28b00972084025c3c900970e14025c3f7009706cc025c10f00970ee4025c0b500971a7c025cb7d0097226c025c715009701ac025cb81009717dc025cb930097111c025c3df00970ea4025c51f0097016c025c04b01df1d4c077c0e501df01fc26340e581ce193a025cb8100970974025cb6f009703bc025c541009703c4025c2010097012c072cb8301cb0b44072c79901cb03943a740f18a8203c65b7878281df2dbc077c3e710ed01ae0ca806b851601ae456806b8f4201ae147806b87ce04fa02dc81f00b7115402dcb3500b713e42ea404b878a1eaa01ec03d00971494025cb6f0097012c02dc63f00b7238c02dc7a900b7129c02dc79f00b72e2c02dcae500b72bb402dc3a100b70cb402dc3c900b704ac02dc10300b70db402dc4e300b72e3402dc0ef00b705bc02dc13100b704e402dc0f100b705b402dc18900b70b4c02dc6bf00b701ac02dc4f900b7016c09f40ef874203be19680ef820603be1b680ef971a03be27180ef8256)) (q (ReplayFast.packedGroup 6 0x4e0b58013817e004e00980178002005e5b780178052005e1a8801796fa005e1408017850e005e0d08017831e005e07d801784ba005e00f8017971a005e201801781ae005e01880178066005e5c980178ae6005e00b803d801e00f6321803d88e600f6189803d87ca1612019c343015100c60008031805200c61a8803196fa00c65c6803181ae00c638a80318c0a00c61408031850e00c64138031971600c651a8031913600c63c6803196fa00c6201803184ba00c607d8031834600c65b78031801e00c601880338ae600ce00b80338e8a00ce59780338c8600ce29c80338d7200ce4c8803388ee00ce452803381ce00ce46480338daa1532018c18f00630684018cb9300632294018c5df006314e4018c4c700630524018c4e100631d14018c41300631074018c0310067092c019c4f90067091c019c57101b5007e07d801f8342016a00bcaf5002f2bdc03c40138002004e0148013817e004e5b780138452004e413801386a2004e5be80138502004e14380138342004e0c7801381f6004e302801380b6004e5c6801381ae004e529801394c6004e34080138a72004e3c68013914a004e181801387b2004e5c980139702004e2b980139006004e12880138e56004e301800b84621c92000c52500030004005c029001702fc005c28700171ca4005c35100172094005cb7d00171e7c005c597001703bc5c5400182d60006000800996de0c62000c16b00030c64000c02900030d44000cb7d00031ca4000c0bf00030a04000c1a10003068c000c287000305ac000c825000300f4000c0ef00032e2c000ca3500031824000c78d0003016c000cb8d00033cb4000c71500030004004c00b00130fd4004c02900130d44004cb7d00131ca4004cb8d00131c54004c0bf00130a1c004c16b00130a04004c1a300132094004c03d001303bc004cb8b001328d4004c60900131e34004c1a10013017c004c01700132e04004c73b00131a34004c00900271b0c009c58f00270f24009c62700272bc4009c3a90027255c009401787ea005e05f8017850e005e0b580178a2a005e35180179706005e16980178312005e27c8890802700a4009c0bf00270a1c009c16b00270a04009c1a300270d44009cb7d002703bc009cb8b00272e34009c89b002728d4009c609002722e4009c0e500271ae4009c0c1165d002e014800b904a002e05f800b850e002e007800b82d6002e140800b8346002e394800b86a2002e5be800b807a002e077800b9716002e304800b946a002e0d0800b80b6002e5c6800b9136002e094800b8f1a002e796800b8e2a002e000800b84ba002e410800b95ca002e1fb800b821e002e017800b8016004e5c080138bee004e3f680139726004e1ef8013888e004e21480138752004e23c801381e2004e0728013887a004e5c1801380fe174a005c0bf00170a1c005c16b00170fdc005c10f001700bc005cb8b00172df4005cb8d0017226c005c2810017068c005c06b00172cac005c8bf00171ae4072400186de000671c80019bde000605f8001850200060d0800183ea000600f80019c920006143800181de00065c5800186a200065be80019136000639480018c12000678080019b7a00060d18001801e00060b580019a22000680180019f42000600980018ce20006758800194a600061ec800190c200065c080019ca6000600b80018a2a0006402800190fe00062e280019bc6000673c800180a200061b3800186c600061678001830a0006005800184b2000672280019b5e00063088001892200066e2800186b200066ef8001853e00060d280019c820006247800185ce000614d800180d6000611980018e4a00060bf800183060006342800182ba00062f780019726000678c800180fe00062428001800200ce26380338066022e209808b8c36022e0458ff880d7003c035c16b00d702fc035c79700d70e1c035c3f700d72414035c10f00d703a430d405b872e0db201ec2a7007b1bdc22c4029805200f65c2803d82de0c62014c16b005302b4014cb6f005300f4014c58b0053152c014c00f005313c4014cb8d005300a402dca6b00b7212c02dc40500b711e402dc9a500b702fc02dc4c700b7051402dc05b00d70854145405b96de016e04f805b806203ca014c00f005300f4014c58b005313c4014cb8d005302b4014cb6f00531624014c02900b7067c02dcb7d00b7035c02dc47300b710a402dc0fb00b7067c02dcb7d00b7035c46c4029801e00a601e80298b1600a62788029971a00a6056802996de00a62c480298a9200a62bf802980b600a60618029817200a6066802984e600a65be8029880600a630280298e2a00a6014806b80d6041e5c1810781ae041e239810783c6041e40f81078276041e30d81079726041e59a8107818e041e14881078f8e041e5798107852e041e12481078bc2093206bc3a901af0e8406bc6e701af22e406bc971171500a6007802989e200a65c68029819a00a65be80298e2a00a605c802996de00a6114802994ba00a606b802988e600a623a80298052041e0f181078a7e041e09d81078c36041e5c981078d06041e11281078882041e0a98107855e041e42f81a880b7003c02dc03d00b7162c02dcb6f00b7041c02dc05b022711cc089c81f1655016e145805b820e016e007805b807a016e2c5805b89e2016e5c6805b815a) (ReplayFast.packedGroup 6 0x1e624e80798b6a1a9202dc00100b72e1402dcb6f00b7206c02dc82100b70f2402dc27d00b710a402dc22900b700ec02dc81f00b7007402dcb3100b7086c02dc06f00b713e402dc67300b7108402dcb8d00b7107402dc41300b7043c02dc65f00b720fc02dc00d00b72e0402dc05b00f32acc03ccb9300f31c9403cc2ab00f309e403cc47d00f3115403cc38f00f322cc1c1403b800200ee00e803b84fa00ee5b6803b908600ee1b4803b965600ee114803b820a00ee5c2803b903600ee2ee803b8d5e00ee10d803b844600ee3b9803b96fa00ee033803b80de00ee5c6803b8c6600ee297803b971600ee196803b807601e64b688d68077000401dc01d0077210c01dcb6d00772cac01dc2290077095c01dc7c1007701ec01dc06b00772e0c01dc1e50077197c01dc085007700ec03cc03500f32e5403cc41f00f3022403c408580f602165b68085908602160008085803a0216598808589f2021613b80858f820216035808597060216287808583ca021642d808581120216285807982060f72035cb6d00d72cc4035c83500d72bfc035c2fd00d72e4c035c73900d70924035c51100d72bac035cab5093d015e5188666807b2e3401ec62f061500a627c802985a600a61f38029971a00a61cb88d880432dcc3a1400f8bde003e119800f83061c92001ca530007298c1e740018002000e0078003807a000e0018021985e00861c08b8a80070084001c41900071e7c001c16b00071064001c001000713bc001c6af0007003c001c425000700a4001c03d00070674001c00300af034c02bc3f700af11cc02bc28300af084402bc3a900af0e8402bc3a700af2e2c02bc0bf00af209402bc72900af255c02bc28100a72e34029cb7d00a72e2c029c89b00a71824029c38700a7068c029c1a100a71e34029c23300a700e4029cb8100a71cc4029c72500a723b40724039971600e65be80398c1200e65c68039913600e60848039907e00e61e38039821e00e619e803981c600e615b803980ae014a014c0010053168c001c41900070004001c4250007000c014c4ef0b61000e0b58003800600a65c9802996ca00a600080298a8a00a62a98029807a00a60078029884a00a60ce802987ee00a62398029842200a61d08029971600a605f80298bee00a65c08029907e02ea001c16b000700f4001c00f00070004001c42500070674001c553000715c4001c003005310d4014c5db00531514014c02100530fdc014c47300530a0c014c21100530ea4014c3a100532e34014c83f00532e2c014cb8100530d6c014c80f005300a401cc79f007313bc01cc6af00732dbc01cc99100732df401cc15b0073226c01cc60900731c5401cc68d0073294c01cc0c1166d00a60ca80b4804305ac010c0bf00430214010c0210053003c014c03d00530fdc014c00100531094014c0290073209401cc0a30073084401ccb8b00731a7c01cc75d0073068c01cc2810073154c0804029804200a60078029807a00a61fb8029800200a6212802988f200a62398029810e00a61d480298ffa00a61418029814600a61088029874e00a61918029971a00a65c580298cc600a60b08029877200a60878029809e00a601c802996fa00a644d8029805201ae03580798b3a01e6327807981ca01e60018079834601e61e1807988be01e614580798aa601e614780798ae201e65c080799726016e5b285f680530654014c4ef1165008605f8021800200865c28021904a0086014802197020086010805b96de03d2010c02900432e04010cb8500432094010c00100431094010c4ef00432dbc010c0a5004316c4010c335004100a65c280298052016e412805b80f2016e5c2805b801e016e01e805b87ee016e000805b884a016e23c805b80b6022e145808b9726022e2b9864680f3068c03cc19f00f315bc3ae4029817e00a2035ca6b00d70e5c5c64029970a00a60078029807a00a61fb8029800200a6212802988f200a6014806b970201ae407806b889e01ae5c9806b80f201ae332806b80d6022e2b8808b8aa6022e27785b080f32e1403ccb6f066900a60ca8029970a00a60078029807a00a61fb8029800200a6212802988f200a62ff8029850200a6145802980b600a65c180298aa600a612a8029972600a642b802996ca00a634a8029866a00a61e08029959600a621c802880d71504035c8510375017e1ed8b82807b106401ec03d00bf017c035c16b00d72dbc035c00f00d70004035c42500d711cc035c3f100d72094035c00f00d70004035c42500d72e2c035ca3500d71ac4035c35100d72df4035c10b00d702fc035c28100d715ac035c1a300d7063c035c8d1025d017e000805f832a017e412805f96de017e02f806b8dde01ae518806b817e1ab202fc19500bf000402fcb8b00bf28d402fc6b1078500c61d080318dce00c61d48031917200c202dc00f00b7109402dc5db00b7122c02dc6eb0c5101460da85b0807b0e5c01ecb8d007b0ea401ecb6f007b000401ec825007b0e8401ec6e7007b22e401ec6b1007b0bac5be40178a6e005e00b85348067035c018c397171900a657b802990ae100200fc229003f1c9400fc8d9003f088c00fc279003f12ec106401789d611aa009c7fd012900060008013970a004e0b78318800305ac000c0010027004c00bc02b002f209c00bcb6f002f1cbc16640138a4a)))) (q (q (q (ReplayFast.packedGroup 6 0x56000801590360056004801584ae00560138015971a0056531801594a600560358015809a00562168015963a005620b8015970200560fb801582b600562898015914a00562888015849a005610d8015803e005613c801580ce0056037801597e600563c4801588da00561a980158222005600a8095972a025606a809581be091a035c00900d70124035c09b00d72dbc035c10500d70304035c02700d72e34035ca5300d7298c035c22900d70fec035cb7d00d70004035c6ab00d7095c035c95500d70fdc035c81f00d7206c035cb3100d701ac04ac32f012b132c04ac3d1012b0e9404ac279012b0254069cb8101a707dc069c3d901a71ebc069c8a501a711ac069c74901a71f6c069c21b01a711b4069c15901a701fc066c8ab019b08b439c40958d0202561d18095871a02562658095821202563e08095822a02561a9809581ba025604a80cd8342033602580cd8d7a107a04acb6f012b000404ac81f012b2cc404ac4f9012b103404ac28d012b11b404ac8b3012b0254066c299027d01ae5b7806b800201ae40f806b966201ae27c806b801201ae024806b817201ae04d806b820a01ae060806b804e01ae5c6806b94a601ae531806b845201ae1fd806b96fa01ae355806b84ae01ae4b0806b87ee01ae40d806b958e01ae005806b970201ae0fb806b82b601ae1ec806b8a2601ae452806b849a01ae346806b843601ae111806b8f5e01ae021806b80ce01ae037806b8fb601ae088806b80d603362f380cd8e062e0a005cac700170f24005c95500170fdc005cb6f0017206c005c1090017010c005c7610017002c066c7db019b1984066c6c5019b03fc066cb83019b1c5c17c4027804e03361c9836c816702cc08840c18452030600080c19036030622584a681471eec3ed409b96de026e000809b9036026e051809b9462026a05cc2b5009100be5b7802f870a00be1fb802e816b210c056404996de01265c58049809202d605a80b987ee0e1205acb6f016b14bc05ac385016b13c405ac957016b10a405ac905016b01b426340ad965602b659b80ad89de02ae1d785b081531dcc054cb8d0153089c054c05b092901265b7804997160126017804987ee0e12017cb6f005f08a4017c001005f206c017c821005f00bc024c52f009328d4024c4f100932e34024ca630093294c024c3fb00931aac024cb7d0093226c024c60900931d84024c23100930f64024c72500932e04024c183009317bc024c10f009301fc024c0d9009303a42b6402f815200be114802f832a00be312802f821e00be084802f843600be006802f809200be033802f805e02ae05580ad815a02d623c80b588e602d61c7877e815b2dbc29740ab80f602ae29e80ab896602ae25e81dc805f08a4017c195005f1dcc017cb8d005f043c017c009005f0a34017c02f01570424055c04901570034055c00101572dbc055c81b01572084055c0ab015b1074056c425015b104c056c61b015b20fc056c1b7015b0b4c056c0af015b037c056cb81015b0e3c056c4f9015b22cc2e340ab96de14ba054c00101532dbc054c81b0153133c054c4dd01532974054cb8d01531084054c39708e5029619580a59462029623980a587ee2b92051c0010147206c051ca3101471ea4051c6670211027e40d809f846e027e362809f87a2112a03cc7b100f301e43c240959706025642b8095906a025657b8095903e025621f80958c720512043c81f010f16b4595406d80ea01b631b806c80f32ad403cc7b1049101b6000806d80fe01b603a806d91ee01b619c8b7c80b701d402dcb7d00b701fc02dc843105900ee3b0800b8302002a004c03b0013016c004c08700130024036cb8b00db0fc405140098f2a0026004806d80da01e61fb838480db0004036c81b00db0074036c00900db021c036c67100db2cac036c6b900db2ccc036c05b00db00ec036c47300db0e5c036cb8d00db0c8c036c43100db01b403cc60d00f1021e02d80878076021e0438095971602561f8808b874211ca043cb85010f0024043c08701170fdc1c240878002021e40d808780b6021e00480878076021e00e808784fa021e23980878752021e2788087971a021e169808780da021e04280879656021e35c80878c1a021e2638087815601e2042c229010b294c042c3fb010b086c042c07f00f101b6000806d803a01b6004806d807601b6278806d971a01b6169806d89f201b602d806d88e601b61d3806d875201b623c806d810e01b640d806d904201b613b806d84fa01b6087806d8cbe01b602c806d801a01b6021806d80da021611480859656021635c80858c1a0216263808596fa02161c2808591ee02160d9833880db0f24036c22300db086c036c8b300db019c036cb9500db01b4042c07b010b21dc159405b8012016e02d80858ce210a202dc42100b72e3402dc81f00b700ec02dc00100b709f402dcb8500b7206c02dcb6f00b719cc02dc42900b708a402dc6af00b72df402dc08500b7016c045cb8b01170e84045c6cb01170cfc045c01f0117132c045c6ab0117042c045caed011708c43b0405b8002016e5c2805b9036016e5b7805b8ce6016e214805b84fa016e40f805b803a016e11b805b810a016e114805b8436016e03f805b8d5e016e210805b971a016e03c805a810b0fdc042c465066d01e65be8079800201e608d807992e2) (ReplayFast.packedGroup 6 0x863d1802196e60086339802188e6008623c802180e200865b980218ce600865be8021800200865c5802186760086390802194be00863d1802196e600862638021828a008603f802180fa008601680218f1e00865c68021807a008614280218126008625f8021913600864c880218cc200862f78021849200860c38021809606aa00ccb7300330064010c46900431ba4010c243004315041914019800200661fa801994be00663d1801996e60066339801988f2006626280198042006638880198002006608d80198fb600663d680199702006600c8051810a014603f80518f1e014619180519056014641d8051843201463f58051912a01461da8050810b0004042c4c7010b050c042c27f010b03dc0684019866a006600c8085905e02161da858e80430004010c71100432e0c010c00100430084042c011064500860008021823600863ed8021970600865b980218f46008652f802187ea00863398021898a008623c802186e6008619a80218a820086042802180fe008648b802184ca008627c8021836a0082042c001010b131c042c085013709fc0684095810a025605882a4810b104c042c125028501e657f862a80bf010402fcb8b00bf017c03ccb7300f301e4042cb7d010b10a4042c075098d01e60208079971601e6303807996e601e602f8079800201e608d8079885201e647b84c680bf08a402fc05f00f3000403cc7a900f31aac2a3405f832a1772025ca190499010605f80418002010640d804194620106020804b87ee012e025805f8f52017e3338108809728c4025c04100970fdc025cb8b0097012c02fcb7300bf19cc02fc1ff00bf202402fc95700bf0e5c02fc06d098d0106000804190360106004804180be01063d4804080bf2e2c02fc7a900bf012c02fc00100bf2dcc02fc00900bf017c03cc1a300f310a403cc0a900f30fd403cc47300f314b4355405f8012017e1fa805f8096017e000805f9036017e5b9805f8cbe017e021805f8d9a017e468805f96fa017e237805f8852017e5c6805f8da61632025ca5d00970e54025c0010097206c025c22900972314025c8bb00970fec025c1a300971bdc5be4041800201061fc804180ae197a01dc9a50df5002605f80058632001600480058002001640d800596de0016002803b80760106020804b8d52012e5c5804b80f2012e0e4804b8896012e265804b96de012e05a804b8946012e1d0804b88e6012e196804b89de012e275804b89e6012e29b804b971a012e025805f8176017a03ccb6f00f30e84052404980922caa035c84300d7089c024c0ab166d010601d804180020106002804190360106114804183920106253844a80772dbc01dc4290077001401dcb6f0077000401dc04100771aa401dcb8b007708a401dc11b0077206c01dc0490077180401dcb8d00771abc01dc6ab0077129c01dcb7d00771f6c01dcaed0077181401d40498002012640d80498896129a020c22900830104024cb8b00931b2c024cb6f0ce501060008041903601060ca804196de010604283f2803f010400fc667003f2df400fc3d1003f09042d9401783f216ca002c005002f012400bcb6f002f000400bc81b002f002400bc01f002f0fdc00bc1b1002f005400bcb2b002f2cdc00bc0ad002f10bc00bc5af002f013400bc42d002f0e0400bc417002f2e3400bc3fb002f1aac00bcb81002f258400bcb7d002f1c5400bc2a7002f005c035cac700d70e94035c5b300d70904035c1f900d70f64035c73900d701e4035c1630fb5005e5b78017815a005e59580178b5e005e12b8017971a005e38a80179702005e5768017955a005e5c980178a12005e45280178436005e111801780fe005e03580179706005e1d6801783ca005e25d801788da005e1c5801680d72e04035cb6f00d72cdc035c85100d72bf4035c3d9024100be450863c803f001400fc049003f2dbc00fc001003f206c00fc009003f112c00fc4cb003f28c400fc015003f2cac00fc0ad003f16bc00fc3a10a69005640f80159086241a005c81f0017294c005c5bb046d001602480058172001604d8005845200165b780058002001640d8005801200160828005802a0016483800590860016035800587ee001612b800587f600163558005804e00165be8005971a00165318005800a002e2d8800b8016007e00f802f970200be0fb802f82b600be2ca802f914a00be5c1802f8c2e194200fc907003f042400fc02f003f12dc00fc8d9003f0d541e3400b81f20512002cb8d000b08a4002c257000b241c002cb6f000b206c002cb31000b13e4002c00500172e04005c1f70017056c005c8a500171c94005c01f0017086c005c27900171ebc005c3a900172fcc005c07f001711ac005c7db001711b4005c2e101990016529800587ee00164838005845200165b78005903600160058005865e00161e880058d0200160178005800a025639c809585c2028a035c22900d70004035c81b00d7112c253402f821200be25b802f86a60f1a00acb6f002b012400ac0b9002b08a400ac001002b206c00ac81f002b030400ac3f7002b0054017c12d005f0a0c017c3a1005f1074017c413005f08dc017cb8d005f20fc017ca63005f2e04017c15b005f0fec017c4a7005f2df4017c10b0d190056060801587ee00565b78015820a005602480158136005601780158452)) (q (ReplayFast.packedGroup 6 0xa3403bc08708e501c62578071897201c602a8071898601c65c58071898a01c60008071902e01c626580718c1201c63ae8071910a15da02cc16b0129015600080558346015638c8055842e031a029c4c300a72e2c029c00100a7183c029c11b00a723dc029c4b900a712bc029c0c70dc9011625c80458d86011609f804589c20e42015c0790ba1002e5b7800b801600ae000802b902e00ae0b5802b909600ae483802b971600ae51a802b802a00ae278802b88e600ae5c6802b875200aa016c06d098d00ae000802b811e00ae51a802b8f3e00ae40b802b817e00ae228802b82e600ae015802d8a5200b61dc802d86b600b65be802d8c5e0152015c0010057205c015c02b005b09ec166401587ee00561fa844a80172dbc005c16b00170024005c6a700172e34005c2d3001701dc005c16b00170024005c3f50017197c005c043001702fc005c10f0017004c005c6a700172e34005c0010017205c005c07100170054005c3a900170e9c005c38f00171b9c005cb8b0017032c005c02d001710a4005c41300171074005c00b008b08a4022c6fd008b0fec022c6ab008b2e04022cb7d008b0f64022c89b008b22e4022c78d008b06ac022c963008b1f44045402d800200b60b5802d801200b6353802d971a00b65c5802d819600b61fa802d8cbe00b605f802d821e00b6006802d808600b640b802d88f200b602c802d828a00b60168045850a01162a580458132011602980458b1e011644e8045879201160d58045847e01160428045970601160228093972a024e0ef80938c42024e5be80938e32024e263809380fe022e5c6808b81ce022e072808b8492022e618822c810b2e04042c851010b2bf41fe40539716014e5c68053811a014e2a580538132014e2c78053913a014e33a80538356014e11f8053851a014e36f8053833e014a03bc01300ef05ac03bc00900ef1a9c03bcb8d00ef0fd403bc0bf00ef01c403bc077010b035c32b4077800201de08d807782d601de004807787ea01de00a8077971601de307807791ee01de10d8077845201de21484c680e3236446f405f8002017e383805f8e32017a00ac16b002b005419f4003971a000e16980039136000e3048003879e000e0018071846e01c61208071866601c642e874080bf1c6c02fc6ab00bf2df402fc24d00bf13ac02fc07500bf0a5c0c8405796fa015e39080578c5e1272009c0010027205c009404181120ef2009cb730027004c020c7a9109100f646e84de8027004c01ecb73007b000401ec7a9007b11ec01ec895007b15041914013807a004e374801380260102028c6770ea1013e10d804f89d6031a024c0bf108500f60b5803d807a01260098008808b019c022c1230295005e5c680179322005e00b8b36807b05ac01ec3f5007b2dcc01ec673007b004c01ec0bf007b022c02f4021800200863ed8021817e00860ca802184ba0a32009c00100271c440094019966e006627c8019807a0002009c01300332dcc00cc16f003319cc00cc0bf0033131c00cc00100331e8c00cca5f00330064010c81b0043004c010c021008b2dcc022c673008b05bc022c07f008b01f4022c075008b1e3c022cb8d008b2df4022c76f008b1dac022c04500930dc4024c24d00930fdc024ca1700930e6c024caed009308ac54b402180020086009802182de00865c1802180220c8a009c00100272dcc009c0190027206c009c7a300270dfc009c013004319cc010ca5f004318f4010c0bf0043131c010c791004301fc010c07500432e34010c78f00432df4010c37d00431bd4010c04500431dac010c82b004320cc010c3ff00430dc4010c7db00432cdc010ca170043064c010c6610043033c576401396e6004e3d180138032004e00080138c7a004e2a080139036004e1bf801394be004e5c18013802600862678021894200865c58021817e008630e80218fc2008659b802189f20086010804980ae012602580498fc600f6024803c8097029c0594049826e012610482d6807b2cdc01ec4f9007b131c01ec209007b086401ec2db007b09dc02440218c7a0086322802180ee00865a0802193ae00865188a9680272dcc009ca5f00270064009c67300270084009cb93002702fc009cb8300271e8c009c001002718f4009c5410027206c009c37f0027131c009c14500271e44009c07f002701d4009c2090027047c009c12500272e34009cb7d00270f7c009c4570027114c009c3a9002711e4009c26500270b6c009c57100271f6c009c27700270944009c3e90027046c009c66100272e04009c2a70027025c009c8ab0027004c01ec64f0b1900865b98021800200863d180219036008631e80218ae6008633980218a82008605f802186fe008652f8021898e008610a80218412008616d802187ce0a3200cc0010033205c00cc7a300332dcc00cc3750033000400cc021003302fc00cc019007b1c4401ec3f5007b042401ec04311a10086010803d96e600f6234803d8dd20b32010c01900430fd4010c021007b02fc01ec109007b000401ec019007b1c4401ec04311a10086000802196e60086339802188e600861df802187422e2a00cc3f500330064010c69d004302fc010cb7d00431f3c010c1090043043c010cb8b0043013c010c021007b099c01ec07d007b131c01ec81f007b10bc2914021971600864208021817e) (ReplayFast.packedGroup 6 0xd3c00ac6db002b059400acb7d002b064400acb83002b00ac00acb81002b106c00ac853002b1be400acb93002b16fc00ac64d0811003e000800f8006003e003800f8986003e5c5800f8c1e003e374800f8236003e34b800f8bc6003e47b800f8a82003e00780158fb6005602980158fbe00565c18015802a2e02007c541001f12e4007c4af001f068c007c055001f2e0c007c851001f215c007c8dd001f2e04007c045001f03ac007c2ad001f018c15840078006001e374800796ea001e003800f813a003e38e82cc800f05ac003c013000f001c007c4ef001f14d4007c3fb001f00c45be40078006001e5ba80078026001e2448007801e001e5c58007802e001e0248007800e2caa00bc003002f1ba400bc001002f046c00bc60f002f1a5c00bc8f7002f2dd400bc77d002f150400bc01700371f6c00dc0490037097400dc7df00372cac00dcb310037230400dcb81003708a400dc4f9003720bc00dc2610037086c00dcb83003706842e140178006005e5ba80178002005e38c801796fa005e00b801b9656006e11486ae802f0124001401581d600f2007c003001f004c007c009001f130c007c889001f2e34007c227001f08a41cf40038006003e212800f801e00560b580158012005600a8017971a005e5358017817e005e1c080179716005e5b78017870a005e1fb801792ae005e482801780da131a00ac16b002b000400ac81b002b004c00ac003002b13b400ac4f1002b132c00a400f96de003e000800f902e003e001800f82d6003e353800f971a003e007801794d6005e21280178c62005e019801787ea005e23980178752005e1c080179716005e01680178002005e05f80178036005e34e80178212005e5be80178086005e2f480179136005e33080178cee005e00b80218492008637381aa8037003c00dc001003700b400dc0030037109400dc16b00371a9c00dcb8d003718c400dc0bf003729ac00dc3f5003711cc00dc3a900370e0400dcb8b00371e7c00dc0cb0037215400dc1c100371e3c00dc4c7003705fc00dc5fb00370914126400f8006003e2a2800f8006003e277800f8066003e0b5800f884a003e1fa800f88e6003e1d4800f8d4e003e5c6800f88f2003e1c0800f9716003e016800f8b62003e00d800f8996003e262800f84be003e5be800f806e003e01c800f8c12003e44d800f8186003e263800f8ec2003e1c3800f80fe003a00dc0030037004c00dc4ef0037109400dc5b1003713e400dc033003705ac00dc3f5003711cc00dc38f00370e9c00dc479003700b400dc001003714f400dc5b900372e4c00dc0570037065c00dcb7d0037008400dc58f0037198400dc6770037030c00dc3c90037006c02cc6d500b3051402cc0ed00b3170402cc1170f0d015e00180578026015e2778057884a015e2d8805782d6015e1fa805788f2015e29e80578b72015e5c9805789f2015e019805788e6015e1d480578d4e015e5c680578702015e5c58057805a015e00080578196015e01c80578186015e1708057946a015e02b805996fa016644d80598062016633b80598c12016626380598356016656680598daa01663b0805980fe016603680598b8201662f7805994a61a2202bc16b091900e60008039817e00e62288039821e00e647b8039815e1b8201bcb8d006f2e2c01bc4cb006f097c01bcb7d006f226c01bc8b9006f182401bc1ab006f01b401bc21f006f086c01bc155006f01743614033800600ce0b580338d4e00ce5c68033870200ce5c58033805a00ce0008033823600ce2a28033806600de02b8037817a00de3ed803784ba0bd2019c003006705ac019c42500670fd4019c473006713bc019c3fb006700cc5be402d800600b6277802d80021aaa005c4ef0017000435540038016000e26580038002000e40b8003800600b63cf802d806e00b6225802d96de00b61fb802d909600b61ba802d95da00b6239802d89e200b60d9802d875200b61d0802d971a00b65c5802d94d600b605f802c806f000c01bc79f006f000401bc817006f002c01bc4cb006f130c01bc4c5006f2e2c01bc173006f0fd401bc16b0d3d000e001803782d60022001c0010007205c001c00b0007132c001c4c300071314001c4af000712e4001cb8b000705ac001c01500071a9c001cb8d0007032c001c0bf00071a7c001c03700070eac001c05300070154001c76100071884001cb7d000701c4001c03900072e04001c731000500e61d580398c4200e605f803982d600e60878039862200e606c803980b200e63c980398c3600e60378039811a00e62a58038806f2dbc01bcb83006f05ac01bc00b006f130c01bcb8b006f000401bc817006f132c01bc015006f1a7c01bc0bf006f1a9c01bcb8d006f032c01bc4b9006f12bc01bc4c5006f0b4c01bc189006f1e6401bc4f9006f2bfc01bc03700ef2e0403bc3d900ef1d8403b4037972600de0b58037898600de5c58037800200de40b8037899600de00a80378d3e00de05f80378d4e00de5c68037819600de25c8037895e00de262803780ee00de3b0803787b200de1868037806e01e61ef8079875201e629580798a4201e61fd80798ab601e65be80798ae201e644d807985fa01e614280798356092203bc69f00ef000403bc7d500ef23dc03bc71900ef2df403bc1a300ef1f7403bc14f00ef08a403bc52b00ef))) (q (q (ReplayFast.packedGroup 6 0x8600980218006008600d8021843e00860e38021843600865ba8021801600863168021817e00864218021800e0086010802b972600ae41a802b95ee00ae59b802b805600ce1828b8c80572e4c015c05d0057000c015cb7500570004015c62d005702fc015c02b00671ed4019c77700670c44019c9110fc500ae392802b852e00ae0d0824a8043086c010c8a50a79002e0b5800b8026002e001800b8042002e016800b817e002e005802b87ea00ae00d802b90be00ae5c9802b800e00ae084802b8056043a016c001005b01d4016cb7d005b1c64016c07d005b00ec5c6402b817e00ae006802b80ce00ae012802b806a00ae06f802b81aa00ae30d8144804305ac010402390a2008e5c18023898e008e40f802390be008e2a080238006008e5ba80238fc2008e016802a80430084011c79f00470004011c023006700cc01bc4cb006f130c01bc4c5006f2e2c01bc69f02e500ce0118033801600ce42f8033972600ce4288033970600ce05f8033800e00ce001803396ea00ce0098033821200ce0878033801a00ce2638033829200ce26d8033824600ce01980258a6a009629e8025804a1e2a019c229006716bc3f040238016008e42880239706008e05f80238b920522010c0030043002c010c85100432e0c010c0130043006c010c85f00432e4c010c21f0043086c010c1ed0765002e011800b8006002e5ba800b8016008638e80218f3e00860008021817e00860038021806600865c18021804200de0848037808600de01b8039801600e60118039806600e63cf80388043000c010cb7500431c74010c0bf00430fe4010c3ed00430f8c010c021171500ce0118033800600ce5ba8033801600ce38e80338f3e00ce0008033970200ce05f8033800e00ce009803391ba00ce42b8033972600ce1fa8033821200ce0878033808600ce06e803381c600ce0198037899600de26281728067163c019c033006f2e3401bc545080d00ce034842680470004011c00b0047008c019c00300672dd4019c71d00671e7c019c4c50067132c019c1730067130c019cb8b00670fd434f402981d200a606c8029916e00a634582628047000c011cb750047002c011c71d00472e04011c0bf0047001c011c02300532e0c014c7550053131c014c84300530524014c10f005322dc014c4050053047c014c0e90b31008e00980238006008e00d80238a7a008e29a80238016008e5c0802396ea008e38e80238a82008e05f8023800e008e46e802390ae008e1fa80238b1e008e5c980238692008e0848023821e008e2898023907e008e01280238142008e2a18023828a008e2038022803708a400dc4f3003713bc32d400b82d6002a007c2fd001f1abc5be400b817e002e001800b96ea002e005800f9706003e421800f801e006e014801b8996006e261801b898a006e5c5801b8066006e03e801b803600de360805a806712e4019c4af0067224c2e14029802600a60018029801600a605f8029908600a65c08029800e00a61fa8029821e00a6071802981ba00a6014803380ce00ce0198037806e2e2a01ecb7d007b198401ec7db007b05e42f94029801600a65c18029970200a61fa8029805200f62b1803d8dfe013a014c0bf00532e0c014cb810053001c014c10f005303a4014c58f02ad002e000800b87ea002e001800b8026002e005802980ea00a603e802996fa00a65c680298e3200a6014803b899600ee261803b898a00ee5c5803b8196006a014c8dd00532dd4014c58f005300a41ee400b90ae002e46e800b8002002e05f800b800e002e5c0800b87ea002e084800b8086002e2a0800b8006002e5ba800b8026002e01d800b8996002e262800b8972002e024800b801600f63b0803d807a01060df8041838a010609f804181fa0d8201ecb81007b0acc01ec253007b09c4022400b8346002e005803d8d0e00f6110803d808a00f6032803d80c20aca01dc8dd00772dd401dc58f00770f74014cb7500531184014c57d0053168c0144039970200e60038039800600e65ba8039909200e605f8039970600e6421803987ea00e6087803981c600e606e8039908a00e60098039806600e65c5803796ea00de1d080378a6a00de46c803789de2caa019c001006701d4019cb7d006701bc019c07d00672e0c019c541006702fc019c00300672dd4019c01300670054019c05b00670144019c661006708a4019c8d9006714f4019c08900672e54019c1df0067144c019c08100671464019cb93006715cc019c40900670b6c019c5b7056500c60748031970600c65ba80318fc600c65988031853a00c627c8031845200c61308031843e00c60f6803183be00c644680318d8600c60128031808214f2016c4f9005b1994597402b80961f8a010c0750043232c5be401b9716006e03f801b80fa006e03a801b971a006e5be801b933a006e485801b8c12006e44d801b905a006e3b0801b8bde006e1c3801b94a6006e0c187ca802f01f400bcb8d002f294c02d40158002005603a80158c6e23da003c003000f25b4003400f8016003e11b805e800f000c003c6e9000f0004003c11b000f2dd4003c013000f001c007c4cb001f130c007c4af001f12e4007c5e3001f2e2c007c60f001f23dc007c697001f003c00ac62d002b1a8400ac049002b21e400ac505002b2e3400ac90b002b00ec00ac0cb002b) (ReplayFast.packedGroup 6 0xf34005c71d0017001c005c52f00172e2c005c0bf00170944005c01700172e34005c07d0017002c00dc415003700a400dc42b003702dc00dc1b90f81005e2eb8017880e005e27c8017803a005e16d8017840a1032007c007001f05ac0044005800200160018005800e001600d8005802a0016355800596ea001629780059716001605f80059702001600780058f3e001638e8005879a00160028017971a005e00b8021823600860628024802f1f6c00bc831002f0c8c3914005800600165ba8005801e001638e8005800e001600a8005817e00162eb8005800a005e41c80179726005e1008722801f004c007c003001f001c007c01b001f0054007cb75001f14bc007cb8b001f003c00bcb8d002f121c00bc2cb002f0b0c00bc773002f14ec00bc1a10de5003e000800f8026003e001800f800e003e00d800f96ea003e297800f9716003e05f800f9702003e0078017802e008608d80218012008612b802182da00860b48021909200860af802182ce0086039802180422e4a00bc003002f267400bc001002f001c00bc01b002f005400bc6ab002f02fc00bcb75002f1f6c00bc017005720c4015cb93005718b4002400f8006003e00d800e804b125c012c667004b0fdc0844015800600560038015970600565ba8015817e0056012801590ae00563168015800a00565c6801580fa005600a802b8c5a131a002caf7000b175c0024025800200960038025800600965ba80258a5e00965c58025817e0096009802580360096012802b872600ae29a802b899600ae25d802b83ce00ae24b802b87ee00ae1b6802b8f3e00ae38e86b4804b2e4c012c001004b001c012c003004b2dd4012c52f004b2e2c012c0bf004b2e0c012cb81004b2e34012c99d004b005c012c11b004b0094015c40700571c74015ca6b00570004015c0030057006c015cb7500570074015c04d00d500960038025817e00960b5800480431444010c51300430004010c8a500430074010c21b00432134010c28d0043019c010c25500431ee4010c3bd0219003e001800f96ea003e000800f800e003e4ce800f873a003e00786c4802f000400bc007002f000c00bcb75002f14bc00bcb8b002f02fc00bc013002f006c00bc01700431f6c010c25d00431edc010c7b50043027c010c01d0043095c010c8a50519005e00080178006005e00d86aa802b207c00ac42f10690036114800d903e00362d7829c801702fc26340078006001e5ba80078016001e00680078e46001e31680078056001e1918007817e001e00380158026005600d801580ea005603e801580ce005601680158a6a005629e801596fa00560448015810600561338015971600561fc885a801b002c006c021001b00ac006c07f001b000c006cb75001b0004006c62d001b02fc006c007001b004c006c01b001b01d4006c07d001b019c006c06f001b00b4006c535001b14f4006c6ab001b2df4006cb8d001b0224006c3f5001b18d4006c109001b043c006c03d001b003400ac015002f2e5400bc025002f146400bc6330b41005600080158042005600580158056005600980158006005600d801580ce00560378015805a005629e80158a6a00560448015817e005603e801596ea00563168015800e005642180158d56005603a801596fa00561d4801587ea005608780158c6a005601b8015806a00561368015808e0056070801582e200563d38015802a005e5c580178f9e005e00b80318f5e00c6398874e802f00cc00bc031002f08743ac40158002005600a8017802e00e63e688f4806f0ef401bc2a9006f01ec01bc58f006f09f41114035971a00d603f80358d8200d6453834a806701f4019cb8d00671c94019c24d00671734019c241166d00c603e8031971a00c639d8031890600c639285cc80570084015c00300572dd4015c0010057002c015c62d005702fc015c007005700ac018c79f00631c8c018c1710063131c018c149006300c4019c011170500c60648031903e00c63918031800200c638880318c5a00c605f80318f5a00c61628031863600c60fe8031965600c62178031885a00c636b8031808600c63c0803182e600c6515866e8057002c015c0130057000c015c01b0057087c015c21b00570174015c88d00572dd4015c62d005702fc015c467098d0086010802b970200ae001802b96ea00ae005802b805600c63cf80318e4600c60b880318df200c62eb803180fa2e32015c02100572e04015c00300572dd4015c0010057002c015c62d005702fc015c0070057004c015c01b005701f4015c067005701bc015c02d005714d4015c53d00572e34015c089005700ac018c3bd0063020c018c07b0063144c018c08100631464018c223006300c4019c3f5006700cc01ac4f9006b0b4c01ac615006b168c2c7403384e20b6a018c4ab00630f24018c271056500ae1fa810e80432e04010c00300432dd4010c00b004318b4010c0bf00430084015c79f00571c8c015c1710057131c015c6f90057207c015c5d7005716ec5984021800600865ba8021801600863168021817e0086009802180360086010802b897200ae271802b88ce131a010c0130043000c010c01b00432e04010cb750043002c010c62d004302fc010c0070043210c010c21f00430084015cb83005707ac015c14900570fd4015c2c100570424015c031021d)) (q (ReplayFast.packedGroup 4 0x9f4007c027007d002e004800b8002002e0d1800b8e221dca004c00300132dd4004cb8d00130024005c407001713bc005c00900171e7c005c00b001f0014007c001001f001c007c003001f2dd4007c013001f003c008c3a900230e94008c5350023125c008c1e90023275c008c8a11129003e001800f96ea003e000800f971a003e004800f94d6003e4ce800f800a003e38e800f801e00465c18011802e00463c08011802a00460088322802f003c00bcb83002f000c00bcb75002f000400bc007002f001400bc009002f2e3400bc00b002f1e7c00bc52f002f2e2c00bc71d002f29ac00bc5d7002f267400bc7ff002f00bc00bc015002f28ac00bc043002f007c00bc20b0cdd0056001801596ea005638e8015817e00563918015813a00562a080158032008a007c003001f2dd4007c001001f001c007c005001f0024007cb8d001f101c007c79f001f14bc007cb8b001f1c74007ca6b001f175c007c0bf001f2674007c36b001f2144007c7ad001f0df4007c091001f2bdc007c45d001f1ba4007c01d001f2e4c007c7c1001f106c007c84d001f0b44007c74f001f1cc4007c3d9001f007c007c1c3001f0fdc331400b8002002e388800982d600260038008800b0054002c0050017003c005c00100172e04005c00300172dd4005c79f0017) (q (ReplayFast.packedGroup 2 0x3c004c0bf00130024005cb75001714bc005c71d00172e2c005c49b00170034005c219098d00160078005800e00160058005817e00160048005800a004600180118f3e0046062801196ea004624b8011914200463b18011839e2252007c009001f0004007c007001f000c007cb75001f004c007c773001f) (ReplayFast.packedGroup 0 0x2dfc000c52500030004001c81700070014001c0070007004c001c0030013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2210000000000000100002001000000100020002000000001121200002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2210000000000000100002001000000100020002000000001121200002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2210000000000000100002001000000100020002000000001121200002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 45, 48, 53, 56, 60, 97, 113, 128, 156, 169, 188, 244, 249, 253] 0x2210000000000000100002001000000100020002000000001121200002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 24 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 23) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 23 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 122 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 57) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 57 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 124 ≠ false
    have hv : Q7.OrbitH7.ext p d 124 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
