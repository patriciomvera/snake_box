import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1762ac4d83b)) (.fork (leaf 0xba1542681d) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fa3746d89d)) (.fork (leaf 0x17627c4d88b) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1de33c6384f)) (.fork (leaf 0x1021f43a86d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x103145) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ca35462845)) (.fork (leaf 0xfa1b43584d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1822844e899) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x14224446889) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xee1bc33827) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1e6394718c3)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ae354698c3)) (.fork (leaf 0x13623c45883) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x2023c460881)) (.fork (leaf 0x1622bc56831) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ba3346588d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x124818))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f63cc69873)) (.fork (leaf 0x15229c52889) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xba15426845)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1021842f851) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ba2744d81d) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1a233c66851)) (.fork (leaf 0x20220430841) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1b234464889)) (.fork (leaf 0xfe1bc3384f) (leaf 0x122814))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x13a2644a893) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x7e0dc17827)) (.fork (leaf 0x16e2cc53897) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x19631461883)) (.fork (leaf 0x1d21a433849) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e636c698c3)) (.fork (leaf 0x19a2b44680d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x610a212422843084)) (.fork (leaf 0x1762d459893) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfe1dc39837) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1762b45588b) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1b634c6585b)) (.fork (leaf 0x1b22e44c889) (leaf 0x134838))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17e2f45d83b) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xc217c2d81f) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1ba2844e89b) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x2022043f841) (leaf 0x1288a0))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x2023e47a8b9)) (.fork (leaf 0x17e2c45782f) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ae33c63847)) (.fork (leaf 0xe21bc35867) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e23bc678af)) (.fork (leaf 0x14e29451883) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee3646b897)) (.fork (leaf 0x13625449883) (leaf 0x130830))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1722dc59897) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ca38c628a5)) (.fork (leaf 0x17e2844f897) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1e635469893)) (.fork (leaf 0x19a2744688b) (leaf 0x12c828))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x5d03a)) (.fork (leaf 0x1e22c4568a9) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1a23344684d)) (.fork (leaf 0xf21d42a835) (leaf 0x12589a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1d22c454889) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1f63746d89b)) (.fork (leaf 0x1422644b889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x2023c440871)) (.fork (leaf 0x1f22e45b899) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 91 [92, 89, 75] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xe61ac31843) (leaf 0x11a804))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1be35c4f85f)) (.fork (leaf 0x17a2844e81d) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1a233c48851)) (.fork (leaf 0x15224444809) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b63346588b)) (.fork (leaf 0x1e61dc39863) (leaf 0x123816))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1c23646b899)) (.fork (leaf 0x1aa2d44c895) (leaf 0x106605262))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x720dc1a833)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1aa334628c3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xc4581300))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1e23a472869)) (.fork (leaf 0x1822844f89d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea3646a895)) (.fork (leaf 0x19e27c4788b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x18620c21803)) (.fork (leaf 0x1762dc59833) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1de37c688cf)) (.fork (leaf 0x106a0b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1622b45288d) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1c23746d89d)) (.fork (leaf 0x1b62744d893) (leaf 0x11161b434))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x14227c4e89b)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xfa1742681d) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1b627c4d81b) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1be33c4784f)) (.fork (leaf 0x1021fc3b83f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x112a23)) (.fork (leaf 0x1de2c4578a7) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ae324638c3)) (.fork (leaf 0xfa1b42682d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1da3946686d)) (.fork (leaf 0x1c22844e891) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1a228448889) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x13e25c0f817)) (.fork (leaf 0x17a2d44a835) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1d2394718c5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b6354698c3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x7)) (.fork (leaf 0x1822c457891) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ba344668c5)) (.fork (leaf 0xf21d439835) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1622a452889) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1be3746d85b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822e45b8a9) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x17a2d45689d)) (.fork (leaf 0xd619c31823) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1422744a81d) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1c234467891)) (.fork (leaf 0x14624c41803) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1de2fc5782f) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x19e334658c3)) (.fork (leaf 0x108a0f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1aa2744a893) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17e2dc4b837) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c632c61883)) (.fork (leaf 0xde1b43582b) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x15e27c4888f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1e62d459893) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1a233c6584f)) (.fork (leaf 0xfe1dc33837) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f23d4728b5)) (.fork (leaf 0x15e2ac4582b) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1b632c4d85b)) (.fork (leaf 0x17627c4e89b) (leaf 0x110619430))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1ea3545a895)) (.fork (leaf 0x1f62f45d83b) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 85 [87, 69, 21] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xfe17c2d81f) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x13a26c4a81d) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1a233c668c9)) (.fork (leaf 0x2022043c861) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x104147) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1de2bc558a7) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1d232463889)) (.fork (leaf 0xde1ac3382f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023c4778d1)) (.fork (leaf 0x16629c51883) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1a625c49883) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1422741081d)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x2023045c8a1)) (.fork (leaf 0x1d21c434867) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b635c69853)) (.fork (leaf 0x19a2b44888d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x73066)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf21dc39867) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1762bc568ab) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x1722644a889) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1722d454839) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1822fc5789f)) (.fork (leaf 0xd219c31827) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x2023846e8a1)) (.fork (leaf 0x17a2744a81d) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1c234466891)) (.fork (leaf 0x1922a444809) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x2023f470881)) (.fork (leaf 0x1622bc568a9) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1121cb)) (.fork (leaf 0x1e61cc29833) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ee3cc71873)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1f23646b899)) (.fork (leaf 0x16e2644b893) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xee1cc1b833)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ca334648c5)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1d239464869)) (.fork (leaf 0x1c22844f899) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x12223c46889) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc214426811) (leaf 0x19222424809)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x19e32c6388f)) (.fork (leaf 0x1021e434859) (leaf 0x12781e))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1f23dc798b7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1762744d81b) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x17a2d4568a5)) (leaf 0x1f62ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(bitC h 36 1 2 (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xfa1742a81d) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1c23746a89d)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1de37c6788f)) (.fork (leaf 0x1021f43683d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x107145) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17e2c4578a7) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1111c5)) (.fork (leaf 0xda1ac2682d) (leaf 0x120810))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1422744c821) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1b235c698c7)) (.fork (leaf 0x1a224446889) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xea1541a815)) (.fork (leaf 0x17a2e45a835) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xee19c23827) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1e639471863)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ae35469893)) (.fork (leaf 0x19626c45883) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x5)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1da3346584d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1e638c698b3)) (.fork (leaf 0x1722a453889) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1f23646a899)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1a233c2884f)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1822f45a8ad)) (.fork (leaf 0xe61ac33863) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1be36c6789f)) (.fork (leaf 0x17a2844e895) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e2344678c9)) (.fork (leaf 0x14622c41803) (leaf 0x129822))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1de2bc5382f) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d236464889)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1aa2644a893) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x7a0ec1682b)) (.fork (leaf 0x16e2cc53837) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x19631c61883)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e634c49853)) (.fork (leaf 0x15e2444788b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x640a813024043084)) (.fork (leaf 0x1762d459833) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1de344678cb)) (.fork (leaf 0x1ee1dc39867) (leaf 0x12681c))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1762bc5588b) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1b634c4d85b)) (.fork (leaf 0x13e2744d893) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x17a2d44e895)) (.fork (leaf 0x1f62f45d89b) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 105 [121, 73, 41] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1822f45d8b5)) (.fork (leaf 0xbe16c2781f) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ba3344e85d)) (.fork (leaf 0x17a2744d895) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x2022043e861) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1de2c45782f) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1a232463889)) (.fork (leaf 0xfe1bc35867) (leaf 0x121892))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1de33c5786f)) (.fork (leaf 0x1c629451883) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ee35c63897)) (.fork (leaf 0x1a625449883) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1722dc59837) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x2023045e8a1)) (.fork (leaf 0xe21a433849) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1da3a4728c5)) (.fork (leaf 0x17e2844f81f) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x15a2744888d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x6a054)) (.fork (leaf 0x1e22c456891) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ba3344684d)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1b22644b889) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x2023f44087d)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 91 [92, 89, 27] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1822fc5d89f)) (.fork (leaf 0xee1a433863) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1be33c4f85f)) (.fork (leaf 0x13a2544681d) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e2344668c9)) (.fork (leaf 0x15226444809) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b633c6588b)) (.fork (leaf 0x1e61cc31853) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1f63dc79873)) (.fork (leaf 0x1ca2b452825) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1aa2744a815) (leaf 0x107607262))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xea1cc1a833)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ca354628c3)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x11f80e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f23a4728a9)) (.fork (leaf 0x14227c4e821) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1aa3144a855)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1322240c809)) (.fork (leaf 0x1e62dc59893) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1de3446784f)) (.fork (leaf 0x1021e43a869) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1ea3545a875)) (.fork (leaf 0x1da2c45688d) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1b62744d88b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1f62ec598ab) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x10615d) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ba3546685d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021fc2f83f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023e47b8b9)) (.fork (leaf 0x17e2c45788f) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ae33c638c3)) (.fork (leaf 0x10316d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1822844e821) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x340580a012223846010) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xe615429813) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x398370680ce18823026) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1da394718c5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1b635469893)) (.fork (leaf 0x19a2444688b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x4f01e)) (.fork (leaf 0x1622bc48831) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ba3446684d)) (.fork (leaf 0xea1cc2a835) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1d22a452889) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xde1ac33863)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(bitC h 53 0 1 (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1fa2f45689d)) (.fork (leaf 0xe619c31843) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1be35c6785f)) (.fork (leaf 0x1422744681d) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e234467891)) (.fork (leaf 0x18628c41803) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x19e3346588b)) (.fork (leaf 0x1021c436869) (leaf 0xd259d338))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ea3cc71873)) (.fork (leaf 0x16a2b4548a5) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1b235c6a859)) (.fork (leaf 0x16a2744c895) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1622b41882d)) (.fork (leaf 0x16e29c4b837) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x19a324628c3)) (.fork (leaf 0xde1ac3182b) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e23a4728c9)) (.fork (leaf 0x14227c4e899) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ba3646a855)) (.fork (leaf 0x19e2bc4888f) (leaf 0x12e82c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x12620c09803)) (.fork (leaf 0x1762dc59893) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1a233c6388f)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1da2b45588d) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x13e2744d81b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1be35c4f897)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xfe17c2781f) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1c237c6789f)) (.fork (leaf 0x13a26c4681d) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e2344678cd)) (.fork (leaf 0x20220438861) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fe3ec798db)) (.fork (leaf 0x17e2bc5582f) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b232462889)) (.fork (leaf 0xfe1bc3584f) (leaf 0xced96242))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023c4688b1)) (.fork (leaf 0x1662ac51883) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1a626c49883) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x7a0d416825)) (.fork (leaf 0x17e2dc59897) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xf21a433829) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e635c69893)) (.fork (leaf 0x15a2744680d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x79072)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf21dc33837) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15e2b45582b) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1722844c889) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1da3345688d)) (.fork (leaf 0x1722d44c839) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xee1a433847) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x2023846c8a1)) (.fork (leaf 0x1ba2744681d) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1a233448851)) (.fork (leaf 0x13623445883) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x2023e460881)) (.fork (leaf 0x1622bc56891) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1da334658c5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f63cc718b3)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1b235c4c859)) (.fork (leaf 0x16e27c4c897) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1722dc1c837)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ca354668c5)) (.fork (leaf 0xe21b43584d) (leaf 0xc758723e))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1822844f891) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x16224447889) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xe214426811) (leaf 0x13a2340e80d)) (.fork (leaf 0x17a2d459835) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1de33c6584f)) (.fork (leaf 0x102a03) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ba36c6689d)) (.fork (leaf 0x17627c4d893) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x17e2dc578a7)) (leaf 0x1f62ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f62ec5583b)) (.fork (leaf 0x1ba1742a84d) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1b627c4d88b) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x19e31c4784f)) (.fork (leaf 0x1021f43685d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x105145) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xfa1b43582d) (leaf 0xc8589310))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1c22844e899) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x16224446889) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x13a2540e815)) (.fork (leaf 0x16a2cc4a835) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17e2ec5783f)) (.fork (leaf 0xde19c23827) (leaf 0xb8569236))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1e6394718a3)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x19623c45883) (leaf 0x12b826))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x20238460881)) (.fork (leaf 0x1822c4578a9) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ba3346584d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x124898))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f63cc59873)) (.fork (leaf 0x1622a453889) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1b235464859)) (.fork (leaf 0x16e27c4b893) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xde19c27847)) (.fork (leaf 0x1722dc5a899) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1422744a88d) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1c2344678c9)) (.fork (leaf 0x12622c41803) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x15e29c4782f) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d234464889)) (.fork (leaf 0xde19c2782f) (leaf 0x122894))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x15a2a4528a3) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x16a2644a893) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xee19c1b827)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1a631461883)) (.fork (leaf 0x1d21a433829) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e636c69893)) (.fork (leaf 0x13e2444788b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x2402803004003004)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xee1cc33837) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1762bc558a3) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1f636c6985b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1de33c5788f)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1fa3746689d)) (.fork (leaf 0x13a26c4a88d) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x2022043e871) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1622bc4782f) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x19231c62889)) (.fork (leaf 0xe21bc3584f) (leaf 0x121812))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fe3bc678af)) (.fork (leaf 0x16629451883) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ae34c63897)) (.fork (leaf 0x16625449883) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ee2e45b8b3) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x2023045e8b9)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1be2fc5089f) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1b635c698c3)) (.fork (leaf 0x19a2b44688b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x6604c)) (.fork (leaf 0x1822c456891) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x19a3144684d)) (.fork (leaf 0xfa1d42a835) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1d22e454889) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f63746d85b)) (.fork (leaf 0x1722644b889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x2023e440879)) (.fork (leaf 0x1722dc4c839) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 91 [92, 89, 123] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1822fc5d8af)) (.fork (leaf 0xe61ac31823) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1ba2844e81d) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1c2344668c9)) (.fork (leaf 0x19224444809) (leaf 0x12a824))) (.fork (.fork (leaf 0xda14426845) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b633c658c3)) (.fork (leaf 0x1e61dc39853) (leaf 0x123896))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1c23646b859)) (.fork (leaf 0x1aa2d44e895) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x7a0ec1a833)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ca334628c3)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1c22844f89d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3646a855)) (.fork (leaf 0x19e2bc4788b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xc214426849) (leaf 0x12222408809)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1be3446788f)) (.fork (leaf 0x1021e43b869) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17a2c45682d) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1762744d88b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ba3546689d)) (.fork (leaf 0x1b62ec4d893) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1021fc3785f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1622bc5382f) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ae33c648c7)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1da3945686d)) (.fork (leaf 0x14227448821) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1be3646b897)) (.fork (leaf 0x1a22c448889) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe615429843) (leaf 0x4207c0e81b)) (.fork (leaf 0x16a2944a835) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x17e2dc5783f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xba56d236))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1d2394718a5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x15a2444688b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x87)) (.fork (leaf 0x1e22c457891) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1a23346284d)) (.fork (leaf 0xfa1d439835) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1722a452889) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1ae27c4b817) (leaf 0x133836))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x20238440861)) (.fork (leaf 0x1822e45b899) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1c61ac33863) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ba2844e88d) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1c234467851)) (.fork (leaf 0x18624c41803) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b633c668cb)) (.fork (leaf 0x1021c437851) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f63d479873)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1b235c6a899)) (.fork (leaf 0x1aa2d44a893) (leaf 0x105603262))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xda1ac3182b) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ba3646a895)) (.fork (leaf 0x19e27c4888f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x11620c05803)) (.fork (leaf 0x1762dc598a3) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1de344678c7)) (.fork (leaf 0x1ee1dc33837) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x15a2ac5288d) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1b627c4e89b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x17e2dc4f897)) (.fork (leaf 0x17e2ec5983b) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1be17c2d81f) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1ba2744d88d) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c2344678cd)) (.fork (leaf 0x2022043c841) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1de2fc578ab) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1a232462889)) (.fork (leaf 0x1de1bc35867) (leaf 0xce595242))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023c4768e9)) (.fork (leaf 0x1c629c51883) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x16626c49883) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x14227c1081f)) (.fork (leaf 0x1722dc53837) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x202304588a1)) (.fork (leaf 0xf21a433849) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1d2394628a5)) (.fork (leaf 0x1be27c4d81f) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e635c698c3)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x7506a)) (.fork (leaf 0x16e2d459893) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xf21dc39837) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x15e2b45588b) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1be36c6585b)) (.fork (leaf 0x1b22644a889) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1f22e45a899) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xee1bc34867) (leaf 0xb6565234))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x2023846c8d1)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e234466891)) (.fork (leaf 0x11e23445883) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xda17426845) (leaf 0x2023e470881)) (.fork (leaf 0x1822c4578ad) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ba334658c5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1f23646b859)) (.fork (leaf 0x1ae2644b893) (leaf 0x10960b264))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1722d41c835)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ca354648c5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1d239454869)) (.fork (leaf 0x14227c4c821) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x14224447889) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xba1340e80d)) (.fork (leaf 0x1e62ec59893) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1be33c6584f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12789e))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1b62744d81b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x1da394568a5)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1c23746689d)) (.fork (leaf 0x17627c4d81b) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1de37c6784f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x10c145) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1622bc5388f) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x19e324638c3)) (.fork (leaf 0x1da1b43584d) (leaf 0x120890))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1da394668ad)) (.fork (leaf 0x1822844e891) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1b235c69897)) (.fork (leaf 0x16228448889) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xb615429813) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1722d452835) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17e2dc5789f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xb956b236))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1da3a4728e3)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ae35469853)) (.fork (leaf 0x1962ac45883) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x85)) (.fork (leaf 0x1622bc54831) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x19a32c4684d)) (.fork (leaf 0xf21d439855) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1e638c59873)) (.fork (leaf 0x1d22a453889) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1b23544c859)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xba16c2a853)) (.fork (leaf 0x1722dc5a839) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1822f45689d)) (.fork (leaf 0xd619c31843) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ba2844e895) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1a233c64851)) (.fork (leaf 0x18622c41803) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023f47d8bd)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x10416f) (leaf 0xd159b244))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1f63d4798e3)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x16a2744a893) (leaf 0x131832))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xda1ac1682b)) (.fork (leaf 0x1ee2dc59837) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1c631c61883)) (.fork (leaf 0x104169) (leaf 0x11e88c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x19e2444788b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1a233c6588f)) (.fork (leaf 0x1ee1dc39837) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1762bc5582b) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f636c6585b)) (.fork (leaf 0x13e2744d88b) (leaf 0x110619268))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1ba3544e895)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1be17c2d84f) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1ba2744d895) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x2022043e841) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x101147) (leaf 0x1fa3ec798db)) (.fork (leaf 0x15e2ac5388f) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1b232463889)) (.fork (leaf 0xde1ac3384f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2023c4778e9)) (.fork (leaf 0x15629c51883) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x16625c49883) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x101153) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e2e45b897) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x2023045c8b1)) (.fork (leaf 0xe21a433829) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1be2844f81f) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b635c69893)) (.fork (leaf 0x19a2744888d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x72064)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x108175) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f23d4798e5)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1be36c6985b)) (.fork (leaf 0x1422644a889) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822e45a899) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1822fc5b8af)) (.fork (leaf 0xd219c31847) (leaf 0xb5563234))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x2023846e8d1)) (.fork (leaf 0x1ba2f44e895) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1a233464851)) (.fork (leaf 0x19226444809) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x2023fc60881)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3943a86d0cc1963084504a)) (.fork (leaf 0x1e61cc31833) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1b235c64859)) (.fork (leaf 0x13e2644b893) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1aa334648c5)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f23a472869)) (.fork (leaf 0x1822844f899) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x19e2bc4780f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x15222414809)) (.fork (leaf 0x1e62dc59833) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1de33c658c7)) (.fork (leaf 0x1021e43a859) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13583a))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1762cc5583b) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 101 [102, 97, 109, 117, 69, 37] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xc217c2d84f) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1422744d895) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x128820))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1de2fc588af) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ae31c61847)) (.fork (leaf 0x10616d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1da3345686d)) (.fork (leaf 0x1c22844e821) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b235c63897)) (.fork (leaf 0x12e25449883) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xba16c0e81b)) (.fork (leaf 0x1722dc598a7) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea394718a5)) (.fork (leaf 0x14227c4d897) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1e6354698c3)) (.fork (leaf 0x15a2744688b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x5b036)) (.fork (leaf 0x1822c4568a9) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1da3446684d)) (.fork (leaf 0x1ea1d439835) (leaf 0x12581a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1722c454889) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ba36c6585b)) (.fork (leaf 0x13225c4a889) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xee1cc33863)) (.fork (leaf 0x1722dc54839) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17a2b44e83d)) (.fork (leaf 0xe619c31823) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ba2f45089d) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e234467851)) (.fork (leaf 0x13224444809) (leaf 0xeadce252))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b6334658c3)) (.fork (leaf 0x1e61d439853) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1aa2744c895) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ee2dc53837) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ca324628c3)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1e23a4728a9)) (.fork (leaf 0x14227c4e891) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b235462895)) (.fork (leaf 0x15e27c4788b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x14620c11803)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1a233c6384f)) (.fork (leaf 0x104177) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17a2c4568a5) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1762744d893) (leaf 0x11161b268))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1021842f859) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x17a2744d81d) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1a233c66891)) (.fork (leaf 0x20220438841) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1de2fc578a7) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1d232462889)) (.fork (leaf 0xde1ac2782f) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c62cc51883) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x15a29416825)) (.fork (leaf 0x17e2dc59837) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x18e31461883)) (.fork (leaf 0x1d21e434867) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ea394628a5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e635c69853)) (.fork (leaf 0x19a2744680d) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x2102202402803004)) (.fork (leaf 0x1762d4598a3) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfe1dc39867) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1762b4558a3) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1b22844c889) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17e2ec5789f)) (.fork (leaf 0xee1bc33847) (leaf 0x11b806))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x19623445883) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x2023c470881)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x19a32c6288d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f63cc71873)) (.fork (leaf 0x16e2bc53827) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1c23646a899)) (.fork (leaf 0x1ae27c4c897) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x20230440841)) (.fork (leaf 0x1822e45b8b5) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ca33462845)) (.fork (leaf 0xe21b43582d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1c22844f891) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1a224447889) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16a2cc52895) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1be33c6384f)) (.fork (leaf 0x104a07) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x102145) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1b627c4d893) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1622bc568ab)) (leaf 0x1f62ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d3c12c8ba304a90ca65228b56864f027c5a743258836269c4d0432396aa25e4101897c86430a7c18fc387070608da18ec36906de08ea18dcfe71fed0a461488e44862b0a4472142fb8522390217cc2911c7d0bd61488e3c84eb09d46ae42f184ea356a176c2751ab10b9e13a8d5685cb09d46aa427f84fe353a171c27f1a990b8613f8d4a85bf09fc6a442db84fe351a141c2831a610b5e1418d2e859b0a0c69642cb850634aa164c2831a510b1e0058d20858b0a3c66542c3851e3322160c28f198d0afe1478cc485730a046544287850e326215bc287192d0a261448c8a85270a24644427d98f60a4c13e8c6c85570a4c63442a996920c52153cb4505f50a965a282f8829f2d140a7406196920182151c88116ad0a8657285b30f190a7e1f583d8853b1cd45f1873285371ce435686fe853319f433f8b68852f04445a642919c72000471d405196a60d2c028835285171bfc5ec86fc850b328465180978b6a025c5aa42839a4a091c693427f9a8635140b3cb4f02ce2d6213dcd33173e34d213ccd5f0dba358213acd510496354a138c5f916a103e66888d0f17323392077ccf901de33ea005c00b1a1633e467d817100160a341478d0b01f232ec6658cdd00160a3c1408d0b01f234346788cf319ca33646648297197105c66678b9719a103e667d8cf919622e24659400b853203e41478ccd051a32fc1458caf050e327c0b8827504f209ec13f827100163fd47f98c2e8017002c61e427184e2312a13fc28318a909ee13f8c6284f309ec639427584ea320a0b8c285192103e6147828d05020a1c1448ce119c6333c6688ccb197632f46588cb31956326464580f904fa09e46358c6d18ce316c0b88c5881f331ec63a8c7701f20a4214cc28f051a0a0467a8cf719ca0a5466e8ccb197a0a5e6548ca11706328a14acce5199e2e4466842938526315c1208c58852709e462d42918cb22d32147ccc10492330a146c281051632b2140c28d051e0a0413e827918fa31fc63b8c6b18da319c62d816f18b10a3e1448c8c851b0a1c64d428b85160a241428c8e85170a1c64e4289990a000c64342879926090c64a428584ea0a04640427584f609d4638427b84fe09ec630427f850609fc629428385060a147f98ff118590a160058c3a850709c4624428184ea09f4637427584f609d462f427b84fe09ec628427f84fe0a047f88fef18550a060058c3884ff09c4623427d84ea09e462e427584f609d4627427b84f609f47f78fed185109f60058c3684f709c4622427984ea313413c827b1fd63fa4612427b801630ca13cc271188109d613a82791fda3fac6134279801630d213acc4304e32d2461f400b968a30c2004c00917ae002a137c00917aa002a136c00917a6002a12dc00917a2002a126c0091796002a003c009177e002a002c00516f2001a125c00516ee001a124c00516ea001a001c00516e6001a000c00116e2000a123c00116de000a121c00116da000a120c00116d6000a11ecb4b168e2d9211dcb49168a2d8a11ccb4716962d8211bcb4516922d7a114c00b16860022113c00b167e0022112c00b16760022111c00b16720022110cb330015087e598800a842f2cac00542139622002a108cb0b0015083e54e800a841b2a5c005420b914a001a104c8a3000d081e4508006840b227c0034203913a001a0fec899000d07ee44b800683f3225400341f39126001a0f8c861000507be368800683db1b3c00341e38d9a001a0ecc6c9000d075e362800683a71b0c00341d18d32000a0e3c695000507162f08006837f177c00341b78bba001a0d9c5db000d06be2ec8006835b175c003419f8baa001a0cec5d3000d066e2e880068333173c00341978b2e000a0c8c5950005063e2c880028317163c00141878b16001a0c2c589000d05f62c3800682f7161400341798b06001a0bbc581000d05d62bf800682e715ec00341718a7a000a0b7c53b000505b60038539000905ae0038537000905a600385350009056e003853300090556003853100090546003852f0009051e001852d0001050e001852b000105060018529000104fe0018527000104f600185250001048e00185230001042e004852100150426004851f00150416004851d00150406004851b001503fe0048519001503ce0048517001503c60048515001503a600485110015039e285800881c3140c00440df8a02002206ec4f50011036e256800881b312ac00440d78842002206ac3270009034e192800481a30c8c00240cd86420012064c31b0009031e173800081870b9400040bf85c6000205cc2e1000102c616f8000815f05e400240ad82ee0012055c173000902a60b88004814f05bc00240a582da0012051c16b000902660a08000810b04f4000408381620012040c0af000901f6056800480f702a40024079814e001203bc0a5000901d6051800480e301f4000406f80f60002036c079000101ae03b800080d301d4000406780de0012032c06d0009014603580048097019c002404980ca0012016c02d000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1a343478b6887fb16a432143cf8eaa1d4c5b4411792c60ff2081cb510dbe1de4404404b915e08e2019cb51103e00ca01bc81f101100d64de89b7047900ce5a886d90bd220fc25640319b2e36b2013cde104ca378a012c031006e009c012804b0206045c08a803516a610f401984e7087e000c120840d04260f3c5aa851708421abc5ab4437944a27b20c8c9a117da266a08ac1151699045e0198035006200dc00180270482045c0c8440596a21b64408419196a62d74229843709c2084c5a885210322062c2028b568a43190c2f7840516ad147e5ad8425092e0b5227dc98116a913b65ad84250927126416a442196a622ac2f588db0c8a19b41da4117822e2d3a1e2c6df06531aa435042d588de2d6a101cfa104b63e8a08bc0270066139c0818035009600dc01282410406000c08b8b5116a6103436c8213038e1bec39d873f16a615d4518883f0bd2108411e888b06522a4c27d8a0714260f1421d8b6912be124a08bcb53169a045c16a8b510db212b42f78617081a084c2028b568407080c5a844e7903e2d42249c9b513410ca62ba8a31107e17a4210823d11160ca420b818b082a1342210c199035a19aa194c23d076a222c48b88a916ae1aa411c4203806600d45a98031006e000c013881f0db20ca45188493040620fc2f48a071416284c3258b550ce219b41c4840d038e1bec11e873f111610ec4d089b516d2002458f84e6865300dc01a8b5300661b6440f80290096009c0128103000609040088b4d022e105420d841905aa12b42f7840d16b6084c27684f306522d5c3548469047222a4446842089db1b6440f84ad16a617bc20682130a42207c36c8b53095a17bc20686fb0e7e1cec0e38213140e282c50983c509da2d5421d83890a3e067c4d0888d04721aa45ab4521880a2d5a28fc43b047a0ed44458915134222a44da84c716d22c7c407451d833e107a28dcb4d059e045a284c1171699138640f8b5087bb08f443b89808207009c081803516a600cc1208003006200dc1ee84e1150e2d5a1e7c4e516a616bc2d483cf10ee142411e82390e721b5c37e450989ca2d4c2d7850882232d345c381108a332b346068ad289c313845a845098b520f3c43b82390d4608f2270cb53087a207c36c8509038e2d54270851787b62f1c1eb43dd87ba2d42050c0a10b962d3228acecd1dc5144e79b824d1e7114167e185048a2321f45ab43dd804e00940188037009600d45a9810307ba10f42498b4d170e2d3a286c4250975142e5e484c08a13207c2728b53079e21dc2d785a9047208f436f81c689a7134c7e6450589a63f2a261c4c3176a12ea281c81f0bd21912280cb5303e607e446b44fb89ca2d4c11e887916ad13e643f8b56838f1bec0ec86f88207071c51881030b9613445a844f78bca167a1f6cb5316ae21fc15343c5942a27f41ec4203878a124c50a83d8838f00cc01a8037004e000c1208b4d0142071c1f68b5d16a610dc5a8819196a6114c40f86d904261bec0ec8a2d09ca080c0c8840516ad13862fb88ab0c8a236c0d683b4832316840c8823d1116267a25bc4cd097d0fb60e38037006a009c0188b5316ba00cc21b845304822d4440f8643042617bc2028b56838f00cc0138037169a028401a8241038e2d4c001840d09ee13e45a841c7969a02840188037006a2d4c0198b51078a105440f800d07da28b401382410db2103410986fb09f61cfc0ec873b16a21b6440f80030032281c5058a15142610dc5aa83d90876071c1c4899d163e138425b44fb880a2d5a27ccb53145a10342728003103e1b6410986fb03b2080c21a888b047a16842028b56840706cc10144f7945a2d4c31b841916a213b64fe86d909da1bea27ac73b0e7e2da2279ca9508dd13be48a8be3122513b639f873b140e282c50a8a1316aa0f6421d8389096e26744dc8b69163e2104273ca93166913965a988d9182e235a270c9b916d1134e7e3826d1f9113465a685750955131e3bd8779047111a64ae8468896f1cfc39c843b03f608f2256c80b181a2042255cb4d107e17a432f4493903e17a4321446d943e267a21bc9fd086d0f765a8881f07b911a64ad823888a72a1c5ab44458e562ffc3964441923624745b443cf879e2d4a21fc64317e2190221eca1513fa0f6a109c6f917fe1bda0e3cb5d140e284c21d843d111a222c11c823d0ef2071c404880f15a22b243088841130a2da410985e2887b265c4ad82390ef2203c387870d082d10ee57b8afd16d110e6446890a886f282c50a8b55070a0f62101c203047910d64cf8c1f13311086439886a883f082c11e4417921a305c48543c5903e0f12206ca8716ad102e43e8adf14c50d8e1b18b54880b2d4c3548239115221cc46c43ff907e202a1fec96104710fee35a8b56814302845a743ed92ba17bc3bd859e87bb0f1414b83db0bd2285432143cf915221c446c43c593fa17dc32143c3847a0ed44458912877f156439e870083f7265c0fd899c877b059422343bb96ba1d9c1dccae515950ede5a7815904b10ed648f891904790ec621283a589c612ea1d1ca1714422da21d0c4e7169d0d864d38360873727d44f78b6887170fcc1ec8365871e0e4411b4363864625f41b0c9ab04790d6e3978b59084a126c23c4359969e138c1abc09f049d0d1e08d811d04750cde5dd878c865f2bd457284c0865b25044a282388657) (ReplayFast.packedGroup 6 0x166c71a42bf85f60afc2e38e24857f166c71942b785f20adc2e38e22856f166c71842ab85560bb405e8d3b05c10aae13c8d6685270a4c17382df059634e2149c2791ac90a1615f858f050a0adc14982ab0b3910ae2158b588cff3e5c24d8f988cfb138c5ac40a381462d3a296c243013e14b20a2c247031a057c0a245d587de1752322c3ef16aa2b7c2ea459f848616942cf407f8486021c03f45b796a220fc2db41fd8e7a07f205ac243016a027c03f457b848615ea119c25f029a08cc2994329848e0ca2270cb4f02b213821fec5ef07f9143e5ac8b03077a2d3a24ecb5d15c2290456543b187622d72237c46f16b5002624e80090826143a260c64517ce192a08ac4c116b904460888114895b12b45a840b3849202ca33dc4c116b912ee25d8b5c888f111c5ac43af875e2d5233cc00110d519de12d8a9e8cd329945ab426d84da2c52283c005114d09be13785068ccf20345a8466590122d422f1c2490bc5198e4bf8b548cc325ec5aa42e980020ba232fc97d16a91636001858c849b093451f465b91c22d4a32bc24702890eb61d68b5487670ecc5aa4423849a108a1a5c34b16a51956120802e889311245ac445188a22d62227c44f16b111362268b5880e7000c039447788ee2d6a238c47116b511d623a8b5a88e711cc5ad464f848e1a82129c253169d095612a8b4e84a309445a742dd800e0b7212bc257169d0d4e1a98b5286a30d445a9434d869a2d4a326c47916b519265348b568c83235c5a9463b94d62d5a31bc8d916a518be1378b288c5b23745a94627959a2d72312cad116b9188e5648b5c8c3f203c5a8461794c22d5a30acad316b9184e5678b5c8c132b2c5ae410f821e2d32086c10d169912f625e8b5c8c0f19945a646038486167a2ffc669169917ee32f8b4c8bb3199c5a645618cc22d3222dc81116a111563318b4c859b202c5a842c1900e2d42144c0090a1d05c622a845b16cd011e023856116a502f616680bd1a3203e46878d111a3619d467d8cff19d20a24667827119a102f62ec82c119f633e40b882c119f2176405e828919d6334c15f858f050a0adc149859d055631945be8c6682e333946748171051102f666780bd19a100d677d80351df917e65a88809180620322f8cb51103e040a2f6c0cf019608da2f3c3f913e60f6a281c55b0a05179659183d68bc336443a08d928817102c5ab411382262d322a4c241115a15cc2a445df937e27145b445dd88ee2d6a2cec59d18f10b061608d028b2b16547de45db8b2a3eea2ecc2c11a090a161428ca48b1f163c65a45d796aa21f450689788bab2d541f983f916a6174e43e898086e33aa41b88eaa8b0f090c1c385868ba33bec4d68efc8b9f2d4c1a580d10699173618f83ef07bd172e41f85690e691726002823a8b8f387c1418e1c8b8737c46ea8dcc8b833aa44908eaa8b7b0f5c5c783e0869f0d3c5a945b9907e201a2dbc605100d16d640c88088937126c5ac45a382ca113a261cb5306a62dec1a7444b86ca13121f2cb5b08520f0624c846e874b26a44d28b68858f250c4a382c3874a2d7215ccb4f04ba095a14ac3e5081e0f82147c49f030211ea146c55311b10a0e4218b508503130c5ae427f87f610f213dcb5302ee061446b4275878226b45aa40ef88962d62076c2410a91002e13d85a304ea09fc1438d4105060b0c15c800b05020a341478d211a1e348c667829501da3344688860f194503b66548cbd01de33446678d111a1e32c465980ed0c9e2d32077cccb1972332466f8cf101de341a15cc2b919b20b1c07c8cec85870b1c07c82c319e234240058d228b4709e46b5427b9afa35ec2d1827b1ad9168e1438d3d05c60bc416bc2791ad10a1e16b85a30582342414382c319e5168e68f82c11a0633e467d8d1d1a222e6c68742c1850e33bc6768295051309f466a428784fa0ae466d427d8582168c2da82870512167413e45b5850a329a2d1c58f196d167663a857718ed166e71580071c59166673280051ccd106e2cc8b4d1e56106c79645999e5628c4796459796ae3e345458f8e8b2b2d5c7dc84cf1f6d164e7eb826f1fb10b167ef80091fc10b0e15c8cdf058a163c1468cba85730b0c2c982850571164e2c78cb88b23395c4488e58849f093c5a7458f99620284659458b9a1e34443458685047916267518eb71d723aa47558e9d178a3a522c3c08b00fd16162a786428b0708f4124823a8b0321ec4c041fd8aaa1c020f9cb5703fa07cc530457d924615f22bfc5ad0f1915f6494823c8af725442d4859e86ff0dfc4908b528af33dc422c8f728acf1cbc0e98187830e08f22b2cb5714ce304c53441bf969a067c0df86608abf25dc5aa41d38e56074c397454787020ddc11d425984b22d3a2a2cb5b092e11e22a1c4cf16ad12fe25f8b5c8a832d34302883f0cbd133e57184cf16b914fe5a68663033614f6337823c8a7707940f382368a7311f42408b668a6f2d9c15e825d04a914d65ad8485030611c2119cb85046514ce12f814d046914c61a3823b008203aa297c163049d14b60f3807e8a5710cc21882368a5311fc2418b668a4f2d5443e89f312962b7c290452596aa25f4609897e83372d34331819b0cbd148e18e834c8a4325e45aa451d94c62d5a273c9a10a3a265a270c25f04ad028e12782550146114e130823a887f270c4e3823c887b08bc5c082328843))) (q (ReplayFast.packedGroup 6 0x203639c86ad05362f74380480b8e7208f2404c0a1049d0a4e123823884fb06b40cc856081f309f407c8292900f3a2474e48059ee229ec7b941cf9b22073c6c9480396b203bc5e1844e900326ac2df899c8ffb3d4c7b242fd96aa0a8c5a282fc8ff736443a68d92887f3bec21f8efc8ff3067c0cc865e835f07140d7865e8fef13ec0d985208fe721c433c47f1813a02ca3f7c90f182a24423f6c56b121d1fae7698eda8fd3391c27c8e488fcf13ac5ac46a39342067c4cb464f8d46193a3f1c57516991f860df865e8fa7193c11c47d19de63c1a3e7c41516991f3672382f31c911f2e24b864c8f93017438e431186220ba23e3c3b5047a222c48a47c587de0f623e1c6f902f21bfa3e0cbf90df51efe7ab87bd9ed23de23ddc4150b791ee613a823a8f6f1ba42c784d30d260b5c28282f08f6b05d40c285608f6736fc6ea472d8e5a2d6a33ec67d169d1ec62d889828f5f0d8411e888b13411eb62d3860283c714740f1863a8f5717fc5f6845482f718dc0bd865a87bb2d541b183610b620f72303cb4d0cda16fc30347a9899a12f23d3cb5510fa2bcc29047a596a6156c54386368f27207c3c947a3925e24ac5b447a196ae1acc54586488f3f2064202479d8182031411b42f385460bcc5aa479b96a61214022834a8f33094c5d082548f2f08e43be80ec8f2b1ac453d86168f271b64409479184222da23c7c18109251e2e24d8497121504ee43d8616827304ec09c8b668f0f1b9c16046678582300433347858aa203b23bec6e50dc608e23bbc183046d1dd643788870cf11dce548873f0e5d159e485890f03f2159a3b8c6e10dbe08e23b7c55301d905860b086568edb2a2c028476b96aa21f4375475d8c0a27dc2d7866d103e191a102c649040a14723adc8730cf11d6640c86dd08b51d5e11b853b028900de36e80368eab10ac2128b570ea72b8430444cf899a133c3044737818a1c52396c47117561932392c2bb05a22d9a391c835102e12b238fc2ef05d11c7601c80c502fe195238dc20103fe08da38cc28305811c5e0af8656839b10bc21682368397072c0e6823a899f133c5ab47158076064c32a470f8bfa180a203c407141a2d52386ca41148608e2383ca410de7223433c46ed8dda27e42018b548ddb27fc5a946eb96aa27cc290469996a21b6440c861e8d232d44372860d05811a3e7a88f6285f33d1c79182f88d1b3bfc78846899dae3bc2343ced71dd51a0e7578ec48d030adc74c45c79d0a3a622cdce851d3d16662cd85988b6b379c6fe45979bce380a16dc2db1ba116566dd8dd08b2736ec6eb45919ae2362213cc2791b05160e6b88d8285eb0b7c3488eb085bf0adc2e38e9a856f160c15b82df05ea393a2c1c5911d0d0ade29b82b70d1e385229bc4ff0d1a37fa27fc4fd0d1237a227ec2db0d0e374a16dc2db0d0636f216dc2db0d0236ba172cbb509962d3c264853685b70b6c1728d9885b709e416d8d8484f30b2413c8d7289ef2d440ca85b4805f090402d802e87030e04493893106ee160a278cb510dca20fc3008806895325742d382430ed2171427b43c5848e290c3bc83c485b32c24442415385b2054a031c2d900c50c162548304860713c418144a789fe129a233c4ff08cd0c6627f831885ff13f417f427d84fa1a62149c27d19fe0a4c2cb8d16859309f416485931a01080e10185948b3b16742ca469584061a52374c59d0d291b567b68f7e8da73dbc7be46d19eda3df2367cf4d1eb91b367a68f5a8d973c6c18a46c99dee3c32363cef91e151b1677b8f0a8d873b3477246c19d9e3b8a35fcea51d751af67538eba8d773a9c75e46b985da3a42148ce0905211ad670582908d4337746f9469f9bbe37d234ecdb51b8d002e0058da48d37002c6d1469999fe0b2213ec69904fa335a34cccd319d50b167e882c485e33f3c16242e39fa23f5216bcfcf1fa902f605e8d8c855702f46c5400b817a002c6c74287855635d205ec69905ae0bc417180bd050e34fa34cc2ab1af11a5e1558d76858b3f4c16244d39f8a134a2cacfb50b291a567d985948bb73ec42ed46939f5e176a101cf8b040516767c482028b1f3e142ce45139f06163a18acf2906290bee79382fa88373c94289841b1e61144e2898f3c8d233a5c2e3c5911d050bb672a82ec85cf394c17342e19ca20b822ccce4d05bd164617a85c70b32392c2c88e5a8b33166473445c79ce639d2148ce1b05210b2e70c82ca857f385c15f459b9c260ada17ac68f05ea166c70885c71c41166e2cd8e2e8d1f37ec346cde50d13373c343cdb90d0736ac340cd9505cb360416dc2791add0b2668a829284f3165c13c82e505b634dc68982c884f309e46b1459799fa164e6698ce6850b319c142431b98ca0a12162c31b058a164c7ee42c5858a3f9218dc31b0b2e164c7ed4597858a3f8a101c2031f3e165c7ca420384063ea22cec59d1f3a165c7c9459d84063e9a2c7c58f1f36165c7c8458f84063e9218ac31508363cd218ac5131e810bee17d841b1e650bee2898f3e85f30be420d8f2e85f3144c79d42ed85da0be42c88e6285f3166473842ed9ce639f2173c2e705da164473042ed8b3239ba173ce731cf50b8617082e70b22397a173c5991cd90b867398e7885bf0b7c17085911cb90b862cc8e6a85bf39cc73b429185220b7c2e38e2885bf166c71b42cb862a0b2c2e38e268597) (q (ReplayFast.packedGroup 6 0x13ac5a7494d802a2532436c86d16ad234e505896a919f138c46948a5890a233a34bcb51107e1a5a421cb4f0fce229229fc1550a7d20d605b88428ce317a441a867108a91e3e3c78b5a8f3f1e7c5a8470792b61c1a4bfc7610b561c3a391c72316a111e624d84788b472d6427185a289ab150c26a437f80b20dfa41bc9270a8e24c441b45498aa61522483cf711ee615e448341618852058244fc89f16a9199e3338b50854b0bcc15242f785e62d1417b488385e62d1c44145918b3216424becb5715be08124bdc42712f310a411b49778ec618224bacb5d0a5612f24b5c5b312d525ce29582e892db2b7c5ae496b90fa2bcc4c1496790fa2d4a4b2c4271049258e78b82fa92af15d4395494d839a209249ec5730acd24e62ad855d069524de4a18b5c8c9f1adc3274935882a0f8a284c67f0d990f1e7408e8886ff02dc0bf883c86f70dec1bf8b6682270f1c2e88b5480f32d340898b7f0a1101d603a807904610a9e17982a692673c0c497c8c91e26106a3ccc02100322d3c227809d0f31020e5388f7281031e645a7407d80fa020c118407b80f60204118480b8e7a202a496c1ef0479114e010801f0032113c22943c79df60f1c77e41259a22343c0928885169921ae435858e9257212c2b2492995da18ba1bfcea906fe3aaa1bdceab1d520dec492c5c116a51a367548bc51d550be634682f8809722c4025490f944a15d44874923969a28942fd492196a20b045f9861e923b37546f548658ab621923dfc8c10f7d20e603b81ca8fe320e45aa4453868e1fc2227c25f08a5111e1c284cd0989033622380cd089d246e5ab86af0a3924665ae84e303d2045248ac95312ae08e2488cb51164608e4263860b0581242608f812102e20d1a36dc5730db6153c076490788be2d9a2a4c6db0a91241637689fd06a10ffe1ff8b508fb337843ec8de283bf2d4c1a78bc1069907760ee81df16cd240e7838f791e2e3da417d890191823d5a40ec81d150618ba47fc0930a4d23ee2a786f891f3212c5ac8163100523de2d7823c91e72d6424c844691e32d6424c844e91df11845ac48e98c1a182c11c410f821a2e2c0874161831a058227ccb510c1a23a2179c2f309f22d4a474c13f024623a45a848e791ce2d5a02ac055022123b640d85b30c8523ae4258003047523a640c87710cc9239e3348bfb0c75239602085238a462d4a077c0ab01dd095e5a78257170e094a470c14b055e08b246fcb5308021e6a447c88f088d23765a88763103217e215ac2b50459236e1678b4e91b31b641ff484596ae08e4386884491af29b428348d596b2229c5a74077852e01dc08642079d2a3acc75a85c11d02171a0bdc65b02f6081c11e48d396ba1f9c4aa861283c320ac23941db9b22364c0ed81e1047514f6336853c815308b405482308caf15d422a4157823e04845b341498292055c32b48cf96ae1acc54586f8919b2a2c23948cb863e1f123b7c6010dc215c43b748538506095a1ffc60507fd20de125823c8fd32d54572883a8f6f2d5441b86608d972d442fb8b230bf11a5e2f4845a86370c6c3db459d8636167233fc8530d950be63f4885305f1144e18d85128837214c20d45998cfe1a5a15bc7cd0b310a1633f87cd050a0adc74f42e18f9a0b82173c7cd05cd1ae63e686b8855719fc15542878cfe0a1a05ec67f01790b7e33f87cd050a0b7a340c2850cfe1f3434042db8cfe0a1416d44fd8cfe0a1427e42f5850a19fc3e682f51d8909e6142867f04f114de33f82850a6d13fe142867f09fe37f2164c67f050a0b2207cc67f050a03e234ec00b0d391ba618d86e884070c6c101469586361a522c7c31b0b1d1b3e3f486ce8d9b1fa436642fb90a60bea18ac8531e3a0c52464c7e91e9123063f48f4a917f17bc2f98238917b13a424a841905a60a22453c1630cad16e62dc8b50914b2d64451c16504ad225e0138dee8a7f2d340ad85690a7d1f760fe85550e7a225a3ecc7dd0fb208f2450c36d08462d9a44fc661181e197a44ec94f12a208e244dcb4d0176044a44cc701112f2fec37d43819d520e04755489596b6127c0c982d4907327dc41c489385062d3c0f4832a86270c4c4d0488796a60dbc0208350910b344433a8d0e82670fec3598234826304cc0988538910320fc39a487f847a2224273486d8e1a1a6c11c486b9ef63d847b2486990f608f2433c54f10cb20a437c48639ee2212c7b9486188e22f34239436d86d60db45b34563916a0eae50f89ec85470a8c1d580970a41025604980950a41152e2b1854b01d9217e5ad8485030211d242ec08d04c208d242dcb51059a187c30084c690b30dc474e88579cfe3a2242ac8a9115a08e2428c46316b11a6e5ab8adf10ea1472005c67f0d3621546bf81cf10a2002a42ac2ab0015073e0e78d6c8fd32d6c7a1842b1e8919fe69983fb1a690c6e33f8b5a850b0a142ae831a8f9b1f343f48b5290a73c842018f1e90a30a1c05e484f892e11ea426c497088d212e53d8a7904791e563ca8b5690930fbc1f1484796ae1ac4422c8730a39210e02d883d80721952339c6710ce62da241dcb55054620e62d98520906f2f9c27d456b969a08f42b5853e809f009402786549063126423d482b95122d5a413ca870d66084a412c30f05d1100e4128a1508062d4a412ca1116a9204e01e86548fc309f43f0481182ce0a72407c4e30989) (ReplayFast.packedGroup 6 0xd42137c2b104dd14de29b82b68f7b1b4448087bd06351fde43e8adf0fed2c967b88a9d1ee52c7639c86af0df91c5602c80b70e292c5e01d802e88130acc204826e962b0ab416e4b13847225fe2e2897e962320fc2dc8c0505992c3e1b88e7e89b7136c264867a961b171c3414b0b9356227a584cb5307e60d2a087c10f169925de5ae8ae512ed2c1e1a38110960b0f6c28b89b084d737841358de296071aa445f4b01813a08ea57fcea90f463aaa337c5550cde130257dc3fb0dfd278651589e095f328b451185bc95eb202c39946ad8e721ab43804af18a7a1302575c73d0aaa1bea567cd7f159d191e0bb864695d310441f383da95c71c944e38258959f09e45674ad986c216bc2924ad38ada1d32552c5e90bee2a92076c57301d92b4620189f707b51bce43a86f2955b16cc556470f8b5217143874acf8bc200c2566c25d04b12b2e43e85208e9b230447b47478e8e1d3411e47cb82961f2a554c8750e0d17fe3f384e30c2915ae5a6883f0ad509ce6f082731bc514fe29e853f0ad22fb42ff4a69944627b2533c0a104b1298e43a888482e705cc0be872e8f532d741c287a8804b009455446818d021a0a51bc8750fe11f36493823c8d271a4c282458994ce29a42c4431b94d20c6a341ca670d050a165318a370f9a0a12361ca670d85145653385148d0328dc531868085b728dc53182da89fb28dc53184fc84f328dc13c4537946e298c29b44ff946e298c27f40f9946e03e2018ca6300611a76531869c8017298c0058db51b91134e53484d28a0b29a42824ac994ce3b22562ca631b652af65318db09567299c7654aad94161e9a554c04d0ca92a965a6841507ad2a8e1ec8b9507c100f611b85ed007a00ba550c03d0f7d181e2f683d68ad72d342f48a2b0c0e15aa17acb5307e61e6a16fca6314ce28dc16f868314d60bd254fc0271b952a76508824910952a6e442879e95332b7c0498b54952f1aac3784a958aea066c2b345978b2e0afa549c1670e552a3e5ae8ae112ed26fe3098c23137d2a265a68a250cad2a06057823a94db21f45184a6b8d1a3a52534cb591f7e13ac7e04a679d7e299c75f89471d81299e5aa83891d811f3e6ed85c28c97191c5ed864a84ef09c42f487cf0a2d09ae1358b4e84e709dc139823a94cb2d5449f89f70cbd298e6d381eb1b5129865ad84850e59225e5a78dcd1bb2225a0f5c1eb169d0196032823a94bf20fc42d4a5d8bda2d32021c0430a450ad615a84ac94b724047b44a59916622d411c4777873613ea119c1890eed0246119809094af171c52ac5b5056d17d62fa88b50db5294e34382f88123113c11d8091046909a66f082691bc5293e6db80271b7e2472522c2af10b928fe6068b50947b105405d83da87bf105405d83de9477121c2394a2f8bee28ba33cc239122a19e251cc44f04b10b261648a37999e334413849178aea28ac48b4a3591923a822afcb55141616cc2af48858ebe1d8411c42c9859203e44428cfa94672d541ed83d7141a257c27d4a3196aa27cc27d4a2f903e0b32514c48508e504e60ab813908a9289e01e855d113128861fd851c943b06340c983649437103c1f483da943306240c1836488472d742128918825304a41bc84228f230f9c3c84a179d52151c7554a15857e37ac70048379d5220dc7554a13807a08da15fc7cd057d0ade3e682b685971f3416546b58f9a1ad2148c7cd05210b7e3e682de8d031f3434042f58f9a0bd22f5c5eb13fa27b23dfc0cf00b21952037c06b00de093a360cb5d15ca250c31345899d123a8c2c486bb1d961b0476f86c51de6142478386d112c61efc18d43b996ba252c1dc4a1191de214411d442b88562d6a49ec8b51279281e2ba883f03a527fe75489311d5527e6243861691d72144475492d8f8624b437f426f899609ba4b8c8b50ae6242a4b7c97112de1472243c48710562d4a4fac01700220d924f7cb5b0cd22e9c28f49eb8e0227a65ee86fe93c320043d749db902e20845b449d98ada1cf439749d5938e09fa47bc8f716a923ae47788ea939f023407549cd96b2213424b80a508a1272e2e285fa91ef23dc1b14453811a114a460cb55134e2302426c84d16b10ca6521832893932d640b288f2938f098c12e8b66938b027403c40ef96b20574077459f8b76167a40acb4f04be057412b4769902a20cc30f47678ece1da411c49c396b2128c1de49bf96ba257c31147cd9c1e20bc70640bd8f9a02f44dc8d86817b02f46cf49b99b22364c5d78d7e933317cc3c24835870a1f123e5c1e50852229a3b2c093055e08b45d8822a86170c2c174450d8ec61d945a78b5d09c60e1428643bd96b2138c1de4669884a1f2a300c189106902ce5ab86691822192203ec5fd0c0208e203dc9971836266203ac07b00fa01d405949b59de63da47838963120126c632f889f135f0fd45a949938ba23c0a4c3c7390d5e1bfa4c2ca23145a0f6a4c0cadf16ad230643d87b68f230fc45b3426d95d209b234fc69f1bb23732378cb5715c21472367c9f3129627b2110c2210f211b362a18adf123104ee5ab873f0e761bc439c839b047a29cc09d467f8cfe1b3a18ac3150d9d0b8618a86cc857f0afc17042ab8556367a3e6c0bd1b411b3e46086ce883723047ac42ed88363bfc78a42e785ce1f341768e9292d70b9c74748c985ce3a3220dc41b11910bee78c82fa89d7)))) (q (q (ReplayFast.packedGroup 6 0x2d4c54381b109160acc054814f045906c615781b1045928a60c08a2897a323942274bcf86c22f362ac864097970bfc1cb4969909625a25e4cb4f09c60594127496996ae25a41b08bc78d5e185a451cb4f09c6228a5e2c1e9169d24766df891d164d0a3e242828e881312042044b078b22178459f49c5969a2c1c068c0c901a20d9a3aecb4d0236271238cca8b0c990fb636e82d48753127c44a880f05a90cee05087191576265a01bc037084a2d6201bc3ed067617dc4fb894b1646207c24f82d50c9a1b7401b84ad158e2abc1418b4f178a121c2fb881f05e61d743378b57075218ea5e2cb4d082a017c5af80010ac6131a5afcb4d0326063411b85ed16bd0ea642585a286770cec2128b5886770bcc24f82d50c9a2874243833b07da207c24f82d50dba2874552864d090e0604179866f169e2d5c56f816d07510cee5a68aa308060cec5a9855b09c9181e20a860682db2d5c0b4816d0d5e24b430b4bc38f6e246c1b0480f831a08da1d4c1e905e6250c1b087b70752203c5ac43ed87da10945ac43ed87da2d4c24f82d50c9a063450e8b4f03d20fcc24f8b590b46270c2718165101e03740588b450f3a0f8c209840f0a712efe02e873687db2d3c1f6842516b10fb624f83ed143a0b521f6cb57150e127c16a864d03020d0c0f48b590b46270c40780d501b602c42658bbf07d92f0639183a4977f122c181848e977b1d8c40c8bbb8cca2fd430f4bb98bee19925dbcdeb05952e164648b848aa317cc2a84bb58cea03aa4b3c2c912cd126e24d8b5a8abf306c2af4bb39d6e1b0a5d8c5c11d01259e2c88b3e8c6f259c31b48e390fa238a5d7ce950b822c325d5cbf70c3d2df61f98aa291ef054421f47e38fc623da491c31f16f91d2e1b0874b07491f8e43b87b685c71f8c49142c585c60b124cdc99d182a266a21bcb23086d2e365c68b50975307ac3b184ba974b1c541c54ba183d2111a096c12d1a212e7e579827c973b15d40cd4b9b907e1b8c3be807d13952e662b98998961708cc238427d8b622c2a0dfc1bf04fa227a29fc1550a7d10de302843685f73c0c17d4935817624d2564c83f15912e5e4b58ea0972b07a4219852b06ca2d9205ac20101691ec64d587b097270ed43e3856d0fdd1f4e3be87d2884334442108d0e972316bc4d589828f97060c3e549318ada24c43f742f184020ec216bc2d705e12e3e2bb883c91db2d443b1881b0d95076e7408b53167627447548eab03b6171a3a2c5a90a4105ce0b9823c8e871d0c3a28b688aa3282c2a888ec896f1ea45e784b6897b2f3c25e420f841e0e925c6c0f919f62e2e40d8696971303e42c14b859d422e0e75b8ac497033b9c3434b7f870a2df61f58aa296f70a0c1274b7986ca0b0a25bc385096d080e7aa8f651ef6163c10182d716f20bc24ffcb3b13a227fc2e387d914a92de652b85131eee3d3c3474b779cfe2dca5bacef51e0d2dce2cd85c1167504be7ba812e953f2d3c27181e91232087412b44ff8c162db227ecdb709fa295454f84fe96e30fbc2eb4ab384022aca331cbe90cc52dbe4d5899e86f31364264811486e7271c1bc8372967b2d3c2f6816304ad2c5e010809d01452ace5a782cf06b1134612b8253014213423a3c16902a223da37acf7111d63dca35acd910e8e364a0bcc38f104904ee37a817902750b9e35a82e685230a4417346b98d6a1ae2269c2910d710b8e26982e285af134c16b46c395661b0a588cab31dc12b165598ede85570aac56240bd817a2b12165ce0705952af66ce8abc9467145c519435b890e0d6a552c27115491f863f08b50955b079459e490392062d524dfcb1116a11fde3fb8b548de7250437944db89b62d7213bc5f704ed25364df8b5c8cd319a45ad4511890a2d4c243851109c91226008894c84df1224137476f816e2c5a36bcaad16a9193e36b864e8ce322b43b745b58ce22d32030c57700c1053e1fd814e8553224415442b78b6a0ada48bcb4d145615d448b8a0703360ed25b6c9f307552dae5a68157113501565a6811d00a92d9604380b496c7016c1b24b619e0e3b9c7794b5f813e0432045c08b0a5924a6507892889ff13fc15b4aa187e628f20bfc17f154108be4e3822e8b2f37ac2cb437386e6113a5a5cee71ddd14fe5a6815b0a7d164e76e8ee71ddd0c46188807a806300c42c943f587ea100429245b585b6009c2da4ac98ade1caa4e8ceb515911f862f48b108bb7188432f412b9a2204ac68745058fc227440cd412f8406144c26985db05c61414162412d9a1e04b40974b4995ca2d72325c6730c951f363e682b6924f0b3c086437788363da20edc92706ee0adc0ed87cd966616d2323cea91d5627fc3e646438c8e190a103cac90d1a081a5a3ce9d16752d165a782bb05712d0e70282ca96833dc45088f7284df0fc413741cd839a246259fcd9b15792cf60a588a696773acc56442bf9bd60afa1b9c373138d2ce60fa81f7046d2cde76d8eee857f3a7470082bf1d1109465d8825086373adc3628ab30a123b7c3688ef3063508be1178b9d04612cd60188dc0966700c42ca4a578bb61412341ca570d052cc62e388370d052cbe7458e9c95272a4c1294b2d9dde2b2e7598ac91db5240e56f8aca83b736446c981db04921d1a18dc90306352cae777893296532b7c56a4b279c020afa1b6c0311b823752097c12f16cd0ac65a9879106da) (q (ReplayFast.packedGroup 6 0x9fc30b407b82ca1374275807b0c9a0284240847d15c504ce24f8719051e00dc5ae8adf16b205944a1850f11e6184c30a84dd0c9a0ea43bd8539010e1c3412e82ad103e04cc47d42458a9625a2107c03716ba2d5c56f805d07e602b47408b4f1ec2250c2e882f3093e2c8c51f846f14521c647878a3d031a083c3ce80b101720bbc2878be30b7a3b443138a2d10020a3440c86b30c2e1f0c425420f806e2d74591849f00ba11bc0c6825b0c9a11f42408b570e3228a456f8b4f01be2efc1f9894305e60c841ec83db017228b420983a9054a01c40368069060a207c26b816d041e1acc30b86f10f862ac4400824509cd083e5ac89c7041e1374040428d9bee127c5148d6d050e02f40058cf901f22c1c6e2869f09a62d5c38c8f4f1dce3eac6db8dbf1bb6170c5a188c9051a2f4c6e6428d9ee6218c525881f0f8509160f9892c841f135410740ad80ba2d3c19a828d169a1c54053cb4d059e017c5ac8165093e02ec20a810f138a0d9c04f80b1101e08dc0e48429015a029c47882450289034650480d085a3117c22c8b66854f2d740f5853b0c2602c4287428d80ba00dc5ae8bbf067e2d3c5ac816512860bcc24f835d051a10ac05f8429046e1e745ab832107b22b7c543806d00e2246c28e881f0d520a9c5438b5d15be250c51f8b19163e28a431387e715ee093c104828309f6116c461870700f90a9e2ff824f05062f82146c05d068615145ac41b18c0a288c0d84209934a0d842ac83ce83c32844064c0c9089106c602586ce830f24bc5968f028233224428740df81aa03245f1405d96a601742ad8a0b169e00dc179849f023202fc06f8b4d00be0b3c20a8b5f03c2139208ccb531416156c179849f1626139206fc42b16a6282c5ae850316a6156c5058b5715be2a1c473891b0c82082429e40d196322b74317405d969e01741818037093e0a345ab405d969e00dc5ae8943093e0fdc5a7803716ba250c179849f00ba017c16787bb147a105405d80d101720e7c17e82ff072e0e5404f8119068e092c153405d969e00dc0c380df017e10ac67c80f916a62d744a182f316ae0b4456f8a8703d6185448d87e716b20594214879d0362017417b85bd0bce28cc17f899113120d841cb8559072a19040368b7b0f690fde5a6805f059e1eec20a80d1021e02e41cf82fd013e2f2a181c03716ba2c8c4a1842b16a627cc1798b5715be18243bc877b0f490a361798b5313e62c4c1468b5d1646250c56f8b5902ca0b5418187790ef6131c025870d0eb617fc447428d96a622c4146435d96ba2c8c4a1860514461b3c45888af098e0fdc215835c87ef127c16a830316ad0d764c0860886072d744a18adf0c12184c386850f048602c440742a796a628345ae894316ae2b7c54385d50fee0ed45e7425b881e286c2de80b90f39037e24f8b13030e2d3c01b8b5d05aa19340c0818d04b607ac3b1877b06ba143c3f380b101922d641d482a702ca021c18383031006054c24780db01be122a1aec03716ba2d5c56f8b5312861854338870c84b7207c5dd420f96ce271c1568230830f2d3c01b8b5d147e0b4401b8b4f19f203e42cc80bd1cfe127c16a8df7030206346b68b071b8a096c516803716ba127c0c3835f0a1d061e5ae8a3f16ae2b7c16a818116a62c4c58f8b1912860bcc40086271482290c03e8723103e282c2ad820f16ae2d4c40f8a0b0ab605b444c86410a02061a107c8990c82083c0c8425b8b7a02e41cf879d07b6373444b8b4311922d7432680e11da237dc73f8599017a002c16a81811ada2c1c6e2869f09a62d4c5898b1f163228fc78789430ba23b9c7d58b571e9e0bdc12d8adf0baa175c1818ab116b23d844b7848f0d66122c2bc8bd285a302fc2158cf901f22d4c5ae894305e62d5c56f8a8716b2189c48d816508521f9c3ce81b105ee017417f85bd0bce28cc1cb839500da26444c4836100e2093c2ac828317a906c61cf87c480bb104c73f8b5708560bcc5a98a8716ba2b7c28e86b31bee009c6e68599017a36dc6e18dd91bde2d0c464800b0d42134c05f8b5908521e7450d83fb02ca239c7b08f4f1f023c3c4a185d11dce3eac24f8ed105ee0c1c17f830302a60e5c24782d11da2104c73f8df7004e37342cc80bd1b6e370c6ec8def1686232400586a109a62d64214879d143605947b08f4f1e1e3b9c7d5849f08d606c43ce816516a62d5c543845f01b60d7424f8483035614a439281c900ba2d121aec48b07ee0f641ca8071010e037a0d8cf71089216241ae8b27149e2c1c6b68483055e11fc38e89c7046e14ec0d842d188e6064c0c0853b1ada2d145838a4f164e162448382b310ba2d040018bc28363021c11a40df81be06c202ec05d0a75002627482d10011096e0708b5d12862d5c17b8adf0baa0c0c313848f1482290c245807d04b62f025f1cb5902ca11325e5cbcb07292f8640f85e9095924ee49d8640975724fc3d8475997561d625efc79d07e60f8a5eec17d06c12f6e3a081c89627121c326466387ba0d84331432d865a2c4a407c193101d2f667c0858e97af113c1db417d8aaa13040be8898879f0f3c37d408381063dc20fbc1f700fd0c5e15282ff062d1e965a9804b0f492f563da864080eb023403a4bd39f020b542c4818117a62c9a01bc037084a2d6201bc037093e2d3c0f482d5143a0ec45ac4bd3949e35b458341b196ae) (ReplayFast.packedGroup 6 0x189c386854f01aa13044d3804082eb04145ae8b23181a00dc0ba81b9020a2d74591849f07da1eec5a6881f107e12b20bac42b0b7a28b43dd8b4d16ba250c5ab8adf0c4e2d6421489650f3a0f641f983f90c8a2d4c4c88a8710fa246c1b0855904f619040ba80be837304145ae8b230f7617a45a6417b96a621f456f863702f6154c386891a820b04142128b588273276c3804137969e0b3c5af413193520822082c105093e0b5450e8b23006e2d3c07f8b58820b04145a68415093e04c4218843316ae17b430383db143a0d9446687bf0aba2b4409b834508e504de5ab8b5310fa1392098c131071e0e441d44135940a13d2098c13116b104ce243864c826304145a6841507ae032c01b817907510416082842516b104162f4881f020a2b0455a8c0d006e127c1f682d508b628741418b4f16b204c40bc84e302ca28b41d4806f07ad04c65a78b59138605e444883a9132e08040508bc8820b04142128b58821f2efc1c540d58bd2207c0e380d482170c3411d40dd85020e841f983d9018216f4209840f08122efc24f864d05aa0ea423e818d05d20c2406e80a1169e07a426d89c70a721c9412c83b7055a06e416e8135026208ea082c49f020a287416a410585022d3c2718b5881ff1224178880e81e314e41a940dd8b7a0e2c51683110f39035640f8af081932d743b18b23077101d62278075047502fe2ec8bf50ac102b6505855b09c9029e40f80a680d72d5c54386a91486102a01bc6d9006d01965ac816511e101765a682cf00be127c20a85ed16be0a5c03b8065039101063298651133900de020805d169e00dc5ae8943093e2d5c56f8b5902ca01ac01b8b5d006501ae5a682cf015a10ac05f84290c2a18242ff81eb00d6210c127844f013e041440785ed004902b624f803716ae037c5a682cf00be2d640b28b5d15be207c4a182f3082a01ec28787e70162200c5af81c90e8202b40f58ab71086093c473826104ca113c0508a7b11d6072c0018361172216bc44c862b0bc502b65ae8adf0c12290c52080a7917e199203dcb5d15be207c24f86150c26217c5218a41117e131c166854f0e222262035c0d501910106020805d169e00dc5ae8c0d12862d5c56f8b5902ca01ac21584290c4e1f9c03d81e7014e003401b8b5d16ae2b7c4a18c0d0c4e2bdc3f38b5902ca2c7c58c8b23103e0bcc2f4866f00fe01bc19087b71786269453f8b690e45029e04d8b4c80f702fc606881f093e0414407847306821efc5a6869680d700dc5ae8b5716b200240b28adf093e28a440f894305e611bc44a864d0e32120423e816d00d6207c17980b905de2a945ee87b680d70ea429d807b1646207c4a182f30bd219bc5f0836105061edc1cf8295053e271c035825881370b3c1ab407f85062f8203dcb4d00be0b3c20a8b5e80832d6402e8b4f093e2efc0538b4f16b201745df83f302ca00dc5ae894305e6127c03d842b017e10a45ab82370f3a01043b189770d821acc59187e70de20f64466806d00e2070c1274041806e2d744a1807b08563b9c2e88b4f00ba3d845ac8165015a0fcc5df800908522d5c7a780bf046e1e7456f853b1bee03742ff8b4505e6239c24f807f00da0204127826300820a0c29c881f01e2286a03fcb4f1bee02b401b8b5d128601ec2158ee70ba201747b08b5902ca0fcc5df800908522d5c7a780bf046e1e7456f853b01ba127c2ff8b4505e6239c5ef807f081e026c07f835f0891029e5a680a700be0b3c20a8333021e027c3268105817e25e207fc45f08c6284429c88e481e31814256404184c2097c291804103c2113a06ecdb70d3a009c7408fab16ba127c5918a3f06423c3c51e83d914363e0451486271da233e40368d6d0fce03e406e8081050e3734583826104be098c05e86a11b8a225c527831d0a72134c5a18b27069a23242c48041168101ee01b8b5d041e01ec5de40dd85762b3203dc24516ae083c03d827101820ea401b8b5d15be01745a7894305e6127c00080b10172143c5f185bd0c2619343bc877b098e0ccc52c83670a96015c4f08a9d021501ee24f803716ba250c5a7805d177e083c5ab8adf054e091406f8b5900120fcc1f180b9073e0a9417f8397072a004c121808700da127c5a780df054a0c1426b830702a600dc5ae83db0c0a288c5ab871900ba0a3c0568b5902ca0bcc099889100f603c407f84d5020a0204127825f0506053c15a407b96ba2d5c56f8b5902ca127c03d8803168a020406e825a8267127c06f8b5902ca04cc1b5846f06ce015c0e08a3882171abc4fc4105821603fc078810516ba2b7c4a1849f09d617fc189870d0c9a26b42b888a1026204e409b823b05062f5a12dc26104be2f42122c49f006e2d744a18b4f00ba2efc1078b5715be0a9c5ac816505e628b420a840f082609141e980c10e323c3c12d8891016201ec4078803168a0374418425b969e00dc5ae8b5715be02b47408f6100ba250c2e8849f0a1e185440083a905de3b441464245969e104c207849f006e2d744a1805d177e083c5ab8adf054e0fcc516803716ba2d5c56f849f169e2d640b2805d05e61c6412d8b570e322d7456f8b5902ca250c1798001016202e42878be311e60f64309880109ba181432687790ef6131c29c82bb04ba0964050899d14b209142b1425b8266224403d8803168a151406ec48108fa14e416889c701ba))) (q (q (ReplayFast.packedGroup 6 0x1da45a8428d8b420a3226acb5b05aa2e9c32644c196ee2d4a249c81f077102a65428adb0151123e5ad860916b210ac24943a183d60e8455d84ba8913203c276446b849600d21d9c6af051501d603a8b54875f202c14e42098fce233c611862281a708245ae40a9905a18ba03ac4cd03d22d5404983af076602a4069807488b3297c5a8444d8d6e1a943e9444796b211445d1844c88730a0c167885b1699107e2718ba088273bf408987b8881f0edc49640f581ea03aa1fec6a710c90fe65aa84cd070a0eba1fbcb4f03d22d121f1c2cd180a0b021e9c1eb0ec614cc5a743cf903e1b643ee43b98db2261a1dbcb570d662b8410243a994722d3a1cbc70d16b90e565ad83e5084e08da1bec76315c2189a1bcc3e5054d0bfe56f82fe816b25cc11b4089811202d21baca870ed90dce3598ae10c910dae48d841f0c750da62a184cd0c490d9e5458b5686bf2d6c243847086bb178459f4359892212540ab4357936626ec5b443558ba23b4a175c2eb06150d4e5a887630d310d3e5aa8b5313e62d5c56f8a8714da1fdc0bd4345943e10e21a1cf05125d0a8e4fb82a284bf097c130837306ea0df411d404396a6121400c801b00850d06570870d15a90cfe3b182390e1a1aac3e9433b96a21df42db4335906621041d24333874a1dda193c49910bd0c4e157844f00ea053421e431191561b3a184c82f03d61992182ca0d135d0c0e21484270f390bfe5ae8b231296182217ec6d910190bde2ad8a870e050bc61f78934833f282c5c841998332067c44f42d190aa1bca15dcb5b084e1e3a15aca2b0b7e268a158cb4d013e249a153c7bf046d0a5e50583fc852b17f4333428f9cfe2eba146c5bb0c0504e627a86d90272276c4f441398db213d409c410d81421974086427b916623a212dc271095909662ac8898841f08cc242847a80f72d7456f807a839722ac5b640d58ce208e203dc70d0c11017649f8a688083207c5dc4037816e1952004cb57039603541078b4d082a017c5ae8adf0082127c4a18b59169e05941678009085610a421386090bfe07ac3cc84e100ba0c74186836680132d7456f89430082207c01b80091482290c45f86d90bf22adc03d4009969a2d3c1678b590012059402f881f16ba127c30486150bfe07ac421850f019a1e645a2824f09c2098c18781c7013e017418e8259101e1c5c0e483fb0db21d0438042598aba156c1a7835107ce14e2122ca4d14a21be2107c0d516ba00ca105c327049d0826263860883c31454362410f943e29644f640dd950a24a206ac0d5169e2d3416781e9093e2d642128165077a0d6418783a881ab2d5c0e580dd169e07a401b849f16b2109436c816500120b1c27186cd0e320a3c1de8b45088e23041aa80d50aba156c1a78351090211f41f382b1138e0de403f88a281bb03745a681cb0e2a043c0d5c013002e0782087c3f306ca24d206ec0dd084a2d6207fc249063a0d4206ec49f07da072c1f9803701ba221c5df804116b205e459c81ab021e1814511820901fe2d62104cb59169e0ef42718891061a113c451833b010103fe01b849f05aa287407f8b4e84030c341b48366821f00dc0e58b5902f2043c00983a883572efc0bc8b39058e2d3a06ec0dd084a2d6206ec1cb01ba2d64100804113e6181451181ab116227b2100c03716b205e408780130751043e3ce810e81bb072c5df83f3006e0e4c4a1893f07b2030429580dc83c310cc1d441cb96ae2d4c543887d1416156c27241c78302072c0e441c18c0208da0d5c03702f2127c49f89f30082181451189ed05aa0ea44578bc5143a090c11c806b05862d3a068c82101a105f63ce83d882eb206435986fe82db16c43c64137927e2b9c4d48a6c820b201456c886280df1594102892c80832d640828b5d00822c8c0378429018e2d5c56f881f12be127c5a7816500662d3402f84150bda0b3c568851716be072446088cd08e61b640d581c080df04145ae8b5715be2d64037881f0082257c606849f07da04cc44a82d50f1e063418f88c1026e1e3c44a849f07da2d7456f895f17c21c3c06a82830a9e2d3c38681650c4e143c27580c3075214ec0b64137969a017c20a81370c4e290c52088bf02fa05d42a7870d0af616ec4c3823c83831d1c5758987047905d60e386f906c229443db4137969a143c061813682db01b4127406f820a2d74020895f164601bc0b68b4d082a02ec51e851707e62d4c1fc842b16ae2b7c543887d0c8a1fdc473891b041608f41da8bcc82db04145ae803281c31dc4496406f820a2d7424f82d50302010409983ed12be2c8c6068b1f163203845a68415017628f40378aa707e62d4c5ab864510fa26a44d2816d102e276c0ba8a6f178d05b64d48b5710fa05b2037cb4d147a0fcc5a980bb082a127c1f68b5d12be2d5c037840b15be21f440b86af02e905b60b6820883731cf437e417596a6179c51983a506c2156449d40e1820a2d7424f83ed0bd2207c41f84ac80df127c16a818116a62d745ab840b15be21f435786270262143c1af8a32808301040828b5d16462d645ae8429006e25943038b4d006501065ab8175020a2d746068adf103e2a9424f83ed08b60a0c16a818d030222540998b23006e2d6441283a90c0e090c5a68b4f0a760b1c0208b59169e0594004849f0c9a2c8c275884300de23c42f283d901b6103c07089c68083) (ReplayFast.packedGroup 6 0x1094326497f8db22e323f0c19b02e51e5e36c880b0eed0eae45583aa86bb25e45ae879704e217dc2f48b4d19f603e43f0824706ba2e945ad435d8b3202f46fb8d7f1b0e0d723f0c7970bee25e45ae85e9169a17cc23b8e810fc225e44d78b5c8fc32dfc36b8b568f2f37dc23b8e810f2e1f8467d80f90b3202f44bbc97712fd1e5e40d87e119f603e42cc8b07112a1b642fc8d6d059a1d843af87270e522d344dd8a2d017617242ad804b0f2e127c1a249bb893e105c446876c935f0e4c48a8b7c8fc31b643f0475b90321d6a4bccb510ec61b645c68599017a37dc4bc8599160e26bc44a497992ee37141488b4302350d764bc835d12fd26be4d78d6c93672c1c6b6850b16b126be2858b58911f1a7c447497f852225fc5a149a396860a42447c88f052125fe6e2889688ef25fc05e82ab050e16646bf8d6d01f233ec0198b5d16b6060423b8b5893272d3c6e680270d41260607c859892ff37dc269897882372d3c6e680270fc5023e08d808f01d525e66e68b4f0016009c35049778016371434f497389361264395496f8dc616e2147c28f16a5022e1c3808a85632d3420a82b088e712142394969945a277c2e4c3f307b507d604984cd03ea2382158cb4d00be0ac2092c125025617242c5494f8d12264a4a6cadf16ad24ee2668b5510ea2d5a026cb4d04760d1c0268110925b2d443be851892530bcc43e82f48a172d6c24c850a924f18143f646f9808e011437c48cf919e2d7230fc61f17ee116a31bced30d1218da48dcb4d0ade20fc36f47d5874a1f541b0490991562e4a103c2071675177637385dc91ff257c5ae48fb8026003418f829e91e313342e3c4250989128659d89d114d6171a20ec3f312690a2620e84a1051123964f78b588fd32d544a187e891c72d6418789c28aa7201401a4123827e048c54385530c491a166888d0f024a1a1441b426584ca2d3a46ccb5b16ba07a41d88b5889772d740f484bb084a2d6a467c425097514be5a784e30a5d2336049803f823a00fc075466b8aea19aa37ecb5512062b7c37e420b89d6082a461c3f3147922c608d89ce8dfb1bf429048a796a6011424283f30b9d22865a884c7067511ce1198472912b35fc2f08830911f225c5a14889864606bc405487986ce151215ac9ab056921be49f895916aa133425f471b8e360b0a432c491092a2d9a2cacacf0b2912c621584eb09620e3242fca3b16b5217654b8b5688d711ac20946bd8a9e22621abc3571df505f61f7817c8d771aec35e8a6b1d41195e32b8b4c8b070b242c1466b945619aa23bcb5b090a11da425cb5b090a11d218dc8c90d7e3a8428a831a908707a45a7483983d22d3a0ddc1bb107120c66c38b3e905b0fcc0be482b928617fa226c13d0282051c3bc844c904b23645a8482389361da213dc60b0c1a09ec378482189d6257c259894c810302045494813812e23fa406c49b09321b643974437915610da3f9c2bd16d51fb65a8883f08091fae5aa893f09f51f9e50f888d132d1d562cd87548cf3222443786788fc737646f747d394de29d45b447c5900a1a923ddce950b822d1a3aac75513fd1ee64fe89f716a61c7c5aa449f96b6127c28547b596b6125c16a43fb87f6052c37c46f78ab61bda3d5c5d10fd512ee5ae84e309751e965bc8b5c8f0b1abc17b47778d661c0a135cb5d1646255413546df8f562d321abc3571df90ff636f83fc8d2f156c37c445d884a1a5a22bc819104d055e484845708ba055a0b9ca0702e50b8e5a6883f0c0a0b8a0ecc1d903da1e323b6c23910aa148a3b4c6dd05a906160cd8455030a08f23adc6b30c491d565358b3a84d71d545ac426984d609a23a3cb510db216da392c81f0cc91c5e5a88b2303d61b642db470f91660d1237fc189102502b60568b528dfb0bcc17a46f38ab6209a134c7d9169e000c134823a8de308e444686788d6f07ac3b182c28d4b00d400184128bd7289445585ea8d331c345474697890a213a03dcb5d129e01ea337cb5d128601ea331c87909c919765ae894b00f50eb648f87ec84eb09d41d64655945613ba329c0a104a5194642a87f28c93210c4cb425184a2093a31dc92f0c6f2e0478244bd96ba12f425f462f9416156c54388e28c4b1dc437c400f8022003c2bb857514ba204a301ca0b15da2a0c411862e88ef2d6c24c842508ed17f60048b5a8bcb2d6c21482d48bc7287427642f1870a0bc22ebc2cf00be0722104c4e30411045e08b8b5c89d713ac5ac45c3915a1e122ddc9b105e60d2a2d0c027169d16262128b5885570aac6c880bd050e35b45d68d9289172d4c415848a86670ccc5aa417b82f62d5a104c20916b915e65aa8a0b0fc515c63318b548ac32a7c5ae44ff928a13fa20fc425083d02be5ac8b4f02ba095c0578802854f203c1534105820a2d52053c0a716a1152e5cd8b4c86e70dcc5ab4327864e2d6a0d5c1ab16b514ce5de8b50808301045a841cb927e072a294cbe116a1148e3728b988a332e2c5a8450b94522d6a25bc4b716b909f613e8b548a072e7c5aa416b82d61d1a252ca6d16a910be24d84a483ff10bc0ff88a689772d7428584ba8a032d743128c1f0c110f8e1f18b50871b14645ae4089871a0222086c2830219034654680d0826f04dc5aa40bf817e2d3206ec82d01b913a65dd8b50885b079c5b24179885a05e2273c94512fd104e2098efa89af)) (q (ReplayFast.packedGroup 6 0x59c0664add9d121eec76d4ab3969e0594559447586ce11d23d0c15108d518b667d82651475103e20787a08a9b1534316449f80a6127a562cb3b158a081a4c9c00b13252b6e73f8b531d2a17045c248459d121eea40ecb1b10390ff65ab86b315c2206c543812307fa211256ccac116761a1415b4acf99f609e247ec96b11fa26ba345cd110d16343a566c083142e2da23ecce95047a1f643ed8a55159914de67d8536959b2bfc5864ac599f62b124fdce95172e27ea564c55d03bd2b16342853695833a2c74e8206957b2ec434042659bc609946f0415580460084492415182a205543234ab78032006c4924aa7950e102a4a2cb5506c2251227bcb5b16ba2b843b18b2309ee182424e8a4311d127ee5c18bb112a1166e73f84c10b3626ba40ec9fb10391ef64b18fad0f7909b61d2826c954b2c8c2994a9f893206040e4447b8932109423d49458b56251444f447b830211ea3aaca550ea92a6e2508eda839f361c0e74a978ec62d7226ccdcd09b22d3a18dc26713462d0c18d4a938d0a2cea547cb3506b92a365ae84250f492a2e2ae88a4950709e43428b8285632d342f682b1046d29ee73f895094eb3b4c5c14a6d802e248a457cb3b135d049e2fb88ae80e7049c03948af964622ba534c2710cc909a61c0826886af0d5c01a44ef972e13ba4a8ce8912a1295e2f08b3489b32cd426c4031966a00c24f4c59b09410d5e3a8835692a325fc4a849b996b625ec19349b392fe26e21e0cb5b084a0f02497c6b30cb5144e35982f6839b295c7c08512835f07345ae416d96aa06bc0b6491d969e006458b4873915221ca482c57b0b5226444c148af92aa28e232bc83f0cad161609e813f0b091a0e4a18ad48b971cf42e5426984d21a0a3e6cb4f1b9a009c3e6478193d23d4a328c77f0f021baa31bcb890a8f20fc67d44ef970621644d944df804e247226ccdd50797009c50a410d9b6e27fa03bc637125d00b626f84d916cd00ae5a886dd16ba2c8c0208b5116ba2c8c36e8a6907fe00b40158029048207ac263877b0ef22d5c1e584ef16a629045ac88b312c22d345a88b230bee28bc20a8283021a01dc3f38a1f0ca213ac4f682f3102a0c7448244ef915e21ca1e5cb5116ba09045ab84c7116621cc5a88b5d16461b7453483ff04821dec5ab84c70ef207ac016802b005222cc5ae8a4112c22d4459185f7145e21044198547145a0f2c4f68a01111a194427782f306a21e8c57b8a6c8a8f0a0c5a988b312c22d3408680770fce2d644468a1f0ca213ac27789ed05e62054376854706a1096654389871016096411e4a6d95ae0e32534c81f16a126fe5a88605137d026e04d8b4e94bf0a0c12a404d969a02dc0264a5d938e2c5234cc69916b929461ea8f0e92ef3a244bb452f814214ba527c18910c128fe50c886085fb206417e4a3b8b062ccc52a8e95161a1a1416f451996a21d8c28c4a3993fa0eaa519ce8b0b35253e55a8abb09d118de4a786368ea7136426485c689471d4c5ae42018946017c20a820090e721cc38343a9969e2c041d447e1969a15d43f086569453282c4814405880a2d4250bcf7114ee3dca23dc48508f5249650b8924943b2ecc47e86c2943703044654a118bc22e2459949b99e0e3bcc4a8cb83136623f65358e9c91eb2d3420a80548c93113c1d480a10c911d165aa89510e891a5e41f8b508cb72a1c34b41418282050c3bd80a687f723f447a865a85930b2459f8abd1372160a0a2c3fb0289283652a85e1166527fe0188a1512de27e6013897893d324bc3528f02839f2cfc0e780f8909b109c187884c93bf2d6424b844693a316fc5b749cf81f200cc67d474b96aa2bcc3304405903e10123a1c9a90e861d2a4e2c6e51591161645f881f0b09177e2ef880a84cf1d6444b409d857a099c04e825491e3138c0f488f08de720a437949c38b062cca484ca1f121125e66e58b3291c72d6c2428b0a893f12640e3435d969e37340138dd5176d0b4627584e306f906ae1688238811302244bc8b5d06ba35fc0d589ef16b106ae6fb8d6d0bc20a1c41889a281132d3c5ad897916ba0d7424f8d6d138603e467c87150bfa2d540d58089046e14ac47140f981f22cfc55e89b91711270e1ae849f1ada0a1c6fb89a29377260444a455f8abe2d524b3cd6d0bc2259a2afc87d15e6157c36b488f8d3a223a4d1c5910eb21a7c44b89a293673ae456249af9d722c42361ceb90d8525ae75b8b108d7725ac35d497f92d63a8a464c8c90d7525de4648ea2859737b4165496f9bda2c9a155c2ab1b8521be1558dc480170aac00540bd817a370a3acc0bd1b89164605e800a85930b242c845998592166207cc0f90b211c6e243849b0c9919e633c823883632c8c0d84195832a1d62239c47316b51bc638d8b5c837b21bc5ae41bb837a06ea328ca590de1051e0a3865092a72a6c5a844ff915613fa493c96f16a123464938b508fcf254c3f342ff85fe2d7240ecaef103901ee0a1807a86fb0df45ae459f928a167a045c0cb01151136521844c8cab033c0124523915a148a1aecb5916b60d746fb897916ba10944bb80bd05560a1c6bf8a611ad90d764bc8b5d12fe0d744bc84771d021954468497f99f603e42cc8b07112a35b45ad8a61084a2d62468c5991366225232acb5d12fe2d642ba8a2b10361d843af87f510aa1db44468655082e2d6c468849b114a) (ReplayFast.packedGroup 6 0x1bee2cc8894893b2d744b0849c89df21bc44b42c59eca0b147bd84ee82fb28ac0be46578d8e3b6c32b46e995fe1f5c32346d39dde2dd417d82e10a251a3e1f6868e8d9324cc2c7c2f906ee080e36a8202825f296c7bc858f0d8e24cc2848f5308363d9409746b78bc220c2358c9bd0de91a7e77381d50fa2258c18a8edb0d3d168e5ac816509c6168c0668a808d5727ec3e843c792d60f1c47e46a1976628741e3c5c1078d1a7e7a785d99dce3d84777848112c6296c36a869b0bb11a7634382ec8d373d845ac8f791ef63dc47b988051eca118c3c046959da60d0c3438a0d051d1a4e5a680bb11e901be0378b568b230fb42c8468f89de0b12339c6c70caf2dd429e45d9875a17620a8ceef02a22b2a30fc6c50fa214243de45d98bb20b5a287c6d50a1d13de1f684f68bb3163c1bf44899ea612222dace950d7e2ec446445ab96a639fc56e4591858a3de4277453d8a12258c289c6d114b6143e1f68f7909ef0b5c277c58f076d0bb678182ec89d31a3c7bb441b88361b4a26ec41b1ed5123e48086d2891324047b544819dea3c22230cef30d9111267798f08888f164435044178d3a1a821fec5910d3d002e005869e87db3eac37443bd9f561a521dbcfab0d250eb67d686e8872b3eb434a437f9f5a1a4a1b9cb2316b905160f2814486af20643cb431b934a1d0a16cc48916b50b460098a1a856b13dc5a7429986fe2d5a136c0f914ad09ae414851284d3195c5a6425194522d52106ca2f16a105060a08b50837b25540de41478bc62d6a0a1c143028d07c61c1871e83df187c5a841ed84a22d3a04ec09d169d07664268b58827f21845ad407b827e01ea0eac4ef13f506de3a086fa832b1044029811080df01bc5ad41238a2a1b1a070c46114f2214413440c982a22cea05fc0350e9e0d5a059cb531cfe2112037c123169a15d403780b3017e2d74215844700de02cc05f8b5d0ec62d64214842715e6250c258842b0192048c5a68a2b09ce2d3c5a9850b10321acc0db80e1105a2d640b2849910be203c03680710386093a070c69b12fa03841b9417d875a1f1a05fc06f084a2d62059cb5500de048c5a68b59084a10a4181850d16ba09ac05988cb177e1f240f78b52816701bc5ac842516ba10ac5aa850d15c2140458c8b1f04d60c0c2148427169e059424c8123169a28ac0f681810a162d4c0be88cb10be0e24120804f0e3a0b441c6857715ee07c40ca88a903b21aac05980bf16a62b8458f8b19169a28ac2bb8af703e202cc28e820d117617a457b8577169a28ac5a685b50ce62da413685d8817f04644488995089202fc53881d483b32d3411c807d0b8a20fc2fd419595ee2d345158ae1032a07644458995016602fc358853c84db264412641f18b6a11020f6c123169a01bc5ac842516ba07bc5aa806f16b210945ae86b302462d34515842b0a1a2b842808b19163e09ac1818429084e2d3c0b2849907de2d4c190882d0482064c01d8737009e0e2442f857705a20e3428e8373076e2bdc179835103da16d43d141ed83b207c444181ed116d07be25483fc83db0b6445c41d9969a28ac0ca87ef112226541068449017e075614c8a9c80df01bc3c78b58823328ac20b406f80de1b6440c892e80df2d4c5308123169a07540048a2b1d2a3a0467c89811ada076407c82b516ba3eac24789431f022d647b08f0f09320fb42378193031a0e5418f8ed100de274408c880080df05d440c86b30f863d3c579886300de3b9c3b1881909d22c6458f8df7128617445208a43156201f44f0872306361d440f681ef04da2bfa1cac2b516a607540918b4d16ba1d8c40c848f07e60f6413887ec836f2d342d885bf0f1a06dc05f42b5969e2d6427182b50bc62ea215ac1d50d6607645a78b590932168c40c86d9077a22440918b4d0bc61f0c27181e905020b1c274894f056a2afc495437f90f629e430b41d596a607545aa8b5d0ec6048c40c8b4d16b212641f6846f154a064c0c6832104e21fb20ecc4870e5907565a78b55070a23c45ac41959456244a091c0bb072a048c0c0837f032a2d6424c850b16a6123c2f288cb0abd06560ca842516b10656091878f16b1048e1ca819503aa2d74223842b072a07545ae86b3103206540918763088e1c342d58b5909322a1c57983ed05aa27ac3e18aef03b22512223c6b3154d07560ca855f169e2d6421284e3174106561ca8af3169e2d4c38a819516ba250c5ac81650d6e07544bd84b100e2026a0eacb5301760e540ca848f15d22d3c5ac88bd09320b3c39687690e32120423e81750a1e224422389c902ae137429c81d514b9143e0ca8b5d0ec60e545a98b59093211bc38c876902ea206435987c30e5a11f424086b70176123c2e48a2d15d22d3c45e894315e60b3c4e384f7101e030c28786a30f5e16cc0ec44f7813e01c4195448f96ba250c3b18af309ee2c8c24746b7872a2d6424c8b5d12861d8c5be84f715e106565ac85e3169e2d64212849916a61c6436c817510321adc5be83c10e2206521cacb5916aa2d3c1ca837f104e022c4bd48278f1e0e565768b5515de2c041c3839516a620642ad8826872b126438a839508dd2c065aa84990a1a2bb45778af116a620642ad882695e32df4135846e95df0fbc05d8193031a0c7c1ec8b5d12aa13da576cb55169e0e144784ae7895224b22a6cb53115a0f0c1da854c95c7))))) (q (q (q (ReplayFast.packedGroup 6 0x1d241ad4007969e138c5ad8425117a07a44a1848504de1b6426a813f1242124450c8b23163e2c6455a8aa30b8e0f9c26482e510ca2e1c00380728573040c5ab85bf02062d5c5a8812d05fe3c3c5ac82b91bee3b9c345803319f50ae67738e951b6e339437d8dbf0b3202f444b835d169e009c6e68dd51afe35b42c185e11666165c5cb83fd05ce16d435081030ba21b145a8881f12862b7c7c08df7006610143e68cfb15820f1c3e88963062a1d447778edd0f2e1bdc3a78e8110f6269c6888a0b0c1e260a0eec5f716461e4a096cce50b3236dc05e86fb112e0ff46df835d05ce16d46e68dd5169e009c5ad810316a23a546bf8283107e2104601883319f62d5c56f862712863b9c2e88b59083e3b4446085150d8a04b45918b190fbe2ad47878df7142a27ec3e88963062a02d40398d6d0dee17842c186870f9a0be45608edb1dde24cc7aa84dd0cd904b60818b51180621044198b570c4e250c5a78b5b03d22d6420f8adf0d061a045a98e811ec23b9c2718283123a20fc67d8df700822d3c0f484e3102a249474a8db719ca1bec6df8dcd1baa009c50a8e891d3a2cec08185d116b6107c7688599017a225c1ae89fb0fa20ff417385b50a2a1b144a18adf1f0235fc7878963062a07743e88f0f12c636dc67286fb1b7e37346ea8b4f004e28544608ed109c62d6c21288bd03d23e046bf826f090a135409f849114322a8c2e38f4f080613240b5812d0dea1ad413c8591025d07766b685e10b0628ec76e86890d0e0d0c2c740b595be2d4c2918a0b10fa1edc3a283a5035629f422684e50aae1d32039cb4f16b61f2c0f484e3123a205421288bd04de121426a813f08f2124450c81891546171c1f384c905ca2194050809f0572266c471816708860c6c1758731016a08ec2bb833d06620774039468195ee2b7c2918a0b10fa180c22087b70e8a0e944c4898d03562a44486844d15a5189e0818b5715be2d4441f8cfb1066210467285991b6e02f437d889707fa36fc1ae82e70b6a37346ea8b4f004e3e0474a8d7f05fe3c3c77385d1128614043138b5916321f7c57b8df715fe28545cb86a10d8a1a2c6b685e10b7e160c3e68ac1078e1f444b183150ea23bbc76e86f7161a1a0443d888b134e3a04210844111ad1a2e0818db719ca1bec6df8599017a225c1ae8dcd169e009c5ad8b510f961eec5a78b5b0f96040c2e88e951b6e339437d8dbf0b3202f444b835d1b9a37540138a15172e0ff417385b50d421b147878f811afe1a2c3fd82790f9a3a2c3d183c70fa2258c18a87511dde3b6c76e8ed1051e121452789228f7716fc2e88e9519ca1bec6df8dd5142a2e5c2cc80bd112e0ff417385b50d421b144a18f0f15be3e045ad8485027e06244918ed113f61f444b183150ea23bbc76d81db141621f443985790e8a11343b6477595823b6a34ac113168119b67c082028af30d842bc462f9ea6137439b83ed05ae21ac1db40f184be03c20cfc8ab150e21f43178987033e0ed22dfcb5310fa2a1c056410396b6040c5aa8b5916ba13342118b4e8207040c5ad441b8bd220fc2df410396b2040c0198b4c82072d3c5aa808b083e009c6db8ce50df636fc6e68dd51bee28543368b51024e3a047448695164617dc50f895507d63b4c2cc80bd112e0d744fd83fd05ce16d428a8ee708c22d5c2f0881f0db217d40198103028208347c0823914b21c34420883300021dd438389ed05e628044f88acd083612143e58a130695106e1798cfb1d2a3a746bf8ce51ada0f3c37b8375158a1a1c3e88edb1dde0bec1768315083613747a78f528d2b2d44336812716a519b634a8b5883b73a5474086fb1b7e375450a8e891d3a35fc59d81db0d0a09e22dfc5bf0cda19aa316cd7f19ca37346fb8db70bc200cc31643439d2a36dc49983431df63bf40898687137a26dc41b86b50f751f1e74a8db7158217843e647bd9b6e178459985a114a91d4649987c68d2b2d5434a841f169d1a563de8b550d2a12145a787cb027e0624491803316991a563f78ee7169e009c5ab8db71b9a3e047698ce50b3202f437d8df7111e225c5a185b50a2a2b6c2308f0f1b7e375450a80b31db63bbc2408963062a1f1c7698df719ca1bec6df8dd5142a02cc76d8eef1afe1a5449987510f9209e23f7c03316991f260198cfa8f8f3d3c27b47bd96aa1ef420f8b4e8f7b2d5c5a88ee71da633942cc8db7017a1bec6fb888f112e2d0c2da85151b7e35fc6b685830bc227fc4fd846100662d3436c881f079e3c3c5aa87bd07d62a8c1cc8ed316ae35fc6728d6d0b0636dc37d8dbf1bee17844ff8599017a225c5a189fb1dce223c2da851508c23a543e68ac11db63bbc2408963062a24cc7c08f4f09ed0e6677d839906e913de7a984dd0e6e1a6c27b47bd8db217841e78df71dce36dc5a980b30ab62a1c76d8f81163a3bbc01a848105f624cc3e68315051e1a1c17c8f5509ba080a2c8c7cd0b211eee3e68b0c8f473a5474e87bb03b51e5e6bf85e114751e0600d801f16811d46095868b08d51bde2f08d6d1afe33943a78a3b0b163a043578739150e1bda2c8cac1166d0dd601a846b06ea261a20dc41b0b211d3e74a8abd05bd1d0e54a8b4c8e6f3d8436a451396b23d84483851284073d84101472392660d0c0898b310d0d1c7e2308ed30e3a14f476d87d116762adc235471d9dce118477784810a79) (q (ReplayFast.packedGroup 6 0x136413c8d110b16184433141b5969e148c5ae8873098e1b6440f855b095a0a0c5ac8457036a2b84359826b0e0a0f1419f84690f5a169c0508337065506d6003808b0f96060409f82bb036a0a9a22bc45711321c44003419f833e16fc5aa419f89922d745a8864b00663c3c13b819f01962d620cfcb5109922d7436c881f095a37dc6e68b4f1dce2d4c292855b1cfe33942cc8d6d079e115c4b38899074a00d46db826713461c447448027168607744bf88c91f0229540cf84c10b361b143e88963062a207c5a98525079e00d477385bf1da63b6c77787508197105424b80ca8c9713245ae8b4d006512ae5a686d9103e14942ba841b0ad628ac25583b5111624341e286a90e120bda2e1cb5512862b7c2bc44ab969a17a42ba8873145612ac2e285c28197145c26a80cb019e25ea324c49905d618ee0c685e48c5b14dc2848ee71cfe3a240598edb09023bbc316896300360be43e287508c5b12044b18ee71dde14dc28482f90d2a1d42313c1490751183e61186128c070e0c4b245d79dde175a086c9510bc204322ebc537090214244b18a5b0daa1a6c34745d396aa2b7c2e9450f86ee143a064ca351da63a244a880c88b1f20a4359833689ef3d3c5ab8edd09023bbc4b184f706ab24cc1aa858e8b8f0f5c28b895f0dad032674e80c88b871dc42e182388b531dc411c8855133116462f4864a8b1f1a2431d44819696120229bcee708c1149639c86af0db20bda27ec7390f0913265ab84fd09922d6a27ec5bf16a913265a7841f16b1127e00c849e840f35b467d8a93040d06de24c81650db206dc2eb43e78c922d3a1e3cab70f41032617c80c90e3d081e10385e109f90e966db8cfb068703e46df8dd5142a099219ecb23082a145a198c0bd07f90bfe59d82f991fa0b2a175c4150bda145a165c4610a7a1c743d587d083bb35fc0ee425f96a2131c020419f976628741b8885682072d44003c10316ae16fc16586d9103e2d5c1e7810316b2001c5ae8b4f03d22d6c21282c7119e138c33d85431182132c1d882eb13ee287c1e6819f02d61d3440583b91132121c5428a7f0e32157449c8495069a0bcc12f87b709a20cd440842eb99ca16646db80bd0df6225c1fe8dbf06ba0b9c2da8b59000e040c5ae8b5b169e07a44678ed10a2a17446e68dd5004e0b2c2f08d7f1ada160c599859713f61b1c2718f4f1dce3e045ab83cf084a0b1c33d854311823a547878f610d3e187c560880510c6162c20d853685972d640038b5d169e07a45ad83b10407121451f41db976e27e416541439632180a097c8c10479001e0038b4d0065001e0818b51000e1dec3bc81db12862b1c0a18ce51b6e37345a7802703e235fc0978d6d0b06080c3e38df684072d4408181db000e30343bd8779128602d45bf8ed11db6040c5a88007181a1dec3bc81db158e17444a180b51e1e3b9c777893319ca36dc6e68b4f004e07c437d8dbf0b3202f444b835d16fe3b444fd8b751d2a2e5c1fe82e70b6a1a843638963062a04bc6b6810f1d023e04316868705f23d5426e82028287043c5a9412f96ae076c5a78b5909c62d6c212810316a222f474a8ce51b6e3734013800703e21dec3bc8ac7128607ac606810f0df636fc2cc80bd112e0d7405a8b7f1da227ec2e88aaf172e0ff417385b50d4212143e5814309aa3d3c09f8491031228642258ee715461324201879102d6027437a8f61025d076e5a8800716ae0bfc6728db71b9a2d3c01381f11afe076c6b6858305d61f1c6fb42eb83b635b45a8800716ae0bac7408103181a1dec3bc8943016a3c3c2e88b4f1d2a36dc67286fb1b7e166405e889706ba373401381f1172e0ff417385b50d423e041e386c71dce1f444b1831505723bbc76e862c85ff0bac5a941db82062d440038b57181a1dec3bc8943016a2d646fb8ee7006633ec34541439bee33940a181da85d71de43bd82e590e61db215ccf610ba224cc1bb8f4f0daa1a6c347426f8db208320f8c6fb1b7e375450a8df683bb35b42f089c2828700cc67d410f8eda22340a140b58bee27dc0874007816a2d440038abf16ae290452186d9014d04be3e88f811e1e2dfc4b18ed1166e04ba05ac00716a22d5c5218a41117e02d440f86ca816b10145a888331082040c00380b516ae3d3c2e886d9079e3a546db8ce50df636fc2cc80bd112e0d745a780271b9a37546bf8d6d0b0617845998597172e0ff417385b50d423e047878ee70d8a250c2e88f611482290c56f8db71bee029c3e68b1915820f1c3e8853d1ee6218c5668a49140a2e42096cf0f124614f476886aa816b2d4400380b516ae290c52088bf080902d65ab8b5916a220fc67d8df7016a040c4a1800716ae290c5a88a41117e2d6456f883f19f60a0c5a78df708561354773868b164627dc2b182090c26197412185a90af6238c050899103da149422181f0816b2d4c0938ee70d15001e0818b51025a0ae45ab85d1169e009c6db8ce50df636fc6e68dd5000e17846bf8d6d0b062ccc2cb8599017a225c1ae85bf03ba2dfc76889fb103e3b9c3e883fd05ce16d428a86c51e1e258c18a894315be23047c08e951bee00cc3e68cfb15823d8437b8edb0d121a1c364407394161fdc12c400782062d4409682b916ae2b7c5ad8943169e2d6420f800716a6148c505887d10e61d140d5877d089a24843a68b1f163215b42ab80b509ca) (ReplayFast.packedGroup 6 0x178436c84ab19f617447688f8109823d84360826709d62d0c77388c90a2a1b140598b4f16b61514213897b0a76027c12b8a5f013102ce74a8a35019203840418863066a02cc4ec84270e35050e1e7812d825a202c3ed8134825b157c5aa85b3103605d444c836714fe15743ea840c81c333942cc826716863c3c003812d0a7a136454187d081932d3c29d823704ae027c0b38a5f053902660b3829c805f03246728599000e2d645a884c109ba0fac5518383070e15444b3875916ba1d8c40d84ab19f635b436c85551afe160c13687cf07fa37dc5a182e70bc2257c7738f0f1f023d845ab8f4f0de60f3c5208a431d0222fc4648b4f1b9a13642028e89050625fc50e8143169e001c5ad83eb15460e0c1c385510d662b84215895f005e21e4175886702c6026438685a701c21eb20a1ce951d3a050c5238f7305f22cec5608685056d050e3598b5d0536219c386828d10c6191c17f40e1866e299a064cce50b32001c5ac8b51098213741f58aa307060e1c2a889670eb22d743b1881b095633ec6b686d90aaa35fc2c1826d0f9e0ff46fb8b4305ce17844af8ee71e1e2d5c7a78ae109460df437986b316322c7c2758af71d022d3c6e684d911923a244bf8a1d019217442d986c5066e14240d4833d1d2a3a7456c8ce50b32001c5ac8b51098213741f58aa307060e1c2a889670eb22d743b1881b095633ec6b686d90aaa35fc2c1826d0f9e0ff46fb8b4305ce2d5c3798e81119228747a785e11dce3c3c7c08f6111fa0be427b808302860382064cdf719ca16640038b5916a2130426e83eb15460e0c1c3855112ce1d645ae8763103612ac67d8d6d0db215546bf858304da1f3c5a185e109b22d5c3798e811d1225fc1fe82e7119228746e68dd5163e2c6435983cf15c23d3c7738f0f1f023b4c4a885370a1203247b88f73010620144318a79084216b42d0857f05b60cdc3aa81a909ee1f5c19e87d8819314dc0038b5916a2130426e83eb15460e0c1c385510de63a04672859912ce1d645ae8763103612ac67d8d6d0db215546bf858304da1f3c7738df71e1e3e047b080c90a7a07f43e84555800e2d6c407813f15160de22a8cb5b090a08cc09f413596aa04d444444dd96ba23b2264c989131a242a260cb4d16ba2d443b184ab8bd220fc202426596ba256c520838c81932d0c74a80c9142a0992059c82901650dbe5aa85b305362bac1b141fd90521acc0fe86f3000e11ac01a836f130e1ab41b38ac888d327a432b44578ece193a15dcf0f06e225ac2c987d112660aea0dacb75036910362dd8660858b22cc554427985de180a135c73b0e7e177a0dac933058903867b88f73100a03820d4cb4f019e14ec59e40cb96a21b6440f8b5d0c1217e40a085f30e1900be24b80070f6a04fc2f2897b114a17b42ae802e81671cf42aa8776800f02cc5a8800716a6206c2928b5681672d3c05981e9000e2d4c065855f16ad032e5a980cb000e1bcc5ab40cb99ca06a46bf86fb16a6032c2e08e951cfe2d745a8800716ae264c27786b90d7e21cc7a781271e1e3e047b080b303d6339436c85e1095616fc1358ed30e7a145401a8df715ce3b9c5a18cfb0d8a28d456d862d0fa2136429e827902562c920d4cb5316ba2d440038b5716b62d645a78499030217940d481b48577258c18a8f4f0c5d050e21082da81972d4c00380cb0de62d5a065c0cb13de2d62065c2bb16ba250c0038ae516a62d442a8881b0b66282c05981eb16ae21f42af81b70286234c5ad87b104ee2d645918b1f134e26a432180cb047a2d345738591148229f442342bb96b60aec059883885772d5c5a982bb081a2d4215dcb5916aa2d745a88b53000e1bcc06581b4833f21f456f88e6800f2d3c5a9800716a202cc0f4812716b9001e00380b303d22d3a003cb5d16a22d5c0598b53169e079c5ad819f000e2d64439849908ae13040598b4f03ca2d440cf800716ae2d745a98b5910e6115c0d4819f16a62d745ab84ab16a106a65ad81810f1e0aec0d4813e88af156c40f8a870db2084c22b8b030959067e0cf80b3169e079c5ad8b5116ae2d6424b846909832d745a98b5510fa282c56f874512861fdc5ad82e5089a170c1da84d50aae1904213823310bd11a65ad8b59033e032c26041b796ba282c4a18adf10fa19bc25485ef1209067e67285991b6e0cc473f8df709a602f408d8b4311922d4c5ae8b5116b62d5c26080331b9a35b41d28e8912fe2874543855b103e084c35483cf0db222640598b4f1f02009c0f58b591ec2067c40f855b0e2206dc3898405000217bc2d4419f83ba29545b9859b16a6207c292803516ba3c3c439852305ca16fc45f8469051a3b4c4318edb033d13065ae8033169912a65ae860f0c4502ce0598b5a858b258c18a8f4f0589127e36286d2881b049c5ae40b396a202cc2648b5d024e2d4a059c0b316ad0f1600e849e85ef1184064853d0ba21f420dbc415059e017c5af840d036d0b167a984dd0e6e0fb47b082c48353022c0b282cf12f60a9c02c81a9153d0b2e773896b059506d65a684a90ec621cc496419f9e9e19ca059c19f0b7e3b4c5aa84c916ba2d4c5a88f8110e6170474a8ee70c961b642f0881f0a4a2a1c2ad8f0f19ca16646fb803319f606d445f83c50d520bdc39e870b006a35fc37d84ef13462d0c35f8adb0a2a14dc3e88963062a1d447778edb0166))) (q (q (ReplayFast.packedGroup 6 0x259c06a8dbf1d020d746ea86b9119214540868ed1005e33942cc8db7017a046c1988b5116ae2d745aa8adf1286032c06a8e810d72259c6df835d119214546e68dd5079e2d3c013803d1f022c8c7878b19163e30347b085fd1e9e07742cb89511d122d542e88b5d12863b446fb840514aa20cc4f48edb0ce604145028acc821b3d3c77380e1142a37da070cb550ba21b142848e951da23d845ac89fb1d120bdc3e88e9d1ee23dcc402896308c60e045968750819700bc5a7802719ca16646db80bd023637345ae8b55128617447688b51007a2c8c0038b5b1e1e2d6428584851bee1bec081813f0a8a223c5a18dbf031210ac6ea8f4f12f6285477382430d761454362850901962544740806b021d032e20a8b5b16b22d3c3e584850a8a109c2f683db07e22ba47738f4f117a3e0478787d10196258c12e851281ab2d541e7881f0db213f42bc40cb96b62d645a788bd1e9e125c20a8f811e1e12143e584d5027e109c77385ed0c0e08cc3e88ae907b60ad44b183f1057a144a05acb5d15ae2bdc30a403d96ba00f45a680328167297c040403d96ae2d7401e8b5512862b7c4608b5101660f3c40f86d9016a290452188bf019608e4263857b051a184c4c8823d0f6e29344c340b5807a3b440178ce51b6e2d745ab8b5515be2d444a180b312ce36fc36c88c1103e01cc7408dcd1baa2d3c0138b590c1217fc0f58815016a3b6c06a8b5b16aa00bc6db8b5119ca00240ee81f11d1227a452a8df681ab3a540818799124a2cec6fb82be816b00f45aa8b5d12862d440178b5715be18243bc877b016a3c3c5ac81eb169e17fc40a8ed119ca16646db80bd02360cc405989671b7e0d7417386d91182207c0398e81119214547c085d101aa00f45aa8b5d12862d443bc877b016a3c3c768802f19ca16646db80bd16ae2b7c08d83310166259c6df835d05ce1b64460881f00e63a0446485151f022d6c5a780271b9a174400481f112a21b1c5ba8963062a0ae47738eee81ab3a540818a350f323b9c4928eef0d8a2e0c0da40cb96aa1af42a7873906c209143db40b3805e2d640038b5b016610ac19384850a8a040a059c02f19ca16646db80bd16ba2d5c01e8b5515be2d444a1811b16b2001c6fb8b43169e009c6e688c11da2182430a81eb0ef21dec57e8af7016a043c74080b303e23a244a880cb1db627a452a803319f62d5c6db8ce50b2a03742c5842114de1abc53f8564819700f45aa85d11da200bc67285991b6e02f45ab811b066237dc5a182e71d02232428a86c71e1e3e045ba89630cfe0ae47738eee81670594167817f041626e201ecb5b005e00f4081800716a22d7436c80b301aa032c0c681931245032e5ae803d005e040c5a886d9000e2d640598b4f01162d5c40f80cb02ca126402c897b08dd03562fa820d04be1ca4393870e80b301643df8bdb144d02ce5ae8b4d0065015e43980d4807b02cc787802f16ae2d4401e83cf02562c9467285991b6e02f408d80570df636fc1ae8dcd1baa2d3c01381dd0b2e35fc6b685830bc22d746fb87cd1d1625fc19882e70d76287436c8141000e0dc47b082770be23e047a782cb13d20b9474040b3805e2d5c5a8803d079e04ac592846b19ca16646db80bd0236015c37d8dbf06ba37346ea8b4f004e07742cb8d7f1ada160c2f08b5d01c237dc3e68e8b12fe0cc417386bb143a1b640a08cfb103e17dc36585f11f023b9c3628b510bee2d744aa8ce51ada160c2f086d9103e00bc5ab8db71ec217d450f8a3914b202d4263870d0cf23a044f68ed30166043476d87d11dde0bec18a850f05da1a1c16f8d110b1618ac39c8898825700bc67285991b6e02f408d80570df636fc1ae8dcd1baa2d3c013803d03ba165c6bf8d6d0b0617845ae8b5116ae03845a68df70f9a3a2c4bf833105ce1aec50e86d9028233ec00383eb1ec204ac1428ee7040e23f40a18f0f02c21de41728e8105be3d3c76e8f810bad058636c8b5d0282207c2fc85f30cde3b4c76d8f811e9e175a0a1cb510db22d740a08df70bc2207c0178b57079e35b45a780271b9a36dc7b08ce512aa17dc365820d0bea287c51c85f1108220cc7c084c71d02296438382df1e9e27b41798edd13e228041ba8acd093d03865ae8032807b2d3c0038b5904f21f2c070808b007903865a68b5d006500f6119808b0079015e5ae8b5116ae2d3c5ac8165092e001c13c881f0db2032c02b8033169a105402f820101162d7c0e4874101c22d343e585ed0375038644c855d0f7e0a9c29d897b0c4d015e5a786d90196207c0b28497000e09e400c801d00ae071c0198b4d082a022c5af8655039214ec158897b0e82058423a8afa81970b3c03f8b4c816727a44398e8081330e8c4f889ec805f2d5c0178b5d16aa250c57288c10b662d4440d87630db21acc06582a116322c7c0a18b5116ba00bc5aa894315ca1d8c0658b1f163217847a7855f1d022d640038b5b09ba12ac67d85b30ba23b446fb8f8109823d8467285990a1612146bf86fb027e1d640d2818303120ff420684d3134a26a404c842b1482290c2a288bf1d2a099c2028b431066232451a8aff159a14545c186c71dce038204ccb5116ba00bc5aa894315ca1d8c0658b1f163223040038b5b090a157c26e85b316b204fc0d2840d04d626ac6fb8e8119ca166428586fb0eb20ff42698189030635fc40d86b3066e) (ReplayFast.packedGroup 6 0x2eaa15dc9bb1afe35b42f08b8906d90ae65a98b55129601ac025834e856f35b414389fb142a1adc3d942b18ab21632053ce95172e087203dc07b014d09161228a54854f258c5658eef12660c54142429783760eda142c3770daa067c16b83b704f307247a787fc805f3b441068eef005d09de7a784e884e717d426386ca84db26d40dd426792c6097e52d81ba80170aac00541878702061a018c031079625e44b7424582aa2adc13941f18fa212042e881f0805f3b4401742299b9a2d3c013844684472d3451587e0843b3a540b0816b1762201a100ce95165e0802109c17f12a2178426c420b94662a6a017c20b02d200ba106ce950ee9082e7688b55126623dc017ce950e45001e5ac802f16b610945a7800709c62e8201ecb570c9a1da438c840e800f2d5c01e8b4d14562d640178b5b084a2d3c5aa86cd000e2d442f4820b107e1b6420d853f03d20b0c163814707220e3c46088e30fc21c6c0ee420b807a2d34019420786c21d2418d4201915e2ec409a41fd95962ec454d41f19da62b2a0eec80b076608f20edc03103b5026611182290131075e00682d0839f26ec4c081ce83933dec5ec41c79ef20ef20e2cf79072906ee7bc8bd8836b3d547b241a99d1625fa0d2cf810759067e7c083ec833b3e042ce4183976611820bfc51508c105ae5d986c482c31b0c362414397661b1a09ac4a1135d04ae2508edc82532c8c1eb4125833e2d5a087c89f0819043640f85248207004453640ff85ce16d2070cb43111e16d201ecb4f005e00f45ad841f16b1033e56b8af715a9032e119845c8193230435a40c389361352041c81f0fba0ee43a6407396aa2bcc4a48a36807b00f45a84059905227dc1b7403d805e2d645a784e316aa001c01e8ab302ca0b3c0f4879907ee07b445180a104c62d6c212849911e60f0416385a31122203c32680c308fa22f429c8791082204a455189ad08d900f60178b4f03d22d5c5ac802f16b610945a784e3007a2d54081832f058e01cc36c85b310360f3c359855f1182020c5aa82c711821acc1e786d90b66206c4fb85f50fe229940b5836f00b221d44058a7f150a1c6c44283350f1a075c399408381962d3c5aa82c711820f3c2d9881b0ec6020c50785610ec62d5416386d902ce058c3d28241110a21d43a589ab06c2202c14d80c90539032e19b878d04ae059c0b180cb0806283c551838f06ca06a45688a2d019e1b645ad8b5506ce0d7c53f871b005210340e2833515e9033e0ba829b0426202c1b0861b0fb6067409a899d1082085c3c940cb8db22d542d9881b0cbe0dbc4448a7f150a0cd414e40c994fe0cd2041cb550b6614842c28a6280e700bc03981e9169d01ce5ac802f16b610945a784e3007a2d54081832f058e001c24285b30db2135429a813f143206241d884c511da2a8c182816b064620ec405821d04ae032422182e8807b2d5401e800916b500f65ab803c80b32d5436682c70e9900f602c83cf0db2207c041807316b200bc5a784e303d23b4467280591ada0b242f085990eb2225c6bf8583151e0ff41738dcd166a37546fb83cb0d7614541e7841516aa2d6c7c08669084a121c36682c709261d341b0840313a62b4401e83e1019e09c46068ab5095e112c2028163050620244cd4083805e2d3c0f48b59000e2d6c33488a5090e157414d8b5506c22d64017842515e6157c2d98b4f09c6001c05782c70cc223044d882f301fe08f2039cb59005e2d3c0f48ed119ca01646b682c90bc216643ac88971afe160c54783fd05ce373459a8dd51bee0f2c35d8515079e1b6420a881f16aa2d6c7c08669084a121c36682c709261d341b0840313ee2b4401e83e1019e09c453484ad15760d94141852f1335016601789ef16b100f66e68b550ba23c3c5a78b59005e138c0f488151e9e3b9c36285091da23d846728a0b08062b447408aa312a23a241c7861f0bb22cf44028edb04c204944f486f50f7a106c567402f805e2d345ae8b51007a3034255402f96a22d7401e8b23000e2d6c7c08f0f19ca16640178db7017a2d5c7b08b5900b217a41388df700e609dc14f88fb1d2a040c1c1850b101e3d3c6b683cf027e0de41f28897111e0ce41a4832116863aa4740804f119228d45928bb305962cec74e8e89074a3732039cb51007a01646fb85e919f61ffc13887e516ba3e045918f0f19ca16640178db7066202f45ab800716aa3b4456f894311822d3c6e6811b019601cc0138b431ada0f3c74082e711920d0c28a89511d12020c5aa85d116ba250c7688b51007a2c8c7c08f0f005e2d5c6db8f6119ca10542fe8ad11e9e07740828a5508d1020e7a78ee701c101665a8800716b22d7401e8b23021a2d6c1f58aa3070e0e0c36c881f005e2d5c5a7805919ca16640178db7017a001c5ac8b5116ba00f4591810d16b60fac5518387070615444b38897066236fc1ae82e71b9a37545a780270bc2207c5ab83cf1ada0e247738f811e1e2c6458f8c0d1ec2125c32482eb1e9e37dc0198d7f03ba091c2148a1514aa33ec38c86bb1d16124c4bf8a1d006a1b140418e8105ca156c146829710c63b4c4d9853c81071b14787800719ca27a417c82bb0106285c21082de80b3040c0b282cf0932203c02c85e5124504365ae8b55128600bc5ab8adf1da22d4401e8b23000e3e047878ce50b3236dc19880bd169e373408d80270196)) (q (ReplayFast.packedGroup 6 0x1a45a98b5b090a00f45ae813f0dba1462034cb5116a62d345ad8051090a01140b6803d16ba2d5c5ac8ae10ec601a40b68b5916a601ec08183870aa101a65aa88ed07e60bd405d813f01721724119806d00e201a440c86b3034616cc075833701ee0caa03dc03d16ba2b840b6895f16a21d8c591849d0c12290c47488190bf101465a8803d16ba1b6428c80c90ba23a547408df716a201bc6bf8d6d050e178441884ef168628d45a9808911922d3c01e816d16ba257c5ab80731e1e1acc40c86d91ec22d645708f4f1dce1d8c5a68cfb01762ba41268807043a14242d983cf054201ec58f8b19019e2d6c01e816d16ba257c03988bd1e1e2d4c049839f073a114c07380bb16a60fcc7b88f73164a214422f88ef00a214e4156853081cf1b440cf82d7076e06ec52d89630fa222bc41b81690fb61ba2067c8c1025901ee5a88b5d0ec60b9403d40c996a200f45ae86d90a323b4c5aa8e8116a22d4c0448df700de35fc6b682870bc220c42778b43119200f40b68b5d12be2d5c03983f31e1e206436c8f611e9e3a547738cfb049a2e244a88807042614241e783990fa2258c1428a5b12661cdc777819f15960b5c55b8177076d01ce5a88b5d0ec62c8c27c86990c16237201ec03d019e27bc5ac40599afe0324418403d96ae3b9c7408b5116a602246fb806f1afe35b414385e1106213bc5a188c900e617440b68b5b019e00f402c83851da207844a38f4f0d66206436c8b591ec21094334887905361f0c37c836101ce33e412689510fa20b840878b510db220644528af3107e20944688a2316421d7c09d887b10ea08f4196816f0a09043e78783f312c6296c39b81a505ae0dfc0dd8b2510c6221c2d8835c81cf0d845a78b5909c610940b6894716a220645a98aa1104a234459081eb027602bc179887b047a09242d8831d07ea0d42039c16d070a2d5202ccb5116a6033c5a68aa10db2039c5798059070a05b202cc5f700b22a1403940e782da0e145aa403d95c205b425a895f16a21d8c35988190db22d4c5ad80cf01ce2d34299894f0fda2afc138838512d22d645aa8497100200f2073c0cf16a623b455040cf82da2d4403780cf01ce043c5ab40e7871e0e441c28b5b16a60fcc022848505ea229c101837508e60d34152879d01b20c042e484a701ce10ba097c6d91ada35fc5c48cfb140e0f3c20d812e821f05b40678ee7070a2d542e88ed11d022d445a980891bee01bc6bf8d6d050e178441884ef168623240f08af307263c3c7a78509052e1acc5a888190db205b41c28b5515e60e4c5ad84b5021e20fc2ba8a2b0a66253c55f880116b200f4406873d0e722782087cb5b16a605b40678b4d01760d2425c84b316a21d8c5a788190db20e145aa8af307262d642d983cf0b1e13440b1838b0076043c24388a50c7a020a14bc2970db22d6c5ac8425079e106c460823d03ba1c6c50342979afe35b414385e1106213bc5a18e951d022d4c67d824d100e27ec0c3c7d112c63d840c38a5b1ee20a5a087cb550b662d4440c86d9021e2c241b082eb0fd10a5e39b829685f70bec7738eee819f2d4c5ac80cf02da080e1018b5a819f033c5ab42c98da20bec1a040cf96b22d6c212837d06f2033c5798b5110321b640b6895905920d9c19a89d302da2bcc4ac883a866b279c5a888190db205b44ac8b0908f2130c02389310d5a0d0a164c6b305361f0c1a140cf82da0e3c1c880ce80e72bcc5a886d90b66016403985f514ca29fc19a8952830f3d845ac87d112c6296c36a81a505ae0dfc0dd81c91ee620143fe8463030d04ee3598af310321b6424388a505361f0c0ba83610fd619842d8813a819f2d441bc837d16a62d6c57986d907e60d4c067803b0696121c02c40cf86fa2d6c5ac842506f20b245a78b4d019e08dc0b1856086a70df41bc816d12b22bcc17987f0819f2d4436c876311ba0d4c27c84d70c16033a1bec38502d90de60b6838516a90dd65ad84330a690dc64b1836f8da20d0652d8297834a0d020e6c19f052d06760ce81cc82db05b45a741cd839a0b5a0b6cb5b16a20dbc5ae876302da2d4c1b88b7d169a20fc3cf437196a605b41f9827107b10a5e14b82d686df2d640b68b5307e62d4421284e307b22ea45be8271169a20fc3cf434183760dfc16b433f8dca24f20b6c16d16b50b265a886d9137d05de59281ba82db2d644768b5d09c6109414040cf92961d8c59183410d661c3442088190db22b941628a1f019e0b2419f870502ea1c0453f8a85066610ec19a839b10f605b411e857d02ed096e5a886d91032096c1ec436d96a6237c177855086bb0bcc3a5435b93e60d3e4aa88e907550d265168a1f0b910d0e5aa836113a60d8c3f585b110d10a9e4038b530b82078456d87d1054d0ce639e835b05a10cc62f482f8864719c417e857516aa206436c8a2b04fa0f0c19686a7077d0c862ba8a2b09ce153417fc70d10ba08e217ccb4d0cea09a217bcb5b08fa124432642ed969a13cc34b874282172d6440189df02ba042a175c63d0d590b9652183ba83731acc5aa8a8713e621f40dc8570857735b4508424d9b9a2d3c15d83ca80b32d5449f805882ef05dc12642df86fe0b6e0e48f610ff905467688951100e3b445aa87d10892054421f42d18ab21cf43e081b8859f2e2401842cb969a28945ce42c988ae08e20dcc55903710afe57989f310fa) (ReplayFast.packedGroup 6 0x2d744aa800716462d3c5ac8b57024e2d544948adf0f6e26b4229823f114e05cc4fb809482e72d74591823f16a60fcc1578955017614c42fb83d313ee15ec2b1865c824f001c045812706d9028e0168280806f00dc171404d8312031441e403782e6001c5a781e9009a13ac0de80bb006e27bc5ac40378aea07ec0c48039006e009407e81070146229c5ab88ab16b210945d0819d16aa132449486cd0f6d07ee00384eb172a07ec3e58b5883f70d9414083a116461d1a0b9c04d09d62d3c0038b4d02e6180414d8a1906ca001c5a68601172a07a40a588d482e705cc2128b5882e7001c5a6804d03f601342758b4f054228640b942a1809a2d3c5ac819d115613ac0b980070f9613ac5d08b55169a07a40de8365007200dc2bb8b57099224a436687b683f72d4c17a88a7090a07ec238429b800e18045ca82f116aa0a04150893483f7001c15780bb07e6011445882f309d62d3c5d08b5503d206f450c8281129a10b41198b590162068c29887b9012905ce5d08b55143e0a9c140404d800e2d3c0f4829b12b20f4450c838516aa05cc5a6899b16b226b421281a30f96114c1b2804d114e2d5c4f986cd0ed618d40ed41738c0a20fc335829b12b2288c0fd838516aa20040c0883f14322d64212819d0db205ca14dcb4f05361f9c139428583d20abc1f787a9099a0a14118852a84e7207c13942a7964617dc18842a1800e0fcc5a9858907de1bb4591893f16ae1fdc26a849b11ca043c484844d069d0a6e0f483b116b101d605d82af16aa01d41f788cc852f290459442898cea03aa027c0c5009d01d65aa83ef00e90a160628039055e024c5da41d983b214ea11fcb5d10e622ac50f86cf06b613fc30687790cdd06060c08b5909da142c5ae812716a508c65ae8087072203040fb8231047e12fa13bc06b0ce222720d9c543099a1dac0d984a484d72d4c1f982370076173a12dc94313c109360f48b4e802b09345ae838f002200545ae852b05022d7433e424d96462d42082c9f70209088e22287350e3625f440542139286174a0b8cb59084a05c2061cb59169e138c06680c283df02845a784e303d9076e288813e837f2d5440f86af0e72124c38189290c7a18d429041b98a86020a0dac81704b1068e5a784e31029067624d82d48327125c2f2417d912e0382037c06f000d05de07c8d7f0bc20b3a0b8c17108a105be6db8981017a26ec44b8d7f1ada17845c481da82d33a540b4404f8326013a0b6c0bb116105a673f86bf054d04de09b89ba82772e2409bc52919f504d62ac836a825b1b545868a53036a072413b819c80df01bc5a840c3889e194a02ecb4f16a201bc01e812d16b23d8467c89bb13023b9c2e08e9500963c3c6bf8df709de268c5a186bf00ba0bf40618b551da217440f08135025a017401e8b5100de2d3417e8b59084a15d4515883f021e152c0e9849b09a904d609a8adb0406210c1d841358fa2258c18a811996ae3d3c402836e818704ec5ac405d825a2d6402e8b51025a2d3401e810f16b210945ab811916ae2b8401e810f16a22d345ac84250aea28ac41f813516aa250c273887d026e06fc0be80c30645046608c8b5909c62e8208ccb55128621f42818a870641017609d8ee71da200f42e08e9516a201bc0968cf9137626046fb89a30d7e2d542e881e11afe13bc5a18b59084a3d840258f0f16ae3d3c284811915b61f4402e837082332d545798b51169a139c037803d16b210942ba8a2b107e012c1f981690232066c0df827107260f6208cca2b047a0f0c44588c5118e22a408c80c30eb505a621286d9169a15d441f815b0672080c26a83d9093609c4111413b96a22d3441f804b0a1a20d4138879e826f2d5c46288ad05fd04d602583f316a22d3441f838504b504b65ab803d0abe012c05d883480bb2d3c42182c70a06017207bcf4f1d2a27ec3e88963100e2b2c777893309121cdc0d282df05ad01ce1018b7c80bb3dcc7b88a790259012e5a78b5b16a200f403980f7026e04ec5ab8af310fa27cc40e875f0ec2012c6028b4d0c0a24fc02e8b210fea04d42868b58826b1fac32889a5026a27bc5ac413b96aa2d4409b876303d6233c5ac413780e62d445a6883f0c0a1e7a07bc03d16a201cc5a6813700de20fc3028a25115603dc0e58b5909c6109409d8ba90fea2864176413b96a2181441f879e826f2d545a88b590a1a00f45a88073169a2d642128b5505c6171409b8b23097504de2ba88ab16a2181441f83e30676208c1a2413593d613d44e0826a80e701cc5ab412d950e0d5c2ac886280e72d4436c803d025a2d5449f89f30f4e01cc3c18b55127e27cc3d3878903dd04b61c288f116b1043e4398b5682072c4c16840c9965e032207bc03d16a21b6417e810316a21b6440c80f703dd040e5aa893f03722d5a07bc50d16b1039e0ea8a6b1705033e17082c8819322bc5878134817305ac42c8160811335fc15d407396b201cc5a888411066300c01e82f116aa24fc5ab881d026e21f45798a3106660c6c53e89ef02e901ce5ab8b5916a22104419803d103a01cc57982bf00f610942718ba080f721f449f88ab143e04dc51884410666269418d8a9114fa19dc3e98b9280e72d645aa842509c62e82038c2d3051101a64e3889280a32d6c5a988e301721e6a01ec16d007a2d744af8b5716a6014403988c300662d32028c05116b2)))) (q (q (ReplayFast.packedGroup 6 0x138c22584cb01620ba44488753083e2d544a6830b09321c6426a842509c62d4420f8b5512861cb436c8b5316ae07a40b2849900ca036c245848d08ce030455c8997010e119400d80c281832d445aa80d116ae21f44a1812503c629c453b8087086a265c4d28afd13b604c2043c1e9033223ac00c80c28027004c00682d88027004c0c684ec8027001c3ce8b53083e2d545a880130486021c1c8852d169a2d5c03580568027203c276400d800e003400980c1071502c627184251742126427184251392037c05883170551014e3778222809f00cc5a64043937603e43c78d6c80032d5c033812716a22c8c5a688db143e2554000801b004613840ac83e7111a2d64104877b0ef2131c3b88a590a9e03b2000cb57169a00040338b510dc222d42a780ec8003013c000849916b10006033812716a2236c0218b5507de2d4436c8067024e2d4459188db0086000407a80408003019c0938b5111b6010c5aa808b0126287c4aa81450ef61de42638a59000221cc383888d16a60bcc38a83f9046e057c1d4805309d603320a2c12716a22c8c02040f596aa022c0938b51098e21cc5a9871512f62d62029c2651342150c13a40439646287c4aa831101ea2d4c5ac82090e2a059404d80430751013e5a680bb009e0474029851b013e2d6424c897b0e322d3408e80bb00a6146c04f804f024e25545ac897b16a21b645918a1f00ce05cc5a6811d0176014c28d809f009e2d4431f8665098e000411b863d028905ce4f688b3098e1c9209ec4e30399049e0938b5916ba109414084e3169d049e5ae814716b104261f983ef057103d616284c6811b2d544d3858080cf17dc5a8404392f6033201cc4c716b900de5aa8ed10ba21a72016cb51002b00545a9848501ea2d64016842b0a8900b60038015007a229c07a8b5307e6010c01c81eb00ce2d745a783130a862d643e5844f0ef2125c17a82f3090a2c8c0c0802d169a20fc3028231006e02842ff825302ce057411d808d148a2d5c51081090bba04f40c482cd024e1e7438d8001138a244209ec01516a603d45ac84970212212a093c03d055e2d4c1f9804501d618fc31c86fd0b0e0142084c007002a229c07a8b5307e6010c5ac8039169e07ac01b80a1089e094c0ae823b011a0abc022802d169a20fc302830305122a2201ccb59002a03d40038b5307e6010c01e8485114e019c5ae8b23005a2d3441f860504621e1c427842b0c122d3c2a187170625005607a8007002a2d64181849709a9005600a8b5880570abc0a683d3099e1d9200acb5700ce2d745918037002a019c5ae800710260abc0168b4d107e18140158039107a15dc08483ef05121b7a084c0670482001c5ae8b23046200dc5aa852712522b7c0c587b70e1a264430a4015802a2d54293818b021204f43bc865c8213019c5ae802d03622d3200ac007055e019c5a787cb063e005207ac0f5000e04241818b588213001c08482af05ea0bcc5a9804507e608c40338b5d005a2d3441f8605151219d431980eb012a2a645ab410980ce2d74591802d169a08c42f540f5805a2d3401b85c5030200b45a6883f0c0a0b2c51280f5067e019c5ae8b23021203d40168b4d030215d441f81d30dc61df452c83448213042445988a082132d342ba8a25121e242c0fc818481eb126c26a40a38ef2249a033c181005a2d3441f8605006e019c16580a3084a2d62051c5c500ea15d4512883f0c0a028c2ba86e30efa29641a240a38ace255c4f38a5903a20b0203ac49b09a9019e4f78b58802b00545aa89f3005a2d34118843716b900560168b4d046200dc050800707de024c00a8007005a2d343028849145a0be200ac0eb008a2d4c033804b03ee07d411b80150bd5019e0168b4d13fa08c421b8b5c80a32d4c17a88a7090a011417781df0a7608dc033814b012100b6003805116ba012c03a8051005a150c5a7842316b101d65aa838500ea2d3a023c189007203d441e402d96ae001c0288b5d017600dc05080a3002a00b450c81f7046500b65ac805116ba028c21284d50922001c01b80a10462274c00a81091252025415780bb03b604fc2418047023e04840168281070a18d43754047808e03ac31a8b70821302ec5a98b59040607dc2a840a3800e0abc05d8231014617dc0e540a396a60fcc084811f02422d64003805116ba1024212820305ee028a028cb57047e014456f8b4f16b2001c4948b23046200dc09387b71322263c4c582c509520e340cb8779098e10ac52c85730f161352084c00716a60bd402281728203042408087f280a306f425a8391079a001c11f805116ae12bc25c8385000e012c157803715be24a42938813150e062c11688e114420d94120870c837b2d5c0de8b5911e22d3a0dec007047e2c8c118803715be24a43db898b037a065c3bc8ac714b209ec4fb89ec837b2b7c3db898b131e264459182970d062d642158a4313de135424d89710472062c0de423f969e2d540938b588463001c118895516ba012c4ac893f00ea2d3a118c231169a20fc4f189e50d22249c48a4231969a20fc4f289d712b2001c0f5895516ba012c11f8247169e08c449f8b54847f24540038b4d107e278c4f289d70dca15bc166863108a908c61578b5d169a13343d48285046210c422a897504661e745c74037806e0b8a0fdc1eb102906f64fb852082e70a8c0754037806e) (q (ReplayFast.packedGroup 6 0x6360c98b5a831709bc5a840b9817208720c3c27112d10616271882b16b906061978b48801b0034003417b85e2001a0b9c2d1007905c613e803c800307a400084da81930324100415f8de600f20adc2fd0079056636b803c82a70e4c47f41519ada05da0a2c14505ad053e1c988fe828f28b44ee83da807b00f40034145876e00041bf400d80020032038c00100e1013e0278b5c805f00bc5ae414184ee2d72093c001024d04de09b8b5c827700040c340cf8002033a07bc00101ed04d600081a4826300040e2405780ae2d72097c33d16b904b64a18b5c824b0004546411f800206ba08cc25116b904564398b5c821f273c5ae410982822d7207dc74516b903d600086f081e312c45ae40ef90422d72076c0010f49038600084bc815302a45ae40df88722d7206dc45916b903661e98b5c81af250c5ae406b80d62d72068c52916b9030e000842281830ca45ae40b380022462058c85b16b9028e4368b5c813b19145ae409580020a02019c03316b9021e2568b5c810b000433d408394822d7203fcc1f16b901ee4a18b5c80cb25745ae40638ef62d72030ca4316b9012658c8b5c806f2c7c5ae4015981a2d72007c77916b900365ae8b59084a2d4401b847b0db2019425b848507e601141a68015001a229c17a8409169e0b0c27187cb071e28641b2879d041e067437f800f07b6036424a804901ae271c03080fb0165018600880c50dfe0a940308063060d00de01b88d9169d00de032803d1b6e3a0474a8b5d1bee35b414380bd16b2051c44a889716863b9c1c28ed116aa174407081e10bc235fc5a886d9084a3d847a78b5707262d3c6e680270d9a1ecc15b8a150fa2201c17081871e1e01cc3e6820d05f63bbc08c8a5b019e1b547b88f73034a0b5c1bf81c908c61ff41c08b0d006d01ce5aa812f0e3627dc041406986f60274492406596b201a4039806916b21ea45aa8065058e2d3a032c06900ca2d5c3d48b510a860352039cb5d169e080c16140718a862d745a880670f522d545ab893f13e6072c0d9808d16362c840da807a80d32d742128b5880cb04545ae8b5909c62d3a029cacb0095013e5a88637027500060008b5a80973b9c2e88b2a80032d3c0008b5880831dec146402f939e35fc6fb8b5102ee00c467d883f027500a60258006800307a4271842500022e845aa400180662d440008b570db22b7c4a1800700522d3417888c3147a2d4c201808d0fee2d4c5a8881f13de0962014cb51000e00040338b23083e2d540178053005e010421284e3098a2d440008007083e2d540048b5715be250c43c86d91646019c24b85b707fe00a40518abb0ef6042449a8af91002013c2b78569114221b449d86af10fe239a029cb4d083a072c5a9404f907e1504061816700a62202020c001000e00cc349402f8066000400384e3084a2d34349802f02ba058c5b184e300022d3403883d107aa001c20f8b5516a22c8c03384970222047c090834703960c345a9840902e100be24b8257019a113a000c007000202ec0198b4c80532afc56385b8800300045a68032802701f44e58238800300bc003800108220fa41ed4001800e0004310841f16aa2d5c56f801304c6097445e8943000e01040098001117a107c0038425031e00a420482f7138d0106481852116a60bcc1f9840901e100a65ab8b5512862d4c0358a8704261fdc42a817a8027107c5aa8b5715be00044a18007002618642ed4013883e2d545a880010026043c03588be8027107c5aa89ab134e202c003805d16ae00045a886d9128607a40178b5316fa12bc13f881f0c32187431086fd0e01000620f8ed116a201040278d6d050e00042f089cf0eb237dc0038b5500ba36dc44b80e1005e2afc2e88ee703c22d0c55a8aab0db222f40f48f0f1afe3a542128f4f0a1201a4204800d16fa0bdc57489f5095e271c4ea843d00ca3a04014820505161cf439c880b04b609247b08cfb034605dc5c4892502a21f340094069883e2d540208aab157e2d5c5618b530a9201ac43e8a87035614740f1859f00d20004003802f083e2d5402e8b51009e2ad436c894303d2138c21284030bce2a8c51684af0f5e09fc0ad80030e7a15b422782590fbe0a744068ae280d3084c09a84e48027258c009402989c61094243835f010a08dc135802916120a9418083070632054c15480ef029d01965ab8a870815013e003805d083e2d54017800700e62d4c5ab887d15be0abc3e588bd128607a4271842500ca104402784c50ea6132c26a83d9092221941ac8407138e0af416e8095046a06840d3847080cb250c0f485bd095e286423883db0bce11fc24183e9012a08ba027c2af16aa250c1b283c9008e025c128404196a21b640208549009e207c332404f96a2043c26340418082058c0b3800116a21b6445e841f16aa250c0178007084a2d4c20485c907162ba45168241009e2aec263888d132e0c9435180a1075e0bdc034404f96a21b6440f8664808322f40f4802f000e138c212825700822d4436c8549021e131c40f866480832d4c2048ae905ee271a017c41f16aa2d445ab82c504e5004e7688e95005e0ddc09640018026287c5a88b2312aa109427189c911221b6402080a1000e2d4436c81e9000201fc5e44041932e2aec0204013800e004c4fa806516fa013a032c013002e001c4fa85bd145a00445ab842503d2) (ReplayFast.packedGroup 6 0xbcc607887b110e08f4124823b139a224402c8b59084a013436e8007017600ea02cc043169a02ba021c98513a100f65aa83610baa2d4427d8363011a0bcc43a887d012e08f44438b53049216943fc81ad089e042c11d80a5139a02ac4298891046a267c4178043030e02ec3ce891b052500a65a78b59018600a45ac8b51000e00f40bd88350a1a2d34138883f0f3d00f602c8543007a2d6424b8425009a1b7402d8193020627bc5ac40598a8600f45ac8b4f084a01345a8815b1432062407a8059061e0bcc4ef8795150e2d5a02dcb5913de01bc5a8800700522d541828a3d169a20fc01e8c0f1412280c2a1817116b2125c5a784e3084a013436e815b162605cc1b0823d16ae1acc0ba8617053207cc39d873f14e6200c0c884f502ce088410f82170e56267c32c83e280b32d3c0bc80f4809b2d3c0f48b5702fe2d54026851f16b1013600685be80870fcc0c38147059900065ab800116a2001c0218b59084a1b640268aa100750136021800d03d22d3a021c1830b7e2d52000c12700862d642128b510db20002021cb59084a37dc0148db7005a35b414380bd112e2d0c4478b510db235fc0268b4d19f62e240bb86bb169e07a40668042809b00b45a8804d092e2d62026c6d916b210945a781e9018600340388b5280871784010801d16820554271842517422d542e880c309963d3c0f480071bee3d840218e9500ba00345cb8db716a61f3403881428087008400e88bd0176105402d810b02ae0442000cb4f09c602540c78b4f16ae07a477380751bee35fc0c18b4f16ae2d540f482c70166150c5a8803b107e15d40268d6d00b213bc5a184e3099622f4000881500d23d3c2e88ed1000e02046bf8d6d00b213bc5a18287134617842ba883f0d7616d426c8073008502060f0808100762d4441f8575169e02cc2a18b5703062d540f482c7000e138c24b80850085020602e800d15b636dc5a98e7f0fa201fc0ac82e11e1e03da03aca8710f200345a9404d969e138c04a81e9000e286426a8aad12e604940b3804d020e03f4127404396aa28f446183050baa2d4c04689ab10fa202c1fd872e80772d445a685e916b62d345a7803b14562d342ba8b51107e066c02e8497026600f403784e303062d540cc89ef0482056c0b9879f12a61dcc1da823d06c207ac454888d10e2250428389a10302245c0cb821f0422227c5048a030efe04e201dcf6119f226041148b4d0aea2d4441f8b4f09c637340c18ed116aa37dc6db802703d202cc04a80bd0fc62d5c7a7854302a60e441c78ee71686174451582e7033617ec07080c516a22d3441f8575145617ec050819b19f226041148dcd1b6e02f45a780270fc637dc5a182e70dbe060c5aa85d11dce138c04a838f0722054c7a78b57016607a47b08ed1031e010c03f86bb03c2032c6db8df7018a33e4021807f169e138c04a818f16a22d3441f8575145617ec050819b0dbe060c5aa85d11dce054c059854316ae07a47b08ed10b8200ec040807501a9032e5a98e81001a032c4a8868d01121f4401d8a5505c2094c519820b02ce04ec77785cb1e1e041406740e181da058c3e586531ada098410c80f90dea1d5c03f80890d7629540f081a901ce1f440678eef04160354740403b9bee373467c8981017a2d3c01387e3168608a417386bb03c23d3c5ab8b4d000e098410d82150dea00ec73f89510fa2033c7778acb0416201c52a8e9513de022201dc3f300760a22062cf6119f226045a6857516a220fc5a784e31b9a060c7688b551bee001c06280e116b6001c0628b51169e138c0c180c303d202542a1812516ae054c3e580d481c32d4c740803d08ee36dc01381e901c2025405e87e301da2d5c7a78a511dce2d0c0b185d1145623240cd85fb03c207bc329850904c2086437a81ff0da2070c4dd807f12a21f444b18a5b037604c20ccc05d092e04cc271818316aa2d444f7815b02e61e7c1da823d06c207ac44588770a0e049447c8b5683072d6c0bfcb59070a23c45a741378db235fc0e78547026d050e78782010286142436880b70376296c4b18ee70fa100be2f0802e82d717445b040b9828a29ac05c41459dce051208fc07f100d03860f4811f07220382091c5d10245014e768805281d7024c20080ea82b307a40384059850e106c02c40e986c2081c2b6891f0561017602e80e916aa24dc074815916ad053677783548027004c5a640e9829a001c02e8b57007a04545a88a9703322d3405d8b4f16b22d6c1f780e902d6024c15787cb063e011c0ce416b80ba2d5c01e811516a22a5c0cc8b4d000e05341f78aa282bf22bc0f8414d81d200b45ad414582d6060c2e88a74826b1b4409a40e982be2d5a06cc48f01d1023e7698ee702fd013e6b686d9009d01fe5a78dcd09bd00fe3d98144805700f4157809316a6100402280bb007e023c298844f029a00ac06c822b00fe0da20a2c5970bc22cca066cb59024a2d642718163019902165ad8b5513ee24fc36c824d026613540dc8084826b09b405b40f38a1203ca080c6d1020103ce36880f28203097c05b40f384ce02da074c1bb016d00ae049802b16b9026607980e90201019611282270131010603285ef00822d7202ecb5b00ba001a098c1450262071a05bc145026a067a023c0b7008d067601e85c716b906665738b5c832f15c401e419387ba00f20c7c5e316b5))) (q (q (ReplayFast.packedGroup 6 0x105c14885b516ae172414f80111dce0e742e88b591ec215446b680cd00fe2e5c01f804900ba00b45a880070022075c5ac855101fa35fc00b809516990126597820100b6258c18a8f4f005a2d3c00383f30126296c06c8f711ee62144477804b15d2106422980490a61012e5a88f711ee629e4402856a80930ab41598906806f009c002807900ca37dc6e68417052216d401b8d6d019a01fc0ea8095000a017403c802d16a2019405a81231bee35b4066807f16ae02045a6807b02d6258c5ac8f61062a0154025820d01fa35fc00b83cf1e9e03540788e81164a201c55b8052806f009c5a7802d016a0014032807916a2001c6fb8dcd082e0a442da83f316ae020401b8049055e24a42428045012e01fc0ea812316b23d843e5813f031202645a885e9169e2d440168007107e12145ac813f03121b9c3e58b57002a021c04f807b124618e403b80c4813f001c5a8883f0aea18c436f4099969a02ec03d8923116205ac3db896313560c5402a883700a6201c740810d01a218a4074409796b22d442858000804f009c5a740799b6e0176002805c80cb3a54002cb51012a0012031c063052900fe77380b880131b8c0078920800b2d5c0168007169a02ec20a8517000a0a0c5aa8081010a00fc43e8a0b01a2032400480cf0ef9017e0ea80f0807f00b40038b4d11862d4a004c0070c7218640434005805a001c5a684150176001428b8b54800b00b40038b4f169a02ec5ad80050012019404f807901ca28f2004c02d169e001c5a680bb082a2d5c069875d16b633ec4c080090eb20ff406f889700be05bc1738d7f1ada2e247b0869316823d3c01f86bb0a2e020476880d501ce3a044bb4065800e2d6424b8601174e25ec32640298a4600e40704005805a2d3c0038b4d16b202ec5ab8b5b01a6020420a800501b603bc51e88c3031a1ed406380e516a6226c06a809f038100160038b4f169a2d6405d8b5716b6105445e80d3010203740148005000e1dbc2df4005800a25ec06181e70116027c06a809900f209545a980e301ca04841318102800b00b40038b59000a1b641e780bb082a125c069808108ea124c0ee83610b5e2c12014c007005a2d3c5a680bb082a1d745ab8b5b01be009c67d800913021d646db889716b2034c0408dcd0f662edc1fe82e700be037404485970d761b641e78d7f0d262d047a780290476092c1b0809707be0ad407e80cb0352019412080b7013a06140fd4065805a001c5ac8f61082a02ec032897b018207ac07381490b9a3b4206ecb4f005a001c05a8cfb13022d3405d875d16ae2d6c004875907fa105406f8db7112e009c5ac80d3010237343d98bb705ce125c2e88ee71e9e1a4c30087cb0b9a37dc768807f0d76078428480dd01da001c36c881f010224a43db88a701a204343148619010e210407440ed8476019427580c301da00344258a7a80bf2d3c0168007169a02ec20a805f0222039451e40e781ce03c206fc02d01bd03c605a812302d603ca023c02d000e02ec00883ef046e011c28b40b59e1e00b60168b5080ef001c310863f08b5019e5a985c116a200b47878df701e2168450a4017800e126438a863b124500460038011002e232a016c02d00ee019c40f85f8811b3b9c0a2815f01e501965ac8b4f02ba076440a402d80ce018c0078a59020a01dc0468a1f13da003c082808d16ae018c04e8077016a00b403280070db22d5c03b881f0c7a28040c58899108213d2082c60d00c6003c52c86da820714e42e7402d805a2d6a006cf6116b22d3c00d801f03f62d04368800d027903f62f08db71bee013c3e640fb83d6199a07bc1fd0352039c240407380e61422000c001026d00ce000811b017a26040198cfa8083000402040d78002035a015c001005500be000802e809f000402740f580020502078c00102d103be000812916b902d600080b480af000402b40ed800212a2070c001036d037e000819c81b7000409740d3800204b2068c0010231033e0008114819b000408740cb80020422064c00101f5031600086fd16b9030e00080f08183000407740b7800219ba054c001015102ce00080de8163000406d40af8002034a056c0010a0101ae000806a8157000406840a580020302051c0010161028600080a2813b00041cb40978002027204ac0010065023600081168073000401c40878002021a041c001010501ee000807a80c700040314085800224da030c00100c10206000896c809300040244037800200da00ac001002901de000837280eb0004309400f8002003a01ec807146a3b9c01e806e80e723244bb814480e32d54768895102d5014e0298b5480df3b9c02d403f9b6e2d3c6e68027007d01a6147807680b707c41e387d080b32c34095814c80ab0ddc36a8279016d013674a8b531cfe1704403815e807b36dc0188807019209140af4009801226ea01dc4890e6e0b6c05b402980aa113a000c00116b5003652d816b12c500060008b4f03d200345a9818316aa2d5c543887d015900065a78b59084a138c000814f012900065a78029000201345ac84e3084a025450c8b51079e2d5a014cb59084a2d3c2718b57092e013438c80c30a862e8436e8b51037e001a000cb4f16b2138c2128ba10186150c5aa83610f6e001c0008b4f009a1b745ac842509c600a40f48ba116ae030c2a18095071e00f45aa83610baa) (ReplayFast.packedGroup 6 0x28d45a983f3010a005c5ac83031ec2373420b80ff1e9e22342858043012e201c00d8076804700745ab800316a22d3c00b808501862d640b280cf00d6008c008806680472d3c5a88b570486079c04d80571699006e05a8f610496006c00f86470119005e0388079005a33ec4c080bd07fa008c5a98b4d1d0237dc7a7803316862d641938097002e0056002800316ae3d842e880ff1da2014c3c0801480472d5c001806b00b100860018b5716a2033c014401d96ae02040014019804e01e400c401580ca001400a8002803335b414380bd112a225c5db87b31b99005607f805e801300045a8400380062d3404a4003804e017403c800500ca001c05a8b51001235fc155811b16b6011c7738dcd082e021c5aa809307de3b4c6fb8b4301fe00840f58015006a03f436c807f165e08340ea80f71dde023c4b183150046000c00c801b003a2d5c0178531103e248418488410c42187405488991e9e02fc499803a805f009c02e807916a23b4c6fb8009002a00d46bf82ab02362d0c07e8dcd082e178402782911e9e00c2011cb5700462d4400a83cf1649008e7a780b5000a009c0328b5100ba01e40048ed31bee005401a807f1afe0aac08d8b4301fa2cbc07b8dcd082e03fc0ea808f12c60c547b08100802b2d3c01081e516b600545aa402196aa008c5ad80210029008e05a8005004e0174032807916a23b4c00486d91ada00bc6bf82ab023637dc5a180fd165e03dc6e6841701fe07540478963062a3b9c1068eef1ec22d5c1e7804a8043009c03c8b4f00ba019400280b516a23d3c6e68417001235fc155811b1bee2d0c07f8b5b1dce3b4c000807f03aa023c284802100062d647b087cb01fa2cbc10680f71dde258c025402196a201940028079004e02d4003805d169e3d3c6e68417001235fc155811b1bee2d0c07f8ed3000201fc0ea808f0a122d6c5aa8023055e1f2c0a58f5f00420242025c0b51e9e01ec5ab402380f2009c02e8065000a02d45a880091e9e373420b8d7f0556046c6fb8b4301fe3b4c000807f03aa023c2848ee701fa2cbc10680f71dde258c01d8933009611aa004cb5b008e2d5c0118b53019e2d4436c852300de00e405287210011008e03c800716a237dc011807f006a0abc0438b55008a01345a7800716aa022c5ad871513722d62026c0eb169a28ac19840359ada0332011c0b500ca2d3c0038b5b1bee00cc5a18ee71da62d540ea8b5900462d5c02a896300b61f444038efb1dfa3a044db804d0826092c034808b0e2a26e401a40698ad62d4202ac065016a00140138b5100f23b4c6fb8033168607547b08b571b9a105c07f808f1e9e14240808f711ee6201453c856b00ca001403c8027016a2d3c0038b5100462d5c7b08f4f1b9a105c5ad8df700662d0c07f8ed303aa023c28481011ee22d647b98463100a0e0477380550d4a24cc7778acb100e3a040268b41049229e45aa808b0e2a26e440f86d904b101365a88b4f16ae033c5ad804716b2059436c881f016202cc5a683c50cb61aa4037402380ca01e40138005016a3d846e684171bee00cc5a180ff1da607540478b971dce01342d5896316ae3bbc18a805512663bec77e8113137a1bd47a78100804302d4773801d004600842098b41026900c603c80b516a6170473f889700622d0c0398065000a02d4597820d01ee258c034803a811b2d04046408796a21b640038b5101762d3441f800701762d341388087000e2d4405d8271145618c4134409996b601de03b806b00b101de03b8e81009201c202cc0cf008e01ba024c00500f2009c67d80971b9a105c6b68287017a046c02480ff0ba2014c0028b51016a0194003802700f22d3c7738cfb012e201c1e78d6d009228d46e68417050e02f408d80ff01f22d3445e80bb07e6024c02c8b51169e001c40f86d907e60e0449287390926114c44c8487074e24e202cc1450a12016405a807900ca00645928df7023e023202cc08d02be3dc47b98b2512c623bc08e803b0a62016415682b31bee295448381950111025e03c8d6d01f201fc6fb407196a220fc36c80aa80a7001403280b51da228d477380a7100e142403880e712c6201401d838100a501de5a886d900ee20fc055407796a2001403c802700ca001c6e684171bee00cc5a180ff125201141578081010a1b641f98047169a02ec4588925019601dc5a880cf00d61db203bce81114e28d41a3823b01d61edc0018ed113562e0c43180f080df2d4436c80cb0ed9019e5a8842b12f60904057404980f2260405e8897168637da023cb51009220fc02380aa806b2d4454383cf092600d2024c079005a01745a88065000a02d40088b55169a37dc67d8981017a01246b680cd112e2d0c447817d1dce3b4c5ab8f4f16b23d8403b808f0a12373403f87b30096019c00b8d7f01fa2cbc106806f1dde258c03dc05514b624cc2a980d880cf001403280b5172e3b9c5a98e7f00ce17044038efb1dfa044c358808c80ef0014032802d00f237dc56d81d5002e0542025cb51079e2d5a024cb4f00222d5400a87cb16b1011e36c8b50806f2d44515867100d6004a019c079006500560038b4f055e024c0458046802300442df8b56802301e46fb801100662d0a008c00716a2004405d8b4d107e15d413880150dbe1b64318845a8023001405a802d000e01e40138065006e3b440eb8df71b9a)) (q (ReplayFast.packedGroup 5 0x205411d4003800602dc5ab4005800e00a40198031000a2d5c1e78b50800b00147b980090016292c5ab400b804e0104005854f0142000a005c62516a100264318b56800b000467d8011012e0024740803900da017c6e6800500f20222002cf611afe002c03089bb112e00146b68b890bc23d3c01f804b020201146fb805d00ca00f2004c0470041001e003804f00b22d5a003cb59008e00747b08001001e3d3c5a98e8100a607ec0244001801e011c7a78b591ec2000400e8007008e0004021806f00ce0152003cb5300a607ec03b4001808e00bc0148033009a000402180370f262d42000c0010022011c01780290066013407d800f00ea35fc0058061023600640028f6116b201ac7a78b531d0201dc02d80391456007c40a8ee709d6058401180071002000a003c04b106e22bc05a800d000500060088d7f00c2046c01780471bee001c000806300e200ec120804300a1001e0088d7f00c2046c0078df71686002c0238f4f000e011c010400796a63a0402b8009002a2d445a7802b000d01460078df71686006c00980111afe002c7a78b531d0200b400a805101162d3a028c07b000e01740288b4e80f703ac003406b80f63a040358009802237dc004807080f7011c0104077800602645ab4049800601245ab406380c62d4203ac0d7000501ce0b68006800300045a8404180822d42038c07900fd01be00180f516a101b602e816e801701e40054005800a03fa035c065100d01a600185bf16ad019e0678b5680c301e4155405f80ca2e5a02dc0651469015e4538006803b2d3c001801d0309015600e80af16a1014e00e80ac809f01ac001404d80fa2d42025c0b50a11011605a8962808719c45a8403b813a2d5a01cc5d1000500de01c8b50806b1b645a8403381062d5a018c81f16a100be41f8b50805b0114003402980c22d5a013ca4716ad008e00e807480370abc003401787e6001a009c0bb000d003e5a8800316ae003c5a98b4d107e15d40678036801f01e4013801119f226ec6e687b3001e28546fb400f800a009c03c806516ae000c0088d7f055633e44dd8897169a37343d98bb7001e033c7408a351456021444689d1001603fc7b08b591e9e201c00d8098801f001c5a88047169a20fc2ba8013001e01f436f8a2b0a9618c40514013803a2d445ab8b4d145615d441f8047015a018400984f08023001c0168b4f000600745a88023002e2d642138b53085220b404280c302ca004412181e700da026c0f68b4d00520a0c3b880aa8023001c00e800300462d4c0428b59002e25ec38a80290022019a014c00500f2009c003806516ae000c67c8b4d1bee00cc5a180231d02) (ReplayFast.packedGroup 1 0x2d6c034800f000a37dc008800119f626ec0238071002e006c016807316b200d46bf8061112e004c01080cb00ae014412081890076000c012801d03d6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x440008080000040a0002000000004000010084004000420000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x440008080000040a0002000000004000010084004000420000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x440008080000040a0002000000004000010084004000420000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 58, 74, 86, 91, 100, 122, 157, 173, 175, 182, 207, 215, 230, 234] 0x440008080000040a0002000000004000010084004000420000000000000 hsat ?_ (by rfl)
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
    exact (j9.mp hpred)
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
    exact (j10.mp hpred)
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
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
