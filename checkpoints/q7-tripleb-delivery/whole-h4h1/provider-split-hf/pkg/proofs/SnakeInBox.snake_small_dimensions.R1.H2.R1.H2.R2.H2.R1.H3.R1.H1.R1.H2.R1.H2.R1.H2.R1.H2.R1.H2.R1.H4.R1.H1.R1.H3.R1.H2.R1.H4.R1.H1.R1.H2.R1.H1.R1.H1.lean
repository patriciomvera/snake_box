import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2b7)) (leaf 0x1de2fc5782f)) (.fork (leaf 0x1a21c42884d) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ae34c4b857)) (.fork (leaf 0x104a07) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1c632c61883)) (.fork (leaf 0xee1bc33847) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1e634c59873)) (.fork (leaf 0x10f19b) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1822e45b8b5)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1d239464869)) (.fork (leaf 0x16224447889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1be33c6584f)) (.fork (leaf 0x1021c437851) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x11620c05803)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x16a2cc52835)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19623c45883) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x19e3346588b)) (.fork (leaf 0x1d61ac2582b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1822f45d8ad)) (.fork (leaf 0xfe17c2b84f) (leaf 0x122894))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1da3ac728ad)) (.fork (leaf 0x16e2644b893) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ea1d439835) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d62b45588b) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(start h 3 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 90 [89, 82, 26] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x16e2d459893)) (.fork (leaf 0xbe1642b847) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1c23746a8cd)) (.fork (leaf 0x12622c41803) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d21a433829) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14227c4d81f) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1722d44c839)) (.fork (leaf 0xba1542681d) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1d638c658ab)) (.fork (leaf 0x1a626c49883) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c2344678cd)) (.fork (leaf 0xf61cc31833) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xba1540e815)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x16e2cc53897)) (.fork (leaf 0xf21642a849) (leaf 0xb8569236))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1d2394718c5)) (.fork (leaf 0x13e2444788b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xde1ac3384f) (leaf 0x12b826))) (.fork (.fork (leaf 0xd613425843) (leaf 0x4f01e)) (.fork (leaf 0x14227c48821) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1c61ac33863) (leaf 0x124898))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1101ef)) (.fork (leaf 0x1722644b889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1ea3746a855)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xee19c2b847)) (.fork (leaf 0x17a2c45682d) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1622bc56831)) (.fork (leaf 0x1aa15422815) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021fc3d877) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ba2844e81d) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xfa1742d84d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1da3ac6586b)) (.fork (leaf 0x12e25449883) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1de33c4784f)) (.fork (leaf 0xf61d439863) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x10f1a5) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ea2f45a835)) (.fork (leaf 0x1b21842c857) (leaf 0xb4561234))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1d6394718a3)) (.fork (leaf 0x19a2744888d) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ba344668cb)) (.fork (leaf 0x1da1b42682d) (leaf 0x12a824))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1822844f89d) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1021842e851) (leaf 0x123896))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1b2354698c5)) (.fork (leaf 0xee1cc33857) (leaf 0x106605262))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xea1cc1a833)) (.fork (leaf 0x1d62ec558a3) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1762dc598a3)) (.fork (leaf 0x1ae17c2b817) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19224444809) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1a232462889)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x13e26c4781f) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xbe16c2b84f) (leaf 0x121812))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x16a25449815) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e234467891)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x130830))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xba16c0e81b)) (.fork (leaf 0x1722c454889) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ee2dc53837)) (.fork (leaf 0xf617c2d84b) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19e27c4780f) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1a233c6588f)) (.fork (leaf 0x1de1bc3384f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x72064)) (.fork (leaf 0x15629451883) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xde1a433863) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x10413f) (leaf 0x1ea3cc69873)) (.fork (leaf 0x13e2744d893) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1ec3985b) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x20238440861)) (.fork (leaf 0x1de2c45788f) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2bf)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x1aa1642a845) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021f43d83d) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1aa334628c3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ba2744d81d) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1722dc5a839)) (.fork (leaf 0xc21742d81d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1de3b4758ab)) (.fork (leaf 0x16228448889) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1de37c678c7)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x12222408809)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x17a2e45a835)) (.fork (leaf 0xb215c2a819) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x202384688a1)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d633c658c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023f4768bd)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1be17c2b81f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1e635469893)) (.fork (leaf 0xf21dc39857) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xda1ac1682b)) (.fork (leaf 0x1d62ec578ab) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(start h 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 55] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1ae1642b847) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ba3546689d)) (.fork (leaf 0x18624c41803) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1111c7)) (.fork (leaf 0x1d61ec3686b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x109145) (leaf 0x1f23dc798b7)) (.fork (leaf 0x17e2844f81f) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x17e2ec598ab)) (.fork (leaf 0xc217c2d857) (leaf 0xca58d240))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1aa2644a893) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c2344678c9)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xbe15c0f817)) (.fork (leaf 0x1722a453889) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xf617c2e85b) (leaf 0xba56d236))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1da394628a5)) (.fork (leaf 0x19e27c4788b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xde1ac2782f) (leaf 0xf15db256))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x6604c)) (.fork (leaf 0x1c22844e891) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x17e2ec5783f)) (.fork (leaf 0xe61ac31843) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2023c4778e9)) (.fork (leaf 0x1b22644a889) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021e434859) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1da2b45282d) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3603c0600b115c2b054030)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1b235464859)) (.fork (leaf 0x1021fc3785f) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ca35462845)) (.fork (leaf 0xf21a433849) (leaf 0x12789e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1f22e45b839)) (.fork (leaf 0x1ba1742d81d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1de3ac7186b)) (.fork (leaf 0x13625c49883) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1e61d439833) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16e2a4538a3) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17e2e45b8a7)) (.fork (leaf 0x1b21e42c857) (leaf 0xb6565234))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1e63ac718c3)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1da3446688d)) (.fork (leaf 0xe21bc3384f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x5)) (.fork (leaf 0x1c22844f899) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1de3ac678af)) (.fork (leaf 0x110197) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ba3646a895)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x20230440841)) (.fork (leaf 0x1121ab) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 88 [87, 86, 84, 96, 120, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(bitC h 20 1 2 (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e62dc598a3)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1c237c6789f)) (.fork (leaf 0x11e23445883) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1d234464889)) (.fork (leaf 0x1d61ec35863) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x112a23)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xbe16c2781f) (leaf 0xce595242))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1aa2d44c895) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c234466891)) (.fork (leaf 0xf21d439835) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1422741081d)) (.fork (leaf 0x1762b4558a3) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e23a4728a9)) (.fork (leaf 0x11018f) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1be3446784f)) (.fork (leaf 0x108a0f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x2402803004003004)) (.fork (leaf 0x1c629c51883) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1a631461883)) (.fork (leaf 0xde1a433827) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1762744d88b) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ee3646b857)) (.fork (leaf 0xf61cc3585b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023e440879)) (.fork (leaf 0x15e29c4782f) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2bb)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0xea1642a845) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1021f43d86d) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x13a26c4681d) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1722dc5a899)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x11e88c))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x14224446889) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1de33c6584f)) (.fork (leaf 0x1021c434851) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x14620c11803)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x17a2e45a8a5)) (.fork (leaf 0xb215c2a849) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x116a2b)) (.fork (leaf 0x19626c45883) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1d6334658c3)) (.fork (leaf 0xe21b43582d) (leaf 0x1298a2))) (.fork (.fork (leaf 0xa212423809) (leaf 0x10ea1b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1be17c2b84f) (leaf 0xd159b244))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16e27c4c897) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1d42a835) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xee19c1b827)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(start h 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1762d4598a3)) (.fork (leaf 0xbe1642b817) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1c23746689d)) (.fork (leaf 0x18622c41803) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ae31c61847)) (.fork (leaf 0xf61b435863) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x103145) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17e2844f897) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x17a2ec5989b)) (.fork (leaf 0x1ba1742a81d) (leaf 0x120890))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1d638c5586b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1a233c66891)) (.fork (leaf 0x1e61ec39833) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xea1541a815)) (.fork (leaf 0x1131a7) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x16e2cc4b837)) (.fork (leaf 0xf21642a819) (leaf 0xb956b236))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1d2394628a5)) (.fork (leaf 0x19e27c4888f) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1de1bc35867) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x5b036)) (.fork (leaf 0x1c22844f821) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xe619c31823) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1131ef)) (.fork (leaf 0x1422644a889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021e43a859) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc214427849) (leaf 0xba16c2684b)) (.fork (leaf 0x1da2f4568a5) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1622bc48831)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1c23646a899)) (.fork (leaf 0x1021fc3d85f) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ca354668c5)) (.fork (leaf 0xe21a433829) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x17a2744a81d) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1f22e45b899)) (.fork (leaf 0x1ba1742d84d) (leaf 0x11f88e))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1de3ac718cb)) (.fork (leaf 0x16625449883) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1e61ec3a873) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x13a2340e80d)) (.fork (leaf 0x1161a5) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1722dc598a7)) (.fork (leaf 0x1b21642b849) (leaf 0xb5563234))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1e6394718c3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba3346584d)) (.fork (leaf 0x10716d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14227c4e821) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x17a2d45689d)) (.fork (leaf 0x1021842c821) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1aa34c62855)) (.fork (leaf 0x1ee1dc39867) (leaf 0x107607262))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1722d41c835)) (.fork (leaf 0x1d62ec5582b) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 88 [87, 72, 24] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 91 [92, 89, 83] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1151dd)) (.fork (leaf 0x19226444809) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1d232462889)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xbe16c2b81f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x16a2744c895) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1a233c48851)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1762bc568ab) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xf617c2d81b) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1a233c6388f)) (.fork (leaf 0xfe1bc2782f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2102202402803004)) (.fork (leaf 0x15629c51883) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x18e31461883)) (.fork (leaf 0xd219c31847) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x17627c4e89b) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1be3646b857)) (.fork (leaf 0xfe1ec3985b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc214426849) (leaf 0xee1cc33863)) (.fork (leaf 0x1de2fc578a7) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0xea15422815) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021f43a83d) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ca354628c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1422744681d) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1822e45b899)) (.fork (leaf 0xfa1742d855) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1a22c448889) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1de33c6384f)) (.fork (leaf 0xee1d439863) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x15222414809)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x17a2d452835)) (.fork (leaf 0xc21642b849) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19a2744688b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d633c6584b)) (.fork (leaf 0xe21b42682d) (leaf 0xeadce252))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14227c4e899) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1021842f851) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1da3946686d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1dc39867) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1622bc1882f)) (.fork (leaf 0x1d62bc5588b) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 90 [94, 82, 26] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1e62d4598a3)) (.fork (leaf 0xbe15c23817) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fa3746a89d)) (.fork (leaf 0x13224444809) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b232463889)) (.fork (leaf 0x1d61b43582b) (leaf 0x128820))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1be27c4d897) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x17e2ec5589b)) (.fork (leaf 0xc217c2d81f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1aa2744a893) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c234467891)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xee15c1b817)) (.fork (leaf 0x1622a452889) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xba16c2581b) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1be344678cb)) (.fork (leaf 0xfe1bc3382f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x6a054)) (.fork (leaf 0x1c22844e821) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x2c43883906a0c818c21022) (leaf 0x12581a))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1ee3d479873)) (.fork (leaf 0x1b22844c889) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021e42c839) (leaf 0x133836))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1b23542c855)) (.fork (leaf 0x1da2f45682d) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 45 [46, 37, 13] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(low h 49 [50, 53, 57, 33, 17, 113] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f23646a859)) (.fork (leaf 0x2022043c871) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ae324638c3)) (.fork (leaf 0x1d21e434867) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1f23d4728b5)) (.fork (leaf 0x14227c4d897) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xc21742681d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1a625c49883) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1e61dc39863) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xde13c1780f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ee2e45b897)) (.fork (leaf 0xc21642a849) (leaf 0x11b806))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1e63ac71863)) (.fork (leaf 0x10f18d) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1da3746684d)) (.fork (leaf 0xe21bc2782f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x7)) (.fork (leaf 0x1822844f891) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1822fc5d89f)) (.fork (leaf 0xd619c31843) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1de33c5786f)) (.fork (leaf 0x13225c4a889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1b235462895)) (.fork (leaf 0x1ee1dc33857) (leaf 0x10960b264))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xbe15c27847)) (.fork (leaf 0x15a2ac5282d) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 89 [90, 91, 93] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e62ec598a3)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1be35c6789f)) (.fork (leaf 0x13623c45883) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x19e334658c3)) (.fork (leaf 0x1d61ac3182b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17e27c4781f) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xfe17c2d81f) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1aa2744a815) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e234466891)) (.fork (leaf 0xfa1d439835) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x7a0d416825)) (.fork (leaf 0x1762b45588b) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f23a4728a9)) (.fork (leaf 0x12223c46889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1de3446784f)) (.fork (leaf 0x1021c43786d) (leaf 0x12d82a))) (.fork (.fork (leaf 0xa213425845) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1c62cc51883) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1c631c61883)) (.fork (leaf 0xde19c31827) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1e638c69873)) (.fork (leaf 0x17627c4d88b) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ee35c698c7)) (.fork (leaf 0x102a03) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x2023fc4087f)) (.fork (leaf 0x1de2fc5788f) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2b9)) (leaf 0x1de2bc4782f)) (.fork (leaf 0x1a214426811) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1be35c63857)) (.fork (leaf 0x1021f43d875) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1c634c61883)) (.fork (leaf 0xde19c23827) (leaf 0x12689c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x11e80c))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1d239454869)) (.fork (leaf 0x1a224447889) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1de33c6588f)) (.fork (leaf 0x1021c436869) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xda13425845) (leaf 0x12620c09803)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ea2d459835)) (.fork (leaf 0xc21642b855) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1be33c4f85f)) (.fork (leaf 0x15626c45883) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x19e3346584b)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x129822))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023e47a8b9)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1822f45d89d)) (.fork (leaf 0xbe15c2781f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ae2644b893) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21d42a835) (leaf 0x103e00260))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xde19c17827)) (.fork (leaf 0x1762bc558a3) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(start h 4 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 90 [89, 122, 26] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xee17c2c857) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1c23746a89d)) (.fork (leaf 0x14622c41803) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x19e31c61847)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x102145) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14227c4b88f) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x17e2f45d8ab)) (.fork (leaf 0xfa1742a81d) (leaf 0x120810))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1d638c6586b)) (.fork (leaf 0x1a62cc49883) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e2344678cd)) (.fork (leaf 0x1e61ec39863) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x13a2540e815)) (.fork (leaf 0x10d1a7) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x16e2cc53837)) (.fork (leaf 0x1b21642a849) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1da3a4728a5)) (.fork (leaf 0x15e27c4888f) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xde1ac3382f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x5702e)) (.fork (leaf 0x1822844f821) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe619c31843) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1121ef)) (.fork (leaf 0x1b22644b889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ba3544a855)) (.fork (leaf 0x1021e43a869) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xa213c2684b)) (.fork (leaf 0x17a2b45288d) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 93 [94, 95, 85] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1622bc54831)) (.fork (leaf 0x1aa1d42a815) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021fc3d86f) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ca354648c5)) (.fork (leaf 0xe21a433849) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x13a2544681d) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1722dc54839)) (.fork (leaf 0xba16c2681d) (leaf 0x11f80e))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1da3ac5586b)) (.fork (leaf 0x13625449883) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xf61d439833) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xda17426845) (leaf 0xba1340e80d)) (.fork (leaf 0x1111a5) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xf21642b849) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1d639471863)) (.fork (leaf 0x19a2b44888d) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x19a32c6284d)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023fc778df)) (.fork (leaf 0x1c22844f89d) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1021842c851) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1e23bc758af)) (.fork (leaf 0x16e27c4b817) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ba35469855)) (.fork (leaf 0xee1cc33837) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xee1cc1b833)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1762dc59893)) (.fork (leaf 0x1ae15c23817) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0x15226444809) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1b232462889)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1be27c4d81f) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xfe17c2d857) (leaf 0x121892))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1aa25449815) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e234467851)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1308b0))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1d22e454889) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xbe16c2581b) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19e2bc4780f) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1de344678c7)) (.fork (leaf 0x1de1bc3382f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x79072)) (.fork (leaf 0x16629451883) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x2023045e8a1)) (.fork (leaf 0xee1a433863) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x10813f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x13e2744d88b) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1b235c69857)) (.fork (leaf 0xfa1ec3585b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xde1ac33863)) (.fork (leaf 0x15e2ac4782f) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 45 [47, 37, 13] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x63e)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x1aa1d42c855) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021f43a86d) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ca334628c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1422744a81d) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1822e45b8a9)) (.fork (leaf 0xba16c2a84d) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1de3b47586b)) (.fork (leaf 0x1a228448889) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1de33c6388f)) (.fork (leaf 0xf61dc3a873) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1322240c809)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17a2d452895)) (.fork (leaf 0x1b21642b855) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19a2444688b) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1d633c6588b)) (.fork (leaf 0x1da1b43584d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023f46e8bd)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x10aa13) (leaf 0xd259d338))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1da394668ad)) (.fork (leaf 0x16e27c4b893) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1e635c698c3)) (.fork (leaf 0xf21dc39837) (leaf 0x105603262))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1622b41882d)) (.fork (leaf 0x1762bc5582b) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(finish h)⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1762d459833)) (.fork (leaf 0x1ae1642b817) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ba3546685d)) (.fork (leaf 0x18628c41803) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1a232463889)) (.fork (leaf 0x1d61b43584b) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x10c145) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x17e2ec5989b)) (.fork (leaf 0xc217c2d84f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16a2744a893) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1a233c64851)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d22a453889) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17e2dc53837)) (.fork (leaf 0xf61742d84b) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfe1bc3384f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x6704e)) (.fork (leaf 0x1822844e821) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xe61ac31823) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1722844c889) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021e434839) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1a233c2884f)) (.fork (leaf 0x17a2b44682d) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x10e1b1)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1f23646a899)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x19e324638c3)) (.fork (leaf 0xf21a433829) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1822e45a8a9)) (.fork (leaf 0xc21742a81d) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1de3ac658ab)) (.fork (leaf 0x16625c49883) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf61dc39833) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x1b21642b819) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1e63ac718a3)) (.fork (leaf 0x10e18d) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1a23344684d)) (.fork (leaf 0xe21bc3382f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x85)) (.fork (leaf 0x14227c4c821) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1822fc5d8af)) (.fork (leaf 0xe61ac33863) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1de3ac5786f)) (.fork (leaf 0x114197) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xee19c2b837) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xba15426845)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(bitC h 23 1 0 (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e62dc59893)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x13623445883) (leaf 0x117e2844e)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1d236464889)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1141f7)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1be17c2d84f) (leaf 0xced96242))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1aa2d44e895) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1c234466851)) (.fork (leaf 0xfa1d439855) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x14227c1081f)) (.fork (leaf 0x1d62b4558a3) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e23a472869)) (.fork (leaf 0x11318f) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de3446788f)) (.fork (leaf 0x10a16f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x10114b) (leaf 0x640a813024043084)) (.fork (leaf 0x1c62ac51883) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1a631c61883)) (.fork (leaf 0xde19c31847) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1ee3cc59873)) (.fork (leaf 0x17627c4d893) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1be35c69857)) (.fork (leaf 0x2f43e83f07c0f61c83503a) (leaf 0x10de14266))) (.fork (.fork (leaf 0xc214426811) (leaf 0x2023f44087d)) (.fork (leaf 0x1de2bc5382f) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 29, 125] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2bd)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0xb215422815) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1ee35c63857)) (.fork (leaf 0x1021f43d85d) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ca324628c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x17a2744d81d) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xc21742d84d) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1101e9)) (.fork (leaf 0x1a224446889) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x19e32c4784f)) (.fork (leaf 0x1021c434831) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x18620c21803)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xf21642b855) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023846e8a1)) (.fork (leaf 0x1962ac45883) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1d63346588b)) (.fork (leaf 0xfa1b43582d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xb212423809) (leaf 0x110a1f)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xfe17c2b81f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1e6354698c3)) (.fork (leaf 0xf21dc39867) (leaf 0x131832))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x620bc1682b)) (.fork (leaf 0x1762bc5588b) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(start h 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1762d459893)) (.fork (leaf 0x1ae17c2c857) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x14624c41803) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0x1d61b435863) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x107145) (leaf 0x1f23dc798d7)) (.fork (leaf 0x17e2844f88f) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x17a2ec5589b)) (.fork (leaf 0xfa1742681d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1d632c5586b)) (.fork (leaf 0x16a2644a893) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1a233c66851)) (.fork (leaf 0x1e61cc31833) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1622a453889) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1ee2dc59837)) (.fork (leaf 0xbe1742d84b) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x15e27c4788b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfe1bc3582f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x5d03a)) (.fork (leaf 0x1c22844e899) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1c61cc33863) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x114a27)) (.fork (leaf 0x1722644a889) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021e43a839) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe214427849) (leaf 0xbe16c2784b)) (.fork (leaf 0x17a2b45282d) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 45 [46, 47, 37] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1622b448831)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1c23646a859)) (.fork (leaf 0x1021fc3d83f) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ca33462845)) (.fork (leaf 0x1d21c434867) (leaf 0x12781e))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17a2744681d) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1722dc4c839)) (.fork (leaf 0xfa1742d81d) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1a625449883) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e61d439863) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xda1341680d)) (.fork (leaf 0x15e2a4538a3) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1722dc59897)) (.fork (leaf 0xf21642b819) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1e6394718a3)) (.fork (leaf 0x3183305609c11a2284200c) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1a23346288d)) (.fork (leaf 0xe21bc35867) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023fc60881)) (.fork (leaf 0x1822844f899) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x10218428821) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fe3bc758af)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ea35469855)) (.fork (leaf 0xee1cc2b837) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1722dc1c837)) (.fork (leaf 0x3542e8570ac1562884502a) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 88 [86, 72, 24] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 91 [92, 89, 75] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 70 [69, 66, 78, 86, 102, 6] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 69, 21] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1762dc59833)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1922a444809) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1b234464889)) (.fork (leaf 0xf61ac3182b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x13e25c4781f) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xfe17c2d84f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1aa2744c895) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1a233464851)) (.fork (leaf 0xf21d439855) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1d62bc568ab) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xf616c2581b) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1de37c688cf)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x610a212422843084)) (.fork (leaf 0x16629c51883) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x19631461883)) (.fork (leaf 0xde1a433847) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1762744d893) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ee3646b897)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2023c440871)) (.fork (leaf 0x17e2bc5382f) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 89 [91, 93, 25] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1622bc56891)) (.fork (leaf 0x1aa1d42a845) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1aa334648c5)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f23d4798e5)) (.fork (leaf 0x17a2844e81d) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1822e45b839)) (.fork (leaf 0xba16c2a81d) (leaf 0xc4581300))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1da3ac658ab)) (.fork (leaf 0x340580a012223846010) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1de37c6784f)) (.fork (leaf 0x1e61dc3a873) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x19222424809)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17a2d44a835)) (.fork (leaf 0xc21642b819) (leaf 0x11a804))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d6394718c3)) (.fork (leaf 0x19a2b44688b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1a2334658c5)) (.fork (leaf 0xfa1b42682d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x14227c4e891) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1021842f821) (leaf 0x123816))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xfe1dc39857) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x720dc1a833)) (.fork (leaf 0x1d62bc5582b) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 90 [94, 74, 26] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1e62d459893)) (.fork (leaf 0x1ae17c2b847) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fa3746689d)) (.fork (leaf 0x15224444809) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1d232463889)) (.fork (leaf 0x1d61bc35863) (leaf 0x1288a0))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x13e26c4b81f) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1762cc5589b)) (.fork (leaf 0xc217c2b84f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c234467851)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x4207c0e81b)) (.fork (leaf 0x1d22a452889) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xf61742d81b) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x15e27c4780f) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1de344678cb)) (.fork (leaf 0xde19c2782f) (leaf 0x12c828))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x6d05a)) (.fork (leaf 0x14e29451883) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x17e2dc5789f)) (.fork (leaf 0x10a163) (leaf 0x12589a))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1338b6))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1b235c2c857)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 45 [46, 61, 13] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x16e2d4598a3)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1b23544c859)) (.fork (leaf 0x20220438841) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d21a433849) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x14227c4d88f) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1722d454839)) (.fork (leaf 0xfa1742a84d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1de3ac5586b)) (.fork (leaf 0x16626c49883) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1a233c668c9)) (.fork (leaf 0x1e61dc39833) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x7a0d40e815)) (.fork (leaf 0x16e2bc53827) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x17e2dc59837)) (.fork (leaf 0xc21642a819) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x11518d) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfe1bc35867) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xb613425843) (leaf 0x87)) (.fork (leaf 0x1c22844f891) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1822fc5b89f)) (.fork (leaf 0xd619c31823) (leaf 0x124818))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1422644b889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1ea3746a895)) (.fork (leaf 0x1ee1dc33837) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xde19c27847)) (.fork (leaf 0x1da2b45582d) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 89 [90, 91, 81] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e62ec59893)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1be35c6785f)) (.fork (leaf 0x15623c45883) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1d633c668cb)) (.fork (leaf 0x1d61ec3582b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023e47b8d9)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1be17c2d81f) (leaf 0x122814))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1da3ac728cd)) (.fork (leaf 0x13e2644b893) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1a233448851)) (.fork (leaf 0xea1cc2a835) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x15a29416825)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f23a472869)) (.fork (leaf 0x14224447889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1a233c4784f)) (.fork (leaf 0x1021c437869) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1a632c61883)) (.fork (leaf 0xce18c23827) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1e638c59873)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1ee35c69857)) (.fork (leaf 0x10317b) (leaf 0x10e615266))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17e2bc4782f) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x233447386f51169088e1118b62864711e45b74321964e2cb45bf431f96d626546198992863b245458a8a6c862f142c5f0850c861b2b1456c893f15590c2e5b5830917be0f42184c3d516d50c1e41a8b72860b16b45b9430196c606542b1820885e70da417942ff832a141217ec449088a069a10ec21d16c50bee4d2899f03510be62e985a885eb283417a42f796de124c23d42f5942206a2179c36103450bc65b285d701720a5a177cbd510a50bb62eb85a885d72d941508bc505390ba64cc8b6a85cb1284171c097021908e65b7836304710b861ed83e1034d0b767fd900a842f085c73442db842e399a166c2171cc90b2610b8e62857f085c73041dd83ba35ea15cc1dd1af10ade0ee8d76856707746ba42af83ba35ca0ccc1991ad90a8e0cc8d6a852b06646b442938332359a148c1991ac907860f08d4e851f07846a6428d83c2352a145c1e11a910a1e0f08d46850b002c69f4281842233a2136c21119cd09a61088ce484cf0844671425f83ee331a0ffc1ff196d096e0ff8cb4840b08146544225840a329a0f9cc99044a07cc6454257844a321a12acb5b0cad01865ae806084a712545b7424992322dc211cc48b08f508d65b1880b180e202210cc33f0799085e72e80011cbd082610c8b6283fb025c04641f994b2296c0d241f5873a01541d240a78d7a029c5b640bf8da602fc5b241e19a8606bc6a241999ac2358c0cbc1970f3e06645b24197832e2d8a0efcd51177e354a0eecd6f037635c20edcd2f1a5a2ee4681400b801634a468b400b846a077c1088ceb041a33741048ccd03fe32f40fe81dd03c207d40fc81db001640248038c4c8017002c62d41db83b631a20fcc1f918e507d60fa8c8083c3078464841dd83ba32820fec1fd195d077e108820d03ee07fc1028cff1a0233bc6748cd919b633446648cb71952085c0f981df1912322c6428c79027231da10bcc99192a085a11ac211041a07dc6898d151a0608c467d8ce919b6331c65f8ba3198108c66818ced176633ba112c22518ea06ac63b422583be31e210bc72b16c1084666f81b119c108360fb8209199507de106821103ee07cc0ef8c9b193a32546448c8b190a31e409b8c7684230814655420d83fe32e2104c209040a07f4656420983fe32ea102cca3000632920ffccb1035a32ca0fec1dd03ee327a0eec1e103ba323a0f0c1f503c231fa0fac1f903ea31c20fcc1f903fa401c8028c4a83fb002c62c41f983b6319a0fbc1dd03e632320eec1e103ba31f20f0c1f503c231ba0fac1f503ee40148018c4883ef002c62b41f583b631920f9c1dd03be31ea0eec1e103ba31b20f0c1e103e6400c8008c4683e7002c62a41e183b6318a0efc1dd18d6077c0f08fff1ffa310a0f0c00b18a1077e0ed8c5e83bb07740ef90011ffe31120efc00b18a5077663081db96ba3172005cb59189d00260048bfd001507660048bfb0015073e0048bf90015072e0048bf7001507160048bf10015001e0048bd9001500160028b8f000d06ee0028b8d000d06c60028b8b000d000e0028b89000d00060008b87000506be0008b85000506b60008b83000506ae0008b81000506a65af8b5b16f5069e5ae8b5916f106965ad8b5f16ed068e5ac8b5d16e906865a4800a833f2cf4005419d9276001a0cdc939000d05e649b800682ef24bc0034175925a001a0b9c92b000d05c63d7800682df1eb4003416d8f56001a0b5c7a7000d05663be800282af1ddc00141558ee6000a0a9c76f000505463768006829f1b8c003414d8dbe001a0a5c6a3000505263508002828f1a7c00141458d36000a0a1c695000505063468006827f1a24003413d8cfe001a09dc641000504e631d8002826f18e40014135800e18dc0024133800e18d40024131800e18cc002412f800e18c4002412d800e18bc002412b800e18b40024129800618ac0004127800618a400041258006189c00041238006189400041218006188c000411f80061884000411d8c2e002208dc6150011046630980088213184400441078c120022082c6070011040e2f68008820317ac00440ff8bc6002207ec585001103ee2c0800881f315f400440f589ae0022073c4d500110396267800881bb0d5400240db86a6001206cc3510009035e1a7800481a70d3400240d186960012067c349000903361a2800481970d0c00240c9861a0002063c30900010316183800081870c1400040c185fe002205ec2f9001102ee0d88004816f06bc00240b5835a0012058c1ab000902be0d480048153069c00240a5834a0012049c1a3000902460d080048117067c002408982f20002043c177000102160b98000810705c4000408181a6001203ec0d1000901ee067800480f3033400240778196001203ac0c9000901ce063800480e30314002406f81860012036c0c1000901ae045800080d3021c0004065810a0002031c0810001017603e800480b701ec002405980f2001202ac0770009014e03a8004809f01cc002404d80e20012023c06f000900c60368004805f01ac002402d805e0002015c02d000100a60158000804f00a40004025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x34b43ad815f0a21186e21d8be10879186603c806d0871185e037807d087118560f48bbd03d5184e2d68b728c2322d45b340d583620352307c80716c518364058b628b5316a45b945b38b662dca305c87d16c9182643b8b648c0f20245b14415882a2db2302c0011209180e5378b708c03264c5b541d983b2183a241c48316dd17fe2408b6e8bfb11fc5b745fb916e2d9a2f7c8b316cd17b60d886ee8bd727a45b6430f80020c3a2f4c0030d1d179e4cd8b6a8bcb26545b545e3932e2daa0bdc1af02f5105e20b8b6c883310645b6441d883a2db226cc1c509b1106e20d8b6c8bbf06b40464033835600ca10fc21f16c506ce0dd81b28437086c5b1407f800601fa2eac19716be1e82181c1af0efd0a6e14d8b64853b0a745b2429985322d92003c00706050a7e14f8b64879f0f3c5b545cf94e22dc22e5ca7316e1170653a8b7087af0f5c5b543cd879a2daa2ddcb0916e516de45c8b668b6329ac5b845af96162dca2d5cb0516e516762d58b728b331d145b04589835a1a922c3c74916c1161639f8b608b071d1c5b045818e822d822bfc8bb16cd15f63a18b608af322d45b3451991622d9a289c0090c350a36289851916f909a65b88acb08860f42102c28d04d234dc69c81db1a2e347468382050ad733b467780e381c62dba134c2691a2d157e5b388b28aaf176c0ca81dc8aab36c44088db28aa70bf420f431d863a2dc22a5ca1514362dfa2a2c05b034d15065588c351551135626a8c9684d309a469044c7898e3f3a29bc4c71f99130e2618cc2897b12f4669405d808201741cf42f986c60d9c1ad82f9155114ce7d485711f550f8e76983e31da912e60d684b88a5f380c4448e048a5b3c4c5098f1481a30e74068839e8a4b2dbc24784808a2b2d8c47386631015144640a823b035200140d345039c86083472045019c22384c7018e051bee2f5c6f744fd9da6269c76a44fb942e2dfa27cc87516c911e65b784791762120a27bc8e7116113d619f850e89e3065428644ef874a2e4c1d044ed96ca176c059829689d719c45b044e99582126a110c22116c5135e23f8be508f10f4e56c835187e62aa217ccad916d50a1617c8b7284db04545c9811084bf176c14b423196ca0a9414f4211968a196a106cb6711da2d820fbc6d10e7d07861a88b7283bf0f4c5b541dd8ade114a0ccc1ab0c91002e0ef84d703ba06640ff8d5f03c209b412f800b03ee08341088d3f1a8208c41428ced1a5a03a465f4285998e336c1428cef1a5e334438e8b60850b33a466b8ce719fa343c68b8d2484bf097c67b828503b6342a136c28503b609b46878d270016350226bcd7f1b11077e6cd8d9909ae077c6c544d783fe356c15182b9051f35fc6c341ff851e135c1348d2703fe09b468844d79a7a09a46908d1684d307fc6868d0b046208160f98cf283ff07cc12f8cf883e709a426b84e903fe081426a81f289d3130c66244d7897a335226ac4d516c2324c3388c9489ab2dac26a8b61192a19bc64944d596c6325402f8c9289a7393c0038e5089a33a2c0028e8c899f3a6474d836716dd13365b08f3f06a63d02264cf9f0aa23e82263cb711f96110c7e444c59fd607647f642819fe600247fa426d84be33f414084bd041a336212fc26d098a130c12f44c5897a335a261ccbf0146330225fce7f068239f214bc29716c912f666780bf19a112ee7668edf1dc23b4c76a8ec717d63af225cc099011912d65b68315083912b60d481b1034d129e5b98b1710462c22252c15b034d128e442888305f5126e5588c371555066e225849a82ef2dc45b5891314ea05dc0cd8994893b24fc55f8aae893725341a444999f06145c7c2414196c6201c0b58141035105465b88a71185e29ca0a7cb61029e05443a0449793ca2db211ec23d16f905ae5b183b502d6201a24ac40307f2069a242cb6311de1e741da41f58aa207d223ecb650bb611b4239cb65079211be05981a688db2d940c683ca88cf3c4c78a837f143a2db2231cb73160630ec58442a185422d9222fc44316e111762d78b7288a70cfc282444d949e29440d2444b96de124a221cb190b822dca21bcb610e860534219c74f035110be11f8241034510ae58a8b708853231c4658043021d109e5d2827c88270a9c0c1827e881f170c155827a881b0904046417f854e08fc0bf827e87e725244a581a487e313ac27481a287db2db44f58c2f13d905365b08743029a1cfa1f4c2e1073d0f564f38b6c87a329b45b843cb854e0a7a1e4c297053a024c1e3c2a9034d0f16050810c8783286450f81a8877f2afc4a28aaa877b09e45cf827c876b20145b143b18a1e2f0c28443438bae0d0a1d6cb67119a0eb21d7cb6711c620d445b43ad96ce1bd447388b487572f0410f43a987a22daa1cccdb71b990e3e70182ad1c090e2e6028748871327bc5b6432796520c9a1c2c7850efd0e067d981cb1f690dfe789844b1e290df64668b66817f02fc5b0437b9dde3bfa1bccf4b038a3d321b8cad915690d567ea835486d311e45b7435790fe2d920e7c1cf1fbd0d560e78fdc86a7290c2628b6a86a316cc5e885a8869f1d146018746869b12c45b5434b8de21a921a4c47b16dd0d1e2df82430b5d0d162df85ae8687090c2da41cf9fb2073c7ed432d958a24fc556432996c219b4194432b907e20f40d2432996c2239c37a873e864f2cbc5bf432596ce) (ReplayFast.packedGroup 6 0xc6c736477180ae1ba23b7c48f06911db67bd8f8a8ed73ea42b98faa8ed31a3426681cf0c7e0a3c1aa82b88ebb2dbc2fe8be706911d666f08df68c9f193c0d2475796c228f45b086d10cda16120b8c3d102e21702325c64b03311d4e2c38c0d0af91d462df859c8e9f2db448a8b2507a91d264d989af16fd1d1e2d485d716c91d1606f80e103450c6e124831b16d91d0e2a4804307391d0614d8bc105391cfe06f80e10da91cf60d281988e77034436481e88e7305a40b38b7c868f2dcc2eb83468e6f092c12386b28c9b19340cc473396ca0a9c0c486f08e6306f40d1472f817e16120b9c6010bc605cc0a0472d8c9e0662395c03707891ca60d1842f0e111c9652e84e716e51c8e10680bf0b091c8652685d103c11c4e0c0819102f51b7606f86dc881b037c2064709830206d40bd470795b22aa2382cb65055202cc14d44e189c2136c5b88b170b551c0610685fa8dff08ac02086148def2e9420d46f196ca0a7c5d682a087572d8c1d5821c888716fc22185aa8ddf2b0455a46b786c6038435b43c585a20f12376c2df05ce2df2375c315061d1ba601b80e1036e00ca373c33d061d1b965b985bf068e117441b8b648dc7232c46380df05c90d1e1a38b728dc3238c5b246df849e09340d146dd85a2025408646db841a146236cc8dd117e17ea36bc22704560bf236ac4e509c6068a369c1e5178e079a367c1ef0d93089c11581a6881b02e404a840c8887110c5b846c185a206040f346bd96e62c5452685aa8d6f00e40e180328d6b1bec2c446b386ea0ddc0d146b194aa295c0d246ab94aa1aa649086048d4b3c7478f837f1e0e3bc477b46a396ce23142db46a18fda16da34fc2c704e91a7608a8ba1021d1a6e2ed81930a091a667b28f74859b3d6c79b82cc8d2f3c5c79346959dea3c22349cef51e091a4676b8ee884cf099c761468f9d5a3b0a269cead1d91133e26984ce8c8b382470f463b9c12389231cc5111be518de6ee8df28c6b37746fc42af855e3732143c2871b51140e6c78da889a30a1c6d144bf9b1e368a15fc2950a063b6214ac26709a23b12133c4bf04ce0a5415f8e72897f12fc75742678c66099c31d8e368c6718c431c8e208c6318bc31b8e0a8c5f144431a8df48a2314443198dde8a230abc3188dce855f0a443178db885230a1c1578da483fb06b40fe428785220a1c6c844ad880626ac4da83f90959132e40982330a2113265b388e70dfa22c21c2c1af14ae20f41c244c795ce1e92262cb451035019e265806683e707cc322425783e6347412b84c91a690a460f98291098a347a1c0c381098d18f631e84c68c830e04320468d8c7a1902345cf811f211a267bf8f908d0f3e047c746859efe3e3a341cf611ee11a067b08f6e8cff3cbc25e467d9e223c8a33dcf0f1e4519e67888f208cef3c3c79046759dde3c02339cecf1dc519c67688ee28cd73b3c772465f9da23b9232ec2c91d71085e71582168cb738b410b46599c02385232bcdff1c2919567008e168ca737546f446499bae37aa005c00b1b89191e0058dc28c8b347414841f38c8a07cc67a464599e23422140cfe305010ae67f0828085473f8c7f3428f9fc23f9a0ffc1ff1b59096e0ff8daa801707fc0058dae840b096c6c941ff8c8a0a3c15c82a3040a07fc6ae464584b6365a321c25b1b290a067f28280839f3f5c0e744c79f8e131a320cfc5098d14de7e185368c7f3f0429b43819f3a0e0231ecf9b070113567cc84d4899b3e5c26a44c39f2a130a25ecf3d09790b6e79d82da86f33ce41bc84cd1e890de61bc8f508a073b04268c4bf1d550b2673d82c8856f39e415b42b39cea0aca267ce71052912fe15f84cf09a239bc25f8e8089a3134474744cf899e3a7210bce3f042d0a4e71e8292851738e414544d39c6a099a15fc63b057e134c71985031c89134e2698e528c77387431cce070c6f37c431acddb0c67372c318cdb50c5f3684157c2871b190a466998256850f132431782af0522355469882868c5f35fc6c044c99a3613166788d04844b321411242dd99060892140c2dd050213147f8428185023fe216ec2dd099213147f744c985023fda1c0c3811f6213247d3438187023eea26ac4d51f5e13247d244d587023ee2261c4c31f5a13247d144c387023eda25ec4bd099a3d2225ec3791ea90b6e16d84cd1e8d0b6e1bc8f52859b0b342668f42859b0de47a742c985920b3425f8e88859b134474b42c9899e3a9215bc2b7059212fc74342c989a23a5215bc4cf1d450ace15982b7097e3a1215bc4d11d250ace2678ea0852b0a5415984bf1d050ace2688e90852b133c74f4217842e0a542818e4c852b134c72d429385b60a4c2818e4a8527134c72c428b859a0a2c2818e488517134c72b42678592099c2818e4684cf134c72a425b84b60adc1028d590529096e6bf8d8484af095c15982930516355a12bcd7f1b05089613384bd0986096c112825709a918b652b8787105a0c0a27dcf3504a63cca1a9c35316c1071e0e381c9016a0fa21e4c3c916c9119e7898f1508ce13ea315c1ad0d521a92046c1ad012a0232314c5d109e9189e24d8ab10ae22daa213c2a70306109c209442b862a2db4124842b13d118960d78384881b06b420643cb96ca06241e54623838a28545254621947a2d82004c00916a90d2e0d6834a8c3f2cc459982ff16c9187640982331a5e))) (q (ReplayFast.packedGroup 6 0x2dca484c787060520b6333882c920b04fc09e860c91ab23545b84903889a2aaa27dc4fb0d0124061fe840116f919be14882af07321e946ce405f80be19bc5b148ff80da01c413d48fd813609b2423cf1906f3211c794837891f723cc28c48f994f63e123a0c74116c923de03c808104f523d603a807b04f523ce4198831034923c600f801d0f011fde7b18f671efa1a2c34681cf0fa60d5431f87f7099923b64718b6085ab2d9c16a88e98af2309c2f744019da6100476a48e5889a243430243fd9daa3b4c1fe46979da62fac76a42cd8d2e0b3246fcb670af217bc1068c270539236e0f78b9703d9235e5b38519182616da46ac78d15820f42469c0d9034d23465b28ded0a5e232e6fb8e0c8fb7158c2858be1111d12ee25d87da878f0a9c1e348bb80860b4408548b98b7e16d2286c505019e143245bc48f01c21caa45acb730ba6090c3094359862a0d643dc45019c2614046f68df691672dac0ef8bdd07510d3e1a78b609163137437348af862a0e9a456c7af0f2606a2454c51d16f9229e0c081f087430e845ed839e9147015402d810a80bb034402e81a6913f01440d3489d9e3a3e2c7958f7b05b6226e4228f6a913306f44434897962a222a44acbdb083122462b18504911f158c286488d830a16c2445cb6d0942028420c488991c613e2440c88116e1221e2a483e891071f3c00181a69103180c60b85c090ff000c22a81a687d3010c0f3435d86ba0fa243ec1910a0921ee058850890f3034c06c84ee90ef0604168827690eb21bc0d34873924a1412437c3ff094200fc1cf486d807e069a3e5cb71034a1ac43e5486b96ce23843514869918a232c0f44867813e1062432cb6f0bf208e2430cebd16d63b6c76e84fd1d521a3a2f0c5d30bc216ea42ec0430a9a0e723aecb6f091e1d7237bc10d00ea043a11dcdb11b6608cc11d81a6896b0c5437b84b488671d3421940a983ce02a40f4485b96c215f4605858290b309dc057827a90af0c641d248558cda15f2375c33d0dd513ae06e81a680bf017c2758b6a90a7076c68b47d58dfa19a439647c58b7e10523b5cb630316089c10f4769837606a233fcb6f09022fa423f464396da1f142f5457f8dea15fa102c76b1b3e2d8c6c587a5040a369c6dd45338a661da231ec5330c7913ee27d867e859b1f5427d82cc898714cc261437989f60de2318c76b0c85133e3b984ce85671dcc15942258ed608943188e24856f1dcc15b465d8ee6197212dc76b04b5212e3b58204850f08943b5828683ff1dac0ff42958ed61dcc112829484cf08943b5877304cd18e63b582250c7118be3b582250c5d0afe112876b0ee60afc77444d1844a1dac26846338ed608943194849844a1dac3188e1e855f1dac11282ae85231dac112829083b71dac11281da8a231dac11285111bf1194e00586528c93002c324468d8a661a321c0c53307011906299864089ab14cc26a44cd8a661332341c7d50d051a063ea868085b713ec16d44bd89f63cc425e48478faa3d72422c7d51ebd210e0c9817a8227231c089484196ce132447381a50df61462029c1e700a607b227bc4f716cd20ee0ca829e90732db40d2881712120f52416c6f30c99208e1c78e1090432adc55e8b7e90371fcc26c8b7c8227239c45e411182262e440884817938e27240d2481181a6069a405ced3095a3b52404c4930072043222bce03058e3812227c44f08ae2df2403c3e1007e0e8a402c35f06ca068a401c83516c911fe5b7848f08fd135e26b8b6e83e72db4779837f03e51ffe5b285db032a0a623fec1850f1a09fa3fdcb67106a2d9c47188b08fef3e347b98f768feb3e0c3e78f848fe70f741ef8b7c84930b8419a83d6814f092420880a707a91fc60878b9f02251fbe04d82a904fd1fa602184a107891f7e0ca82208fbb2d9c2bc85b70dfa0caa3edcb6b1dbe0f8a240cb6f091e12023ecc1cf0c7e0d543e946098c12308c27c47d796de0d8c249847a8c8f12c421a400b8ed6191c00587a51b39002e12d800a8fab3d5c3928f588ed735440c28d528a6714cc5b58fab0ed61eea3e9cfe90501162636585888fa315546c5404b8ac2141201ac04b006a00ca3e7ca83150206a23e6c0bf0da210e22b9c5730ac62aca3e5c90b07a11f2619f84b1087d1dbe01b803282731dbc5b74137827204dc2c247c78b3204f42c247c598120e223e1cb6b16c62b6433681728f832d843a686c50b311efe01a804900651ef62b1854286971b2c1a54009965e00223c1c4b116d62b643c147bb95b22d8a300cb6b15b219b430047b986760c3a3dbc03b00651dd605687748f6b2dbc1b687b3896211e23d8c5050a1a0cdc05b81a6815702ac3ba47af9c06224c70247ad8aaa095e6cf84be83e73bdc7838f1883b707cc0ed825685bb0274364422585ba011411247ab9db61ea67588ec68f4f3e0c5418f84809f0444027810c8f4b36c41178db288b73c4c22d8f148f43176c19f843517de11023cfc50917be14323cccf671eed1e566ec8de08f1729643c547939c06225c70243c19e260f0478a479182c2069a004cad500111e3e19e85048f17242430245e38ae62d8a1b5c36f06d6068a174cb6b0bc630c417447899b62204c6d9478396d60d4c2f1866d16c11e066978d2d0eff057c0b281a68efb0c0c0d2477b867a0ec23bcc56d0a251dde7858f1c8eeb023c2ef47739cd6) (q (ReplayFast.packedGroup 6 0x1fda299c9e30a651a467738690844b26fc41b82248ceb3b9c33a437b9dce0dea143c9bf050d099e4df883704cd18e64df88370c7118be4df88370c5d13464df84d08c6726fc41b8632909326fc41b8848855f26fc41b82ae852326fc14841db937e076a1ccc8370731144641b89bf0a21194e41b8652801720dc0058dd51bd5073e4f181ce86ab278c1aa4a179dce3baa50ac8371ba5284e41b8dd0941f3b9c776493796de24dc5be84a909050dc655f8a4d127e0dc23a7ca290e9d0e2e1c585988e371bd4219871a941b2d8c473866707690afe2498742852b20dc77389bf052a1a444f282be8fb3278c32087d88e470e3c6f646e184861b8428c446d8a3e06c43e7415996ca06345b282a708da1c8c14d415582aa05641e84a0b830a180c61f888c9413383c6ec8636940f2b045554a038aa207a21f4c55115820fa24fecb1501422db24fbc51f0a0d27ce2ed889092531e1c49441738cda05340b9466196c619b456c860e8c971984325463b8c760a2a4f8c197076927be5b2855716c527b62a88aaa93d72dcc58b891e93d32afc5268aaa8de302bc37849e780fa016c469418796ca0654378417d816e02c40f7417b830e05f40bd48038ba2176c4018b7293cb3af434b8ebe93c73f442ee8fd28c9320dc6e986488a0337f428042c7867e12c41eb42c3858e0b0c0d348379b8e09146e4482396ca37bc6fd8822848b2d9c41b824516c9052e0a581430bd52786020839e93bf01041f083a086bb01041ae49dd91363dea4ecc4a113b11cc60df873093af109c4eb49db8c8a133a4ecc03f074d275e1e381a7013e09fa21ec43d175a10fa15ace03056a38124e9cdd9071e378446549d185a21fba4e7cb6f0bfe2fa42fe49cd830607c24e5c853137f33b40718cee937b378c6fb88ee9377178c765449796da28a435d8496937317e45b749b7928a251c0d249b5834602e421a49b396e22afc2e049b1904a209c0d249af85c20af43f949ad814602842f5487d8daa0cfc43e49a9830a0f4249bc487126d1da622a8a190ed11a7602d869c92a32d9c463855e91533b4c24a8ed48ee70a2c7068e2285273b4c4548ed4816b02d40d3428b8ee60a2a10bc7730caa37f410b8e110cba389c339829306f6178c33b8ecb09f63b7c3428eed12a214ca267c773099d269e3b982928cb71dcc32d480d8ee6085a14ac7730529099e3b98266857f1dcc15f47978bb602cc21c47698ed2069a197c32f061d10762508b6c82df1e5c181816f10190b7620e841906320b72052c33f0c520294282469d807a1a72034c06900d60a5a4d2c0690869268e21f8073086926862e885dd0b7512ee76684ba933b2d8c33683b49337294448447d39dee3c3433e84fb0d0a1a340e787d306aa18fc2668f8b1ef6226c48d8f1d0d4a26662968f028f2b3844280852f0f29265e52884e88a3f147c29081a682d72d8c33688e702d5265676989b51da923be1c78e0c9107148444147578eae23bc5b049938b7a07622b2c60d0c0e017c2b283cc931f25c40a048838a3e220a4c6c8f511f9262e025856113130294287496796ce20d44b34891832a22424c1c2ab054a2df243dc57112c91b0e0c6887a8c571b0c31540f18ac2189a077c0f101de0e8a291c5710a462ac24c0c1970f3a2d8c2b785048ecf15bc4b246238ece188a3b9ce3105b238ba0ffc77303fe25fc6d341ff83fe36fa4bfcdb11b66367c5e68d9c92fb1ac43be49798bf204e24bbc45f162a10623adc75b0ec206a24bac6f516c1163e22f858f0b7525ce11f84df108525ae05082d104ee2f3c13a402f808e00bc0f74969949a2dc23e3c6d10f8d259e5b388e10a310b8e0d1874505c50cc6198830e92cb174c17f496396e2180c61685ca92c31bec37e81a492bf08b41148b7c92b3069c1e3809f12af23d447b88ff01a9254677d8f8b1e163dec78e891b1135253e6c585031b7636f43d28d9d097d24d65b7835b1269253647186f50b3122f647186f51179250e1bc893d9e323c6c2968f030d2524ee56c8ab480bf017c5b04939814209da49bc49116f924d62458482926720b45b044d59f0e1352498c27d174a09fa497ce0305863812496cb6d08362e9420e492b962a16ba32cc8e30a31139e2e884e703b9195632c86551c0638146fd8def17ae37b2494cb71162e0f42493c45f162a22d2492c339096210d2422c33916d516be5b985ab185216ba341c6fb0dfa07e2340c0e30bdd15ae68b856b03b512f625e8682856712f4340428b85160aca12dc25b1b7d1dce0ff8dc08d07211434142c9908a3db215bc2b70ee60b2475d4923856e3ada2f1c2b71d690b6e79682da8ae315c45b58add0bc5244622689108f7300543dc48e5824e2392089c6f502251c86392872085d72d942ed80b305d6020421c488b88be222a44bc45f112d15fe5b388e70afd20ae56c8b6b067e15c4282478b96de12c41ad85fe8e8f25143c546d990522dcc415881d0e8d1ad636c8b668d57272c35546af904e1abc35a4713836a1c4a278c5d309e120b64a3882c86b3138c1ac492186c2137437548a9935612544da87688d7f3e0c7c284991151033606680db0a0d1a9e41386bf0d4e1ad2281c6310a0518263048b64923f20a42d5491d962a2dca48dcf2b05b5246633683b4922f153c0ec4911834a1e7440f89088f731b543dc490f949a2c542d7490b9386) (ReplayFast.packedGroup 6 0x16942ca82768b13038c28c457b8ae229342a0457780662d9c2b8854116e22b1c5278a51127e251c4798b6b0ade2d8c4208b6088a33c4c78a845108b22df22b5cb730ba2078223ec3990cde18746d843f9807a07ba118cb6505be08c21dbcb6f09261cfc23d42138086124c109806086d3389c4d3434d869a0da2019cb71006615c4563434b9f06147c7c2403396de00cc1b3806084b306dc39442138dba20120fdc81d118e17ea0e4c5f10922264a0a0c8f311c6235a07cc6d51169024647088f311ad01860218a32806715c407c8b710aa215c40198ac715620d9c3928a510dce01842b781b5036e2dac04881a280c315c40198d8b16ce019c5b88ac7039236c42a88ab10e4a293c5288f7316de38641b38fbf0ba23aa442581ff142a19247c98b631b3a369c6dd8a131bce1954406865d00c20e3c12185ad1de205045b18b61108223cc4318a0c828337bc4118e27134e178c0fd83f31e4a124c3b683b71d7a3b2c32f837b106e12fc1cc89bd1c460a2c75884bb1d8e283c77d8ab5142e3b6c4308ed5099e25c44d5840307f2191423e8637041a37640a086a716c107ee7788e1916d63afc1f18ecb0ce62d8476f837b12c2283c51d8efb13a6388c14587ab142e3c9455a40619b3a2d8c55d80670aa22ac43928e191ee62dc456383671f7e07246d885d11b163e4c5b28ad316d601842588ef1091616b42ff802b14bd03e65b98066812306b41f940619e4a3aa44258da71b76284c5b281ff142a379c6f68dfb0f2a389c4d385e30c921954406865d16d63afc1f1856b1d9619cc25f8edf06f60e645078a091df6388c52a8ab4806717445b88b970a9e03e42a88b670ae202445b782d1092609645b2840d048601845e181fb0ada2f0c5b28243081a17441b382130ada2f0c5b28243081a174439f86d5069600ca109c8430dce1ca43a2834b0dd107ee5598725149a210c45a88050dce1ca4374821303f60a7c13081ee80c3090c206849316e22e5c07c85510ae22b1c5588abb06ce1c9408c876d0dce210c1db8745034615dc019857b00be0134030434b8bfe084c2548a2484b315442b88aad0ae22b4c5b182d116e22e5c2a8894912960d9c56688f3035a2b5c3738589048e1d140d1834b006620240fd825903dd1626168855116e22b344798ad709262e5c3898acf0e8a04342c44ad7835a1cfc36a834b101216265b080a30df61622569cb710aa22b1c558894912962944479884116c12b3e2a88b7106962b362268ab086970d2c5b040918ba22dc45cb85510ae22dac19f8ac715620d9c39282d116de124c258876d13460b840c1817d11b602442844ac99b76284a563caad187e2aa24b4c44d1561019e2a8896915610186033806095872014373485787b6215a495cb73149a24aa55dc55115621c845b84ab98d5a0b3255acf631e063c2c33e84fb16e23bdc3528f0712363d8c3e9889b1f063e143d387f70a422abe35688469087060442145ad8b7e16b2265c4cb1b651ee63dc81a2953f0d9c54f4aa79db6285a417cb73163620bc2d54aa581360b82551c1bb0eb52a861b38551153f28cc5b743f587ea260a54dc4bf0731154e05085529533091c12581a2952f117c1c4477581be1dd23d9c7b316dd0d9e1b38b6e869720cc1a54a93979e0a62547c83511ad09e613c8bbd04f52a361cc8de29513239c48c4a87873218da237c2fd08dd1da67898f1508b61da22c3c6c50b0d2a162618a838a6e0d52348c68f05261a4253eceb31d8d1da650f876894f70d042f249f193e20a6a53ccec714ef3c1c53acedb142e3bda539c915136529c62a78b7c8363060c17041579b6236cc11d81b102ad28266f18a0894df09141218b6514db2d9c47088d694d70a2c6f18e23141337b44688df7141129a6783884688df10fc21d833308dd299e58a8b0c94cb388c1454a638732378c6fb44eb887e268c2754a5f848e092c2d081a306720c3a031c06306d529764d182e093270b4c4c94a558516294e3d58a168edb0e945cb83a28c6718cc267434f817e0d3a299c76d0a65292e24e8b7088f711ec5b74a499f0611b47c246ef949a1bba4dfcef91e0e24f44df8f18948f0b3c0f44a4592c2069433481988f23056c3c84a43807200ca520c961147528fe36686ae9477239c27b8c250af128de48a8abf164a0f42133c2670d220f8a51ac68f0d2128ce249839c923f2dcc58d891e94632d8451e86d10b3128be3998472917b20d445e4a2d8f3a0c0a515c2450bdd204e6ce881316c5289e41a8b668f573afc5b58ea907c61eaa4cdc79d1335204e26888128d53243435444d58d0a226c26a474f8d761d3a512c983053d267603e81a692e7116c0d384559e26115478a487f957e24fc55a481387321f4433742a1854a0a8226acf7b1ece3e2c7bb84d50fb11ab67898f1508b621fc1e0434b8d5a0d2a0abc813102a06a209fcb6116d604fc0ab899c8f8306044b94587826604c42198587180a1f023e1ce0305863812307cc0d0b0d04fe5b08b6b147a2d8c3368585028a0fcc3e1413d827a04fc30747518ea22dca510caa30b551f0e5b58b630cda28f40a687c2943b099c3484a1b9e26114478a4a1996c619b4242464d8cd219324f1c9ab035126fe1bf8ef08c7f18fc1aa46ab87e61aaa429c2d90bdd20de4df88528fa7278c3e9466f906e26fc33742179dce278c10b47f793c6)))) (q (q (ReplayFast.packedGroup 6 0x260a5c9c8330a312e463a2834885770b0415d4b8f86660f5a444cb6511e6222246ac90d11a92e3619a81a6817b02f410f4957878e255c0d345818b0630542c04acb8136035235bc40d0d6e068a52bcb7115961e1452b831c9707065444740d781ae2e0a5c5c05107512e265b88ac1149a0f42150c2df05412e1e0ae8163034d2e1628e851716f92e0e065850694ef0de453b8f1897031d142ff490f921e2dca178c0b104e9093e46686f50c21081e0d382e100a20f62100cb65049e080410382f08383070c0e042c5918a16da160c2c50582069a389c2470e252dee3d28ac8814b174405248f991f23e0a5bcc24b01192dde5278b7591e62aea4abc09b12ad2da606983c687030da41c043058486175c1824b5f80be16124d5cb650ba6065414b483b96ca174c41d4437886e2d92465cde10f5b232c53246f38a062b243d68a1283ef238c0fb43558ba21bca16dcf03137a1a941bc82db06a9265623988b380a20f8445941c18382068a35bc0570d6d22b641488c50bdf17bc60a85b68cd73af45b586730cd63b4c76a89951d9626ac2f188ad134f38344d34ac38306069a138cac303450976138825d060917262dc85c88703178c1c04b5d957e24fc55941fb8dea07ea09bcb6111c604da087c0430926043a3abcf071d661d5a5adc8f7034d122624484a9139d2d6657e8aa896af2bf42a04b559a0634b433744979872125a5a9cedf0ce92d3e2a883d09093212431c8b4e96a313f47544b4f8a5e276a5a6c22711b52d2e168888696931e4c22b84ca968f017c1854a4b8e4a292a5a2c12b07812d0e249878a8aef2dac75f83e30aed29e67588a788eaf3b1c53a46c5919216da23ec6c506ad0a065b08d1708f9073e0e78280890b2d8c5b0866d0eae12144b046cb8d9616125a0c24311712b862a4804315c12c0e5b188e716052cfe4918eca8f83303c1ab41bd837a1f0259ec0a9034d0afe1b182be827b04f40d448d191a229923adcd2f0eb634b209bcb610da228f409b8a448ea31d445fa834496732fd42ce472986be0d9439440f581ea2df2354ca4f0d5115fe463857e8987076c25f43819d960ae676f8a14851f3da47bb8f8d099a0e0414784c305712b8e5718ef690fb2d8c1f9898710f92cd6021849302192a0e2df80a104f51ce669787391a5916a62e885a889872a0c2618f891ec61a624a1c695128519266ec8de10c6a192252acf0d1e3908de6d882371b6521266ec862f13b61c8c4244a0f96c2038c51d48b58b7e22d24d7cac714aa252c22649418806292245ec5c70b72184a1fdc1e504660b821fac98307f60fd215dc9af05761fca394c6d50e51132e2658db090fb1e741da480d9f06220c7c242c985921fda16ecb6d09420b72379c013001e21f2370c0e3048a1b821a6c34d16dd161e2c38b608cb7233445e464d92821bcc32642b78cb60ada32ec80d056d0a8e406865c839f073c151428f839e0a3a33aca0f0ce92cce5078efc942b283c77d425b84b628520ffc1ff1429269e71489a6942736f45094553891e154a2b2c2350ac92aee55d8b6695a72b4c5b3409181222d9a0a0c14116cd29065208b6695af2b5c5b74b2f848a17ba576cb0916cd2bae5758b6e95cf2b9c5b34a9f927e2a7a2d6c5ad16e507ee0fd8b66947728ec5b346a993821aa24bcc97916dd25364a68b60953711242ed84b101660cfc22048e58246239225ac4b516d9288e5768b668393153c0e4499b903e266a3a7c74f16d9282e5058b708c47288c31145238aa2148a504c05f041a15f23eac9410fa91d1e4e38746937f2a6c50449bd937e07ca322c9bd1411133e32284ce965b0de434a8f18965726dc5564b278b7e25aa591c24b012a09da590c7870c1d00166978d2d000a1e0258fc1850c1d2c7647685fa91132d943688888849b09341278804963306d43604b13836e2c460da81a2909321242674b0f852e01c414f4b0991c2207428c4b079c1a18ea54dca9b13790fd61fa83c68517061413b4225844a0a2a307cb71157e24541e844378bae28ba219cb610866183c21b45338d0a14ca582c3990c69191631c838f0c892c0e33383b486ab226c7b38f7b1eee3e2c7c384cd06a907ae0f68b9103d508161028a12929f253c5094aef8b6e30542f74a179dba285a576c6f511c607ea575c35b0f652ba621485b695cf1bd451d4ae596e607e448f4ae39d6215da54dca9b1c192b8624983a695bf2dbc56ec48b0bfd2a8e40287b694bb0cfc52e447d873211f46d945379a5e34b4551878086ab0e0426181cf0a6e0a8c1aa828095b723742fd4ad786d61eca569c81d15752b3e02f86e89577258432c4aa18d961aba1a6c93f06ce0d3254dc52f1bdd11f66c5847c93c7278c2674005800a1d6a0f7c1ef030a0f4252fc6c903c923be4778b6480cb01940864a5595622a845634a478452291a519c2c91ef528361f98ac693c72a1c32249939d522dac75f83e3146925567698ed5132a278a430c80b1469210e1ad8b6a8b93172418246979b162d8c6cf87a51535050e50b869710c100ce01981430af62dc22bbcec7154d050e019857716e62d9412185db0ae215044218725127e25144a388b50b5a2dac22f856f16e22d8c5b08915089a2944420814307aa25520b4cd2f02d234b2421cac716e120de35388ec8f5724fc1b387b316d51a9e07185188c9328241c78e0c8c3b) (q (ReplayFast.packedGroup 6 0xd8c57045a98b522dca362c6c516cd2c265848b66917b22f45b948b5916a2dca033c54900cd16ae5b985bb187a16aa585cbbb16cd1f065858b728c172d943e0860a8b0316045b048e991d22d9a3b8c36f0ee117be2f78b66947f271451f48d991b2041a379c6f3129d2fbe00d801704752fb6010801d04752fae5b38829118e17ba09bc13703491b0602186c097cb010c3694be3841a238c14b4be196321b740d14bdf96da0c64222892c85ff15c42ed82fe97bb117c58b89fd10ed10f617e843c97b729344a8404d87ae01341e649eb949a27aa433c86716d929765b58a5d067e0f5a5ecc57115611ade1708308880b1adc5b940b58442011c05a430996d60c245ce83d685170c6c202828b07a10cbe188832e97af2d9c473832b11ad2f162878bc50a152f565b88a4d13151cb60d289b712c21cb2039c08100e60a625a0c8950ba62d025e9c31b13512f3e5b785f7096e120a5e6c829162e16ea547c0d91259219e18a84148cb32d9c41a80e30cb10876028821c83ab2a3c5b341d383aa074c08641d98be60762232cb6d0b8611944334bc98a920e825dfcb6d0b7e10520fdc1fb16cd2ef65b282430461011e110804704112eee2bc8c250a312ee65e3821a976f112420c4bb5848a20d4414841316c91ff63a28809034517963fe826882f32934503417582ea05e42f24bab8daa2ca619a8766953b0b8415d809f04f1262e22f85bf0b7526262eb843492a32afc555493996ce1bd44a848d9959215544a7489f9312141244ac5f916dd0c061808221008e1ec243cc52d1de521a619f898a903f0c4419843ff844a299216dc68505b50fde78d8378874f0c641d343c9802e01cc1e443f5854e0aa41fa83f707fe069a05ec09f017a09e21aec549002e00641ae43e587ca260a3f1c2d1127101de03b80bc85bb1b5c16e47db8a1a069a3bec6c910d11446113822b0d920cdc28846b19052069435887870ef91e565b388bf11b217ea304cb6511c618221cccb63037215a41cc42cb859609f23a4c2d1078e255c0c183bc88e301f4037843a88d7207c516441796da225420b40bd96da020444a80bc820f18c45b18d9f1b4e2dea082cde1104637f43ca40bd810201dc20b408f81c60c8a004cb6116e229340048b6f106a238c2c4808f066e0cfc5b5849b09d2154408385510fc6054a047cb71011e062c4e18b6f106a293461d89a100121d245b889c316de20d45268c3b1342238c2c48009020a126c2748abf0aa211ac2348471017911ae5b789c3087e034c06c887908d6010c1cd410596d612c43e4835b02091d263a48a4d138620d424d84e9157e15443ed883516de238c2c4846908e202f23edc9a3020d1d265b584b106b629cc44f83cc89df0fcc52241078d92054a082c0d907ad023e5b88a4d001230ec41a89a1153a270c5b7883516e2293461d89a1138e238c2c480090e92126c2748abf0aa2054c113822b09de08ac11388e30b12041408380bd1576235c23881af166a13ac4028337011e1b22277c4ef096613ac2f788d7066e0b643ed86c889df2dbc5b88009149a1d242748835093615440a9822b045a089c27789c3187626844718589165212a424384eb066e1b24227843b00de01b446b811096532dbc5b88009149a1d242748835093615440a984ef11c6162414686c90bde235c16c87da953b2a744e18b6f106a293461d89a1001229cc5b5849b09d215440a98b6f001229344e18835187626845398b6b0936238c2c487e2953b141c19b833f16d6126c27485510d92054a3f1c5ef11ae0b643f14a738962296e19f89a28fc70fa40ea84930ded1f6e59a8075021d1d265b7883511c616245b584b106b617fc249460194e62dc2277c49b09d2154411481538bde0b6402181e8817b17bc46b82d9137d00264e38b6f187620d429485f317d217dc29f85390c8a2dac3f18353095211a423a8b6111c62aec2f788d70012296c16c8bab13422ca405e8835138e2d8455d8a5b0bde0b6429f8197060606145b88625110d02f63ed85050682054c46788c116e2295c3c28ac11712054418d8b8509de1d2405e415394b630ec4df860102a6183a300c303030a221a05ecb6b176a02f454e85e4817b18042f3805f01792ed602f866d017926fe02186f70e751f8e5b78835106e273c24940ad815a068a0f3c18505b201143f181e68a2313ac1d84225939618c46d38ac91bc614444df82249767137c26e8744975f0cf426e89f2975b3e2c3ecc4cd0fb12eae2fc846297532d8c110850d0d912e9e5608aaa8e3710340de86b28ca308ac01e81ee825f04bc328871a974b1bec28c4ba3903a14625c8c0990bbd1c8e122882904f119265b78745091e0d22317cb9116dd0e661158051075508964e586311b4e2b2425f83990c92376431782250e4618ea5d0c0e30c212e7e49780048c8b19141b68b6e971f2dcc58a8b9e932b1ccc5c7899484bf2d940ca825e973f1ac42d54b9b93261a4a230c24316c9107e230841e817b02f4104469f81361a7a5ccc4930e8a1e2a322c64516c11ade19585aa8c8b2dbc3228b9b09262e645b284df09ba1ada5cdcb6f0c8a2e6c2ab8b649737124c5cccb730ff6038c3c54b9785a22cd25cac0b913552e3e1ed8b8e93a70dec33b464596de17e43d942bb87b60f8415d42579bde2d9432289d3073228ec12b4b9391c62e4a1f5c3c707d6) (ReplayFast.packedGroup 6 0x13da5aac24501c613da4c8c57100be264410c4a8989261e2a4cfc0e30a31224e1b385fe855b224c1568b6492b315c42b18ac684132ee410449299d7e2dac33983e29223226c5fe41c7838e0792162c183058922262508c0c87cf0f9c1f2421996d612c410c474b8cda1d2a42ac4d91305204e526849a8f5f010c2a4849306c603423cdcb631b3a15546164783820a0da238ecb6b0962101a389ca8916c51bc641883028c6f204c31b46cf8de22d92338cb650166308c14e418983122d8a13ec45f162e2c545b683c712b2022c13e452b86ce15442958aaa8cbf01340d345df92522dc2251cb6309e2259406780b4887f13943894357891e18ba18fc65f0ce2279476542fb90aa2d82128c9b9087d02266c58b611a2e076c4a785df0d2e09443678d1703b6253c2ef8b670d2e02245b088e7048a1462128cdd90486378470c8b651bda37dc5328e0d0f5e24bc002866f14de340a044c0891a2e076c6c5894f0bbe1a5c5b382511a060a0425f8d9d16c21bec37e8b6f0ee22a64000891116e1022668b81db129e177c34b808916c22dac5068b7084a32d8447381fa81d71e7444440899a2e076c4a785df0d2e362c60f80890bf22dba044c6cf1a2e076c4a785df0d2e362c5b38b61011209145b78b5501d62d845b388e703f503ae681866f11e203ac697875b16de11e41a987b316d62b6433688e7127e0c7c3c18341133e0bec25185370f36094438e89f306ad09461a0866d11ce09442c240eb96de06e43eb84930a92010c075873a983f367425f82811a062d84122857e84a3158c2e88c1f0a1d00f616887c3007a094221fc353087d30c64e584be985f090c5b2474b947a1d2a603c5f10bea2df25aac37506ee2a6207bc1c9180d022604485a101ee00440068a6a91df0d9c55f8ab315b22dbc1b78b6a8d9f090c5b246b391de299207bc24b0da903ae6c580f701d62d5221fcb6f0d6611e2128ce0308ae094436740cb8196034c21f4c2d9b4e2b22365cb6112c21b2c0d24a6b96de20143d8c4930c5d18ee31d8b708bd71c9426d8aaa8bbf090c70c8a6a8713217c43183b4861f0d8418742538712094c2f54097812e177a023c0470f620882615c55117a5198636981e504661982506cb671612266c56c86fb141927c63a089f0984f06f40d14c2596ce20a4473858889ff2d9c47185fa86ab15bc1aa44ed9bde133a175c4ed09fe0baa5d3cdfb1c2126962268ba6804b2dac19f85d1134a0092611c071010210ea012c4e50daa00b401283cc9837306c5b8491995b22462610c9b713d118ce6ec838f0c65307e06e87cc930f017c1b3833f096215bc4c383cc983b20d42dd4be388be27f420a49a186ce101a300cb71162a18022c1cb610afa160c05f8be29007200c4d048b98ba222e260dc185111a31042e745698ae215a45584c19830a305e18d83d0922f037410342238302236a0c4c189044e088a176c2ed16e502d65b28195008e20ec4d580710169220650588810b82154436947098b8a245a0c7c18f0e112e2e5b582e10ade2e2c1244c1384f609fc22f8b1e81ab2db447b809f00ee0352608c55115821bfa180c3db0601303e2a88043073930365b680a10b7e219a605c9b717b518ee2e08c190b9d18e631c838f0c751d4e3a98b6098130c643b64bf197e22dca603c95f11b511be258846e8d6f2dac1ad86b68b1f17742c7402d819200b40d1441796da0bf420b491992322d8a378c1890de108765b1822b0439301625884828593246c1bc84bd059104f60b5813c976f2db404e8bb6972b2e545b242dd85ba07a2014c1b700522652601c2d900860432600c9cb0d2d2ffe2a482270c292ff67bd868717590c0618c83a283832d8c0ca8563175e02cc0e08300932b00ec4ca805d03d12fee249811697f32d8c36b82229367147c4d949cf86a6273a5cecb61147a07da17fcad916c60cf417f48fb91c223ea2f6cb67105223142f78b60894b1ae42f6422396c608845ce822285332d9c4718298858b090c1de4299903a0b1207ac05b01b6129407a40fd80de01ec14c40f581fa03d25f8ca4d17e102d605a818b034d2fde0dc8b4a97e72dcc4e38b8e97e32c5c2d5487f889a21fa2f5c5eb0c86028c0864bcb817e1b4414d42498492069a549c06f0e810a5e549829696730de41bf8f18894f2dcc52684a68d532524354445d96e62ce422e4a679386293453344f9832e065427c4bbb8f5627a2230c6d316c510de23084368e0320a446387009747176c4da461185b218425cccb7309b617e42b5476b80be19b43b5497d825204940c2897d16e1144e2fb85128fbf2d8c2b187de96831bd45b045138966144a48fcb73102e247a34dc33f0d352cde18d839c932b00ec054475b826604c43ad8b608f270e3c3c98b6490331dc45b1473d834a199c39e425b84b636c40ff884b1b162f2c6d9422f96c608bc40c46f38bba2cda12ac04504a9101e4ca8b6a82a7054c5b3428b880e0a2a12bc6f304ad1ca60ca8728931f238c5d142af89b62d02112c2af04490ffe15783fe825f04b4097498597322dba4b7c96f131d21f64c2887c963b038c58e43c9803e0f225c8c24b172122b64568b6685430a845b24b9397262d9a182c30516e517262e48b7283ef07dc5b0448989122dba127c24f16cd292e26d8a4a8aff15fc5b348b391662daa3a8c75116e50d161a28b7295c3))) (q (q (ReplayFast.packedGroup 6 0x83428c4027819a035c1cd40258046205c0d5802513920fcc4e38b0109922aec5b18b65004e00ec36f8baf05fe2d6201dc023102e06ac4e389c916022aec2648b63004e2d9401283f30ba22e544d581c116b215c417f8b110945009e2d38b950da9008e5b38025138617442b48afd16022dbc0d780630046168c2d384db16e2126c2a88abf004e018c580820d0a31009e5dc85190bde2d8c47182d916ca2e540c3864505d61b540db803b132a07a42438491045a260c25987788047009457e80230aa2126c2a4402380c62c0401184f716c5008e03181af0ba22d9c58080730a322f1c0db820d11c6239c5b28195015e15a46c5884b03fe002c4e18b6f0046345c0ed894f1bce19540658ea900e638641518b671602018c28c88e310460da42f1831f0f4a095c5328eb1097619d4013808f1d7a3b1c5b2819515fa00940a9849b0bde068416c88e71b3e06bc10686451bde23ac46e81b71f2612cc25485d11ee63c947818c3b0ae2156c5ac819b00d2068c138877b0dd60cbc18d8ef116e23d8c50a8ab71e16119c78e867d056602d40f68b64816b340c02187e50da6220418180b102da1e0440582db099e02d2057c21b0f1e02ba05aca35051d01ce5b3802516de032c0a989c3004e018c2b48b01016a15c45e18b590a32238c10681af0ba217bc16c8b6506ce066c02184930e8a01cc39d40b58ba208040ca86db0a32143447188e7048602d2100cb6511c614620f6cc2f068616f44c1818680e70cf4039879682a706e42b18c328197018c5b38b010196008c5b3806316021b6c28c88e311ce090c01285d1172a26ac0e0842d0f762d5a065cb6511c61462011c02700c6270c2b48b0109ae19645b286db032a135c0d785d116de01a4322848310a60d0c1218705053e144413086d303da0e4c011871d04b102be10081a2804f018c0d78b67004a270c2e88b010b4a225428c8bb9041a238c5b18b65135602cc013806316de2ee45b18b67160214644718b65032a169410689ab030e17c42fa85d1095210b4282855b1305009e28880af16c62d940ca8b950ba215c417f850d0436009c05a40af96ae112c5b285a5030e2dbc0d785d118aa17fc1e580ca804f009c0d1406396ce00942e8856915fa2c045b780e30dea305419980630b4a168c44a849b0aa2054c5b189190cda2b64383879d16ae0d9c225889316ca010c08786f7073e034402d81a70cc202bc361842d13e1054e5b38afd004a018c44a849b0aa22c045b785a30dea0ccc071856916e22afc02186d30926043c37b815301620e941a68365036e00a43db415395fa2d9c58086f5004a018c44a849b0aa22dbc19980e30086124c37b85a30ba215a43bd83b1066e1b240a981b717c10e961af832f0a8a0e7a1a6c49317c1018e5b386f501c606bc5b7806306be1234535433385b217ba101c36518a5018e0718b6f08f6124a012cb6b13862d9c2b48afd160227244e38203069a270c5808afd0ad22d9c1018b6f16d612c401281af0242270c5808afd0ad22d9c19982030ba22dbc5b584b1067e10d42d285a30b2a22545778b5705b215c4229850f113e065c275897d009a018c13b4025811e136c5b889e90af600921a6c817069a132455d89ee869b136c6108b70804b00941a6408f96de12c41ad8323011e19645dc89ee86672d9c4e185d116de2dac258833f086a02fc57c8333080e168c1d2855716c630945a14333938e2c0440b83330b46132456989ee880f2dbc3d9835a874b2d944c0860886672dbc3d9835a84072dbc0e48b6b09620d6c1d2820d11c6239c5b28b630bae090c3998c41080e19c435b85230aea0ccc23986ff0082080c1cf43a596de267c54442038962121c203855d04062892065c1c90bae17d423a83f5073e0e9402080cb08e51c7636a86e68c8b093462a42db954e1a3c4058bed099d0a3e78186a51236226c7bd868b137a0b6c34983791f063e143d3828f0a422ae22b4cafd16022dbc61d871d102e15a45b08b670faa305c2f7456996c22dbc5b584b10e3a205c62c85d715fa2c044e38b6712c2315c2f78243099214643f68b63041a19142b489a115551c7662c8afd16021c7452b8afd16de30ec60b8b0118b51c765b08b6716d606bc2eb8b6f048617bc3f387ed0606065c20687b515ae0dac55885a30ae220ac5a18b6301c620dc43d871c982f1f9c3f6849b182e0afa62dc5ef16c131665b28b0116ce20dc62d8b0115fa2d945b38c59112a20dc3eb4c5b96d62d0a62ccb6709361a844718b6098af271c5808abb16c131565ca880498a7123c1af804305c5314647081d4989f02842df8c4a989b27f45ee841d0345312e12388769893168c1a44c47814221da5a1cb4316dd1ed644a87b497cb2c545b847e585b206143f28be490f7083428c47bb90f61eea622c31b122a0afa598cb7313862cc43e04c4396de12c433f4c279e0607ca59ec3190a922cf2229c5d108a515de6d88db317de292440a87a516c5050e2bb8143154d285e5d78c268d1f2a9c50b89e50d1d31061ed83e1086d22264448b6c8c2f185c0854c3f96da222454c441d883a219a1cac56f04310e4e1c983950da530be5b3824511ae238c6174c3986761d9a61ac49b15560d9c10c485f848a083442f8472891b02545cb41d98b8a0b4c24681d898670d8c2fc8542983f0b442094bfd8142103a5dccb67107a) (ReplayFast.packedGroup 6 0x27163a280aa93872dbc4decb6d094210fc0508c0d0e8a2e5a4d5c5631073136c41c49a198622a324cac75b0fb920e60dc883893030ddc374497f95461b523fcc7970c5d0ede2728797076d0e561ca8b6a85630ac4003421f80be065c3fc821e92fb1a3c77b473d9b4e1cf24aec82916e522ae6f788ab16c9255641285b6929f2564104493d927e27a2491caa70c55246655f844d15550bbe17782431075232e59f88ca879f3ac41e748ab951a22aa488ca8d160918260ca856f04110f3e30483ce913b1a1444e490791c62c3a239c0e10f7d03e607c8b72879717741e58472915f152424588ae91f71c9429388dd8aa2126a17dc8e705f51a8e47386a31b1609ca407c46300462c3228acb63101e145246ccb651bde0e3c4f148cb85720f8a461c38f1195227644e87d8915737dc3d6c38f0ee518467b986110f5a3c2c1bf86791e3a13ec48d89108b8f17342e38b7c914b14b47818f068f8b02843e2429d841a238414e489380f62a4a03fc22b00a201fa429c0cb1bb204122f5ceb10bd51d465b98a990ea115fe5b388290afd0b6e7548def16ca362c3d284cf05b60894269ceb309a51f1e57d85ee8a17141c5fa850a85e3238c3e340bb81760bc2198c331034521465b787450fad1f4e45b87d2820f2d84336810705f5213e0dc85490dfd20e62a48c328fef3c0c4de47ed8ba2296a3eec95507c62daa3eac6f511862b6a3cdc0df02711dbe5b7873f189100a65b780290dea2d82014c83516e2293445588a5048a2d843ee83bf0002124c5b2840d0bb6038c3cd81950e0a1f5424d819b0aa2010c58c8be105a22c4c40280290edd1f565a18b6a8f372dc4526883d107e038c5b183d316862daa399c2730f36362a31ac73316dd18c66ce8634879f0ae431889e51d8d077e0ef8be7079d1f4e20681a2895f2dac1ee84af07ad1ede37c88c7145507e60fc87068f6b019c1d043c5891e0f1225fc245041a1462139c4bf1592284c4bf8c3084d709ac139810c8f5b3bc45b68f730fa508261048b628f2f1034402478d950e2c1a3c1cb61021a045c37a875505011de64ed823b150d1d3e58287730ad20e3c322473d8f4a2b22399c4b106b62b7a38ec7a5150d1a5e5c08b6e89bb08ac113846e87df137419d804a87d715845e2428996e617442d64189851206221f2c3e507de0f1a1f2c3e507d519d62ae88228ce330c4543466f9ec61a5478f893d1236226c1bc87f68c8b37b454346399d520ae4318880b1d8e2fb415a8eb1151a1eb2032c06b00c9076e0ed8ac9142625fc261463583da369c509879b1b16130a24bcb6d122a2c9424b874e84b3194c12c42618a22157432a80cb04c10a1e0f682868c633b8450a462b9dc22cca313cee10ce9184676f8b32863f248c18f460992463b322f1c5e3063d17ae2f18ecc8ad3383c532425b84b637922afc25b1bcd002e12d800a83ff07fc6f2455d83fe379a288c1ff0015140e337863489af19bc6f144bf9396140a25dc9cb0c61076e0ed85028947189c61a449d89462d92112c2250c71070605c81c0849309245b54025919a0092248c0150e390d5e1ab8b6e890f23ec5b3446b92c21cf2229cabf181d101e4638c02874b2f345b94393962a2f8a1c5c12717e50d360718488861b27ac5b942a3938a18aa140c38b16c1063e11f818e8343038c3084107829a04f2047cb61011e0d3468189cb0c62088c5b980af1d520684083894f11b2239c46286a30af22074413882501c62d941408b6f0bf21f5a140c30d158a26dc5b58aad0bd615c459484f11a2e174c0ca8287118a17bc4138825103a09143c08537017614845b8829f15821e341068b0b0dfa258422689070b9d068670c89cb0c6207fc151881d034223142f741a1869a272c31881ff1c320a8c40e808f015e3aa419784c916e206844718bf704de2c2c0718b9716dd0686584899b157e1bec4db8902811f0d3468189cb0c6207fc5b18d9d1b4e23640478e190546197440e836910d606846c584bf05010d361a686f516c10d3670c88c7069a0e4c68c81db0c6207fc151881d0abd0e4e70c8a230546096c6cf8ae68547023c151434d96c22b9c08381db1a2d0d0e1028d9f04b606844e586968447088c19788ad16c10cbe6cf825b040a023c70c865d06d230040d042eb96d60d6c10c4223844622b45b042238446253c4e5422385d6362c42581ff1c32023c32e83690446068419780e316110cbe5b0832f16ce20a449c432f85a2340c4e58d8b050212fc6ce8bf704de2cd45b742eb9b16212c0ff8b67105238640578ea91396253c047865d06d2088c53688e115da16dc0718851109e21343f48b6116ce2bb441484c90d061bec23589b71072257455542598caa0962151c65d04460da2147c93f0e0d09861b4865c84b31e0c32e425795b21272111cde7104502be0578e19054502be0578d8b109607fc047894f139502be05781ff0c62272a057c00b015e379432a8e190545080648c8b6283db076c31841a19bce378c280419b949a13a2057ce190546023c05789cb16ce376440e886b020d054e5b28def071e2e9a065cb651bda14bc5d340b5813a045a057cdef16ca002c1c78656811f002c6f3865480e72d9c034c8e303f5018e12d8dd90016379432a402380462d8201dc1af032206d427283f312b22ea2012c2d9036a088a011cb01138e2d9c0118961004a)) (q (ReplayFast.packedGroup 6 0x2dac013819b16e1009e0138beb16c1009e5b6882916362dc4526880f16d607ec5b08b6f00762724199893d10261544021802716e22dac409804310522d8419985510da62dbc071826f1669009e01680b90166009c1f98a9f0c5a0c6c4c78519110228ec475819f02da131c2ea40278926010c2a883330bb606544ac80270d9207a42f781b5162619f440284ec805b2dc44098829127a29342ed81950db600b41f9862d10e20a5a016c6db0926010c2a883330bb606544ac8027005a263c0db81b504be019440281a30d4a114a016c9590086154436981e90cd6021436486f701be1d1401684ec8cd71c1c2ed81950cd62ea437b88370e8a020c12f44c7898e2cec37946a5818e1e3a276c0c708a500ee5b58b6d16c22dbc5b881fb10520c3427680bf017202cc35783330bde204c2a8804309261b4c01d80e304de101a01dcb6f16e224f42498813008615444148333149a2c6c2ed86db147600ec3cb84530e760c6c0db8b1311021b543bd854b0006147a276cb6b16c22dbc5b88829066617bc40985510086124c36984ed01c609bc20344ed83f613b441485db032a1b6c14b467d8bb606544ac866b0a1a2c4c3be44ed96d62d84276466b85fe2aa2332c4b1090114ce02186b702fa062c28341fb83f62d945b082039686038c4c741fb96ca14cc5b088e303f5033602184a10e760d9c101839b12b20644066453396c214cc456462f9bee135c4e58a8c8c2f2724550460386a615f2299cb6116d62d94276c98f0d06126c2a8882916de038c2f782d900861b4c1378b3483df280c0f741439d663b1c0a1447d96a2287216ecb6d00860b7221dc1e9045a291c39d89bf0166113c23a843a8687124c18a82e2855b04cc10f853684cb38141568e02843f008400f88a8826b04ac09687dc826704cc09a87dc842f005c00c88a8837706ec0dc826516e62eec13282eb16de087c70c87a51b163c0c5b98b17105229342dd85331f7a340c754808f16c2345c5758b6b1d7a19a433689711b3e0d0c76a83690ce626ec5a986031a5e0ffc7588ec7154e18ac785867d1d7a340c1ff8eb11d8e2a9c7818369137618ac78586a51e4a29347c982c9184e1fdc10b847d146a21c4276447d905211f45b246038e3e1c9c585453384ca0c3210fcb73033605e45b583670f6506ee0dd8aea842f20a440b89088377087c02f8b6f0376260430c41bb9a0612ec02f821f16de2d845b5866d1b3e369c5bd855d0f4a09945b9819b1b1630c454685011f26180c5b68d1706fe123c77982eb1e063dcc79286651d7a3ef40478f631c320da40dd8ea90af613f43b583ab0ce608ac1bd8a490cee13ec299889b12363c7478582b9167e0ffc5ef8780837712ec5b08b6b0cda367c6d38b7b0aba1e941328b730336362c6188a8d0a02180c5b68e1906d23ef475e8f2505d63d8c0478f9306fe3bcc7818f730cca178c1bd86770c2e22ac68184bb16c22dac3368d9f1b4e2dec3d2826516e6066c6c58c31151a3e4c5b68d1706fe3bcc1758f031e4a15743328ebd1f7a1444297862f037600645248e19042e26541ff462f84ca3ef45b08b6b1e4a2dcc1758b6d1de60dfc68b8f930336362c781808f0bc60dec33b84fb1d7a26ec3368d9f0f4a340c3178ef30f4a340c15c88a911e238641ff462f9e163c7448d889b0a661e9c0028e1907fd18662068a168c2f13ec7798f031ee63ac41e78ec71e163c74164891b184e226c55385331da6250476a460396de100c1328b730c0617b410f8b6f16c22dac4148a4d0cd2205c19981af05d6176c49e849b0aa2010c24989eb0c5e1cec19e86190c2d180e132830c894b0ae45a883ce843f2bac10f8b6f080715241b187d717661ef210fcf2516c22dac3368d9f0cd2199475e8b6f16ca238c1328b7310523ef47c9819b061a0bac23e840309fa15ec7818b6d06fe3bcc25d866d1b3e369c5bd855d019614446f68b650a5e195c3d28d8b18622a346fb89a7056e19cc1bd86770cca087c7b984a5167e0ae47858f1d123612f42998f631135100e5b6837f1de612ec6d38b7b0aba032c2888ded16ca14bc32b87a51b1630c45468df7134e0adc7818f731d7a3aa4335837b0cee129475883cf1d8e3c2c78e891b059212f46138aa71da63b542018a490a663d8c44d44a59c32234223ec817035e20dc24989eb08f50bae5b9882917e1087e10f8b6484cb09945b5856f16de017c175421f94921fd4115821f08f90996132860316de09944d58b610cd21292301c24316c9152e18d80430046293440787c70666146435a849b110223244758ab70f9e1ae42a5842a894b238c5b784930086091441b83330a3211ec03286fb06be20142268b1301060fa424d447d910a11f2132cb6f00be09945b5835b07290ede5b783b70b5109ae5b784930ff109965b0826b16ca174c5b789c3076e16a42da802304ca10fc5b78b65076e16a452685d30db219a433289ab09262c9402f87970ff20bdc374800109221dec17f80e3034a0c6c56686b50d4e1b6c3c38603157a2adc47587270e6a061c3e7854b11421292132c6af017e09943a0426b96de010c249826b16c22dbc0218493087e1b744bd426b8b52117439f826a93d7010c24986dd100925ee5b7880505ee19624b8c97112f62b1a435ca8d09ae13446c5886b1b3d2796106820893c70c5422942f185e22d824e5cbed0009) (ReplayFast.packedGroup 6 0x2e444a8fbd1ee61e946c585630a723c945b88f631a2e129c2ee8191038a02c4010816516ca2d840dc85490086291c2fb85f303f62db44148b71112a129c0e289210a7217740c88ebd16d6345c7b18f2506fe3bcc70c8d8b109602e42ae80cb06d209845118d031f7a3dcc3d28ded1e0613f41b886731b3e0dec6188677151a13ec468809d1e163c7448d84d506f207cc0a18bff01f902c675487af03ba062c11380b1062d07765b6837f1e063bcc70c884b04c2157406583690bc60dec33b84fb1d7a2d943c0886b11a202747588f0b1d8e3c7448d84d506f207cc55388a908ca24020e2c82911f21afc0e2834d075e1e544648326832326140c881dc83f705945b08b650c2e008444a81b90ac603dc0048ae48367100c5b740b1816207aa0b7c49908a20b32002cf831f0a1e9c290800482cb2dcc0b2802109b617440f0416580422dcc2fc8b6e81731a8c102402789621dc44da4021804e2dcc2e88b6f004229cc258833f0ade0d545a1898506b61cfc40f80b8825f293c1df40fd96da12844248bdf0f0103de090812315a502e605282068043009c5b98021118a03f45b58b711582265c2748725149e07ec5b08aef0486258452088270af20fcc1068959172a0a5c24e4085889a2352010c0b916da0dfc7818ef31c3200845b08ae71b3e081403480f7065e362c425867506d20c7c1bd867716de3d8c5b88f2516da0dfc245802716e603f45b58fbf1f260214754893f157e10343e285bf052e080a05cce191b16212c010802716d603f45b78b6115ce0814034867506d20cbc6cf87a51a2e130c79288ab063e037405c40f78f4a362c10440dd8086124c37a819516e6175c121840d01420b442d6843f0e521c94271873f0d2e045c1a987550b06037402f897e81733af40138b7316d603f45b08b71164a1aec7b988c71ec6175c7df8f931e063bc404e837b1e1603dc33d8ec709f63ac4754893f157e28a448a812f081a02e414b825e81733d8c05c8b7081ef3c0c785867b1ee63d8c27d8ab5044a2a9a06ecb73036e126c36a855104ba1b4a010cb6f01fa009c0108b73116a22dc20686d481132b6456340219a2e2dc45b68b251de22dac6c587a51a06009c5b980fd16de2d84107884b0a2209cc2ae86551c320da415b85d71d7a3efc249804301ee022479283b70bea17c40108d9f0cda2b6450688e714762b1c45586fb0dfa0d9c49f894905220fcc2268969136205bc2a88333000a1b4c21d820b0d9d00860218b61032a3dcc6c58d031ec62dc43d285d71f263c0c1ff8d2f1a5a23c43ad816902ca059c3b08293081a1da4339837b0cee13ec06e8f0b057226ec754893f157e245414b81b300420a3419b800507621c940b841b385a234bc696816511e21e041e386c9030605f40d940f796e22db45928ef116d6362c3d2802716de2d84107884b0a2209cc2ae86551c320da415b8f731ec63af47df8f931e060c7c04e837b1e1619ec7928ab509f608945538ec71d623aa449f8abf122a3c940218f73004e2dcc07e85d716d63efc7c98243081a10fc16883b70bea0a5c12f82ad06961a143ec8f8b1ef6226c48d8f1d1e263c5450d897308b2060c07b42ad881a124c059809b0dee1ff423a833d13110a5e0db8b13155a1b5417f425f84560b4446d86510e4a097206ecf631a5e34b4478816501b908967b18b71042e04d405cca490171088e15684ce841f212c139855d104614045068d9f1341082645584c31a2d080e1cb82d105b903f607e8b6503f70a645b040fd81fa2d945118b6081fb2dc45b7802716e607ec0478d8b1a06009c3d28fbf16c2345c42582730aba032c5b2852f1bda2dac7c98e19141a0da47928d9f01f907ee021848f0fd20b4421f88b70dba1cfc1a1827081fb3d8c7788b6d04e630c45468df71ee63af47818773063e02741bd8f0b156a19ec0a184fb109234bc69688f102ca03763b0834b01731da444e409d9d7a2dac59f84a4810b13ec75e89bb1de63dcc5b58f03094a3ac47858ec71e3a0b2448d81f311362a9c7bd8217026a1a2c5248bac80cb25d43804027804e07ec5b0809d00ca20a42ab856f067e06542ed8b710e4a141c58b8b6f0962123c54d864706b6013405c851f010a17bc589831508a621342e54085804e07ec5b785db013a20a45b084b106b6021436d87c9032a28ec5fc40cd85c201fc0d3409d90522d8404e88c70bdd02760fd802716da2d840ca856f10522c6c2ed833f0a0e155c3928f6316e23bc43d280651d7e3e4c7818d0309762dbc25887c914e61dc421a8d1701ba02e436a8fbd1e4a17b46c581db06b60ccc2ae8395009a147c1a586011d520f8c1018223008614cc6f788231c3219cc440820f06d20dec4898d9f137614dc1128a530c210216071848080cb009c0fd8b71032a15bc2ab882916c22dbc5a18bb101c61b6c51d88fb127a0d6c104804307720e7a013cb61115a2d8401381fb0bb606545b5882916de01945f5808480cb07ec4148beb00c9021624580430666027437b810b01c620dc36d80fc80cb176c1998065178e1b245b88319127a204c2a880cc80cb0ccc021848b032a019407186a701c2037c36d88e7010a06d41a1880504422dc2032c06510262dc2110c453102502160f482210ae2019a032c04305ca122c2a881e9036e06d41a1880508a62dc201dc8e30d9500b63ad8292804f))))) (q (q (q (ReplayFast.packedGroup 6 0x9be75e8b6b0ce62d442f1426b8d323e22131c89b0d0d09867868f1e84bf3c2c33d425d9e163c7a12ac6530cad002e0058654849b194c32a422f9f7a1a32116cfbd0c7d08967df868c84433efc32042119f7e18fa083c10716c5083e22f8b151899082e2ee89f684131ec45b74203801a2a8a0fdc95516cd07ce1b088ae81ab23fc47a80d48197176406540ff81fe2dba023c04716cd02e605c8b6683bb0bec5b041d98f8a2db20e2c3e707c907063ea8b66837731445b3419981ee140a0c5c54703b105ee091838a82db232c04e40f784e6135a06ec805066100860108b70816308a416782df02b60ac2034c2871591011e46285ee8043008406e804703762d8451f80690dea02c40f98b6b02f62d0a058c02105d62dbc0dd804701ba05b45b08ae70dea17d42f881950ba62c940cc8b6b0ee215bc0e0817b01621b7c0e28b6f03322dac010818b03762d840bd804701ba28fc24b848f01ed0716249804306b617fc25581c5149e24344e088e5068221cc28586d50156147c0fd82cf1101071637a8069004228fc1018121038906660238b610dea008417581bb00d2037451f81950ba6231c3548a3d04062cbc33481dd033107ce01086a91296080a0b6c16d03760084175804701ba2dac3548b61147e01a437a8beb040607cc3db828484071aec4638b2500420bac4d881a50bf61e1c10682ee8377011c5b28a2316c103de55f802105d6246455581230dfa1c940dd85ff16161d9c10683bb0c1204845204047808e03dc5b0820302f700845b7877105d6070436f81950ba6037c071873f0e8a2eac5898a3b016205ec0d38b0b041a241a101cb43008d07ee0ca85d30ade141c5c285c10aa20e7c170851b0fe507160dd819500420bac2e9856f12c2290458580b1041a182458783b307860e7c3b685070aa207120ddc02105d61c945278a510ece258452083c316160834304416d96de0d6c3d940f796ca207441b8b43008f03745b5820316c200840c586a9147e0bac5b781950ba62c942498043008e07ec1b38c3712960fcc56689af136211340d789970aa20c6c199839f0da6220407b85f10bea05b439f874501861424361851d01ea09bc085416d80861b4c1378b3481ef0374010818b16d61aa40fd894b13622d8451f844d07e61e1c1818b2500860ccc1758203008e30dc4d7831b132e2b342a886d3110205b40478ea916de386468184bb0172157407b882306d2178c75e89bb1ec617bc45f836709260e7c0688d8b156e2af40d78f251bde345c0ca85d30a5a1e947c981bb05ee0384071873f0e8a1a9c1a18a3b018623ac7788d9f0baa1424361837b18621e8c53f8781095a202c31c8211098a2dfc26782db0cf209541178a351dee13ec786866f1f7e152c3af85e883f700840c582eb01ba2dac354820316c228fc0238b6f092603dc563843f048607243cb81fb0bea0824071873f0e8a2c2c3dd80c3041a1db41fa883a84132dbc01082eb040610fc3cb8493048603745b58b6101ee174c5cb85ff04c610c43a041fb96de00840c582eb040610fc3cb824316d62b1c24981fb0e7e1d1414282090f7507ee0dd82030042062c175824301ba2dac3548b61147e2dbc07b8ac715a2010c2498a3d032a174c5928b970fe2098c5e5829f0b0208343b1876516161bf40fd89b1089a203c36283208413030c110420780b61e5c1cf404796d628f455f893f155624643928a510cd213bc4ad804681ef00840c586a9147e2dbc40e80f7106e2b4c199844d132e126c2a880430da609bc59a420396c22d9440e80dd0042062c5b58a3f06662dbc47186a700862cd4137829901ee1b4c22688dc83f7124c5b2847b049a0eda0f9c4e309ca09aa0f3c37b0cf10776386858281bb0374526872516da22d40108b6f16c20bac5b28069137907062718c3881bb2dbc01082eb01ba2db4247843f0f8a0c543a240dd96862dac0c5802105d613a45b08b6f038203744de8bea81bb2d845b58b6d0042062c1758b6f01ba26f20e2c31b0a3e18ea0e0c02105d62dbc5b28b6100d226f20d9c7710201062e5b7802113560baa0b2c3db074d040636a8c39034503fe1ad8adc81fb122c60440b180a218241068b0a80cb252c563404796d60ba42f383410f7500860108165115a2d82013c6bf02b62032010c06500422dbc5b88165008e02c4013837116d5032e1738512808f05944148b61004202c45b785db008e152402180cb09260d8c07e85ee80cb2dbc01083630926032c021854916c202c42ed81651052062a023c02101622ebc02384df01fe05940108829008e13845b780b1004e2dac5b08b71037231144e489c700c903fe5b685390a761922032c72510522afc2938a370bbe06cc2f74047804202c45b78165175e011c03280ff02ca20a45b080b100422dbc2ed889106822dc46228a4d157e1d1c36d85df12c103fe5b681bd0fa5011e01081b916de100c01081b901621f7c1168229032a158c2ed804703822dbc2898b8302ca17cc22781c50c3612a4234895f01fe04045db80090ffd07165b8830d00422dbc2b188388367079c2774027975e176c19f855709be009a0c8c95f0fbd062e2f780fd804217cc2fb81b905b2231c21d40b182ca02c44568b60816302c401080cb837206ca058cb6f03f62db401089210be617dc24981b90a92010c5238b6516c2288c68181651052) (q (ReplayFast.packedGroup 6 0x2dc4b78a7a8257079c52a84fb12361a144ee822509be04aa09ac9d30eb213ec15a86850eee089448d849f039d017602e8b6700422d8c51d8b6080bb2d9c0108b6316de0d8c24980f701c60d24294853f0bf22dcc4148b1b0086018418d8b61008e1a0c2bf833303de02a402e412b8422073a089cb67004236746c58d17098618c45b18e19025501fe3d48f0300fd03de08980f6825737bc2a3411396ce00845b18b611476038c5a140f796ce00845b180f716d62db45b880891292252c4d88b611476044c07187e881ef03dc5b98b6d16ce00845b18865141d03de5b38b6d00422d8c5b083f71476038c3f440b580862d9c0108b6311ce12842f786a706661b8c37b869d0e622cf200cc019003a2fb41a588ab04c604d448d402d9d523af46ce82cf059a0da44dd8def16ca2dac15a82b9005a03da013c00302560d2c01380b48a130d9c225847a844708b429b8292825b345c5b08def16ca29d4111897c80bb1bdc02e40b7831a1b0c28480b703c901fe09a812d00fd120615c84808783147c3cf83eb031a2e321c5c9f91e0506663b9838b03321dca12ec1970401066625e8559033101fe7818ef116da1ddc12e807f0ed10bce179805c84433bc41e7813506f6088209acef1079e1ea47788b6d0eee097409a83c08abb130c25e44818a0629d41dd848081ef0b3c6ce8b6309a203da2a3c5470d65036e06d865e8ab31d6c26540f781ee1f4453145478a8e1e2453144f58ac213d22a5cf0306fe29a2130ca55114a0982254c4d10951151e68b81db0c5e2d82254cd1716c22a1c4e584a885b73bc416d8b6c8a770fcc3774173952205ca15ac369056914de7b1879882633bc40a18f0702610fde5b3882912710ad604e82b506190b6e3bb825d05b61d5a005c3f7001514ce12d800a87ef0a342af42fb908e0fdc19782fa8a572c4c46d409f813e02f44338a98897b244421bc7ad0c8a15a2200cef102863c1c130813107fb246c25e41319de204c210fcb6507fa100410f82170dda10da26acebf1e063aa45b2838f1bde1dcc53c8f03108e0fdc16d8b9a86a320941a844cd8eee120225ec4bd0521131e75e8b6b14fa131a240c4fb1236098a16ec48116e50a7e266899909a9098e4ee8263053d04c6295813105b914be53481439d7a050a14fc22f09be0a7a295cef116da211c5a282dd9d7a0b745b5451b8daa16a2289cb6f06b63012288ca7d09a6135e75f83271d5109ae5b5855907be0f5a0b7cf730f32135c7c3816f04d5135e344829309ad131e4918b51098d142e14a8b51098913ce4918a7509e60eec110450386fe133226dc3c707ea278226bc4db09ae073a280c44d064113ce1bf81e6864323cc190422189f6246c110429194661a2411281cf04220a4414942879e0e13cc1308019003a246c1a5822193ba098c11084df050d13ce7838261123627743448225039e084426f82930f4e2abc3cc44ed8ade12c419f85d10c5202942b7835b0f9229cc48b449f93ba137c108433186622d9a169c49f05a61c2225dc79b16dd0a3625d828d059d138631881ed0e790a4e7c6829284433e2c11044df9f160a4a26dcf93150908967c98224845f3e4c11744d79f2618f212fcb5304bd1356313825e86f70dec12f44cf96a619e2266c6270cf1131e347862a898b1a3c77c4295954e3be2133c2670529026604c8b6c81bb0c6406e44ad96de124c3fc4337866e2d9a0eac1d516cd12a638e86368407003c10143a7874e2d82248c0110921129e15b826e894b0da412c826e893b065c3c744998a9a2df224bca510f3a1bc2228c89f14b90c8622881a4847b02244a48320846f36c46d9823704790a7614e89f089170fcc49d4099813209041dc4481939220ba034c069059d11f619f84b1174511a642781a688cf2dcc2f6445596c6367c22a42b5856a1dca22ccf0306fe1dda22ac7a50ce111463ce862485d7203409582ea88772dcc58a8b30886b0cfc02640f781ee37da218c33f0ade141a201c84710f20efa1ffcf831f0a13cc29084ea87cf294455543e5928e2aaa1e1c725149a0a221dfc69516710eee1bf8a54877309e420c8b69082900ee01d8b60876f005c5b2801f0e0a2f0451742f790620bda1d9cb670dea0cda198cbb9066213da065c56701950ebe40f81a2874f1bd44718586871723c40cc41df80a20f840ef437996ca176c382436f96ca0694479879d0c15075647181d480af2dac2b7805706de08621b0c2bb04f101fe783821714e901061f0804100fd0cde46688e8866320fc1e9413382da04cc15c432f86fe0cbc5b642db9bb2116c22a832f0ef1055e6ec82cf1bc236745b18d8b18620b6a099cdd9043e085c09987c302ae1e32197c265125e1ab2193c93f01110c86044894b01210c3675e8b6b06d226ec25282b90ee6099440542fb852a1a4a0a1c1431ded0bde41983f285df1bd447386c70e9a1d2a175cdd90aee1fd4543879313b50ba65608ab0852b3af45b5847d052905ce5b18b6b02e62d82173c4db11710b96259893685bb211c1fb845b0d221a4a16dcded1bee2d943b98b490e9d0b3e25d8732859b157c41142c986d612c42ff42b187c22762156c52b07350a7e11681ce82fb05f43ed4299842e29da14bc7f111fa21b20e5c4510396119a149cf9309990a467b18798851b1e9461642878422073a09acf07026a29d2034c7a500d1) (ReplayFast.packedGroup 6 0x4f224fc8950fad12165b789aa88d32e4c09b432b86562dca233c2d103062ed4221896a837f20f427b4035837e00d2162c3c705a20b144ab446396d6158421a4459822e1d5408641c381c2070a228c27f0826060417e843d0346030c496442985a206e42148183110d10a63d784688823005c00e801f12ad09a63c28268811f2b0404744079ee6088a02ac05500b6045a201cb71011e204a1ffc07b11ea09fc22f8a0a87ef25dc0698392870309945b542ad86020c641ed82ac82072db42e1827b020610620ecc0d303b10dd619081d885930b245b7435196da16fc20c43218832013c47b881085f7345c25442f3900a1cea16bc9b705ad03ae5b2812901d50b5e327846a82af1c0c385875281ef36746c584c30c622d8c6ec8157071e03da136ca2904d90a8e0a582a2859b0b345b942cf820a1292166c009183908de5b98b150a761bbc41f89c9144108d65b38093906a2dbc41b826506b5022e049808b04e904b642581ff06fe3c0c4e984fb16d60f8c19f8ebf1ee612bc096884b03fe130468b823703b6130c08284bd06d205b43d4845914ea246c11a412d93461144026823b07fe30b40968105070102e62a88abf1582010c05c42bf9d520f8c057867280132d845b388e318521a9c0048b6b16850ad615c812c84cb19945b742358a96088e5198689045e088c0e7401b803e006c7b1834b04c508ce6ec8f0305f5088668b8b611bb212f43b984d103f709945cf41f986ea22c2004c00918522d9c28c88e316c104d647687828227205c35e400996ce002437a8b60811f0b44047400996e2038c5b7811316c600241688a4d0926010c24686f703f20d9c49f8135029e126a0fcc7e916da2e5c4fe849305a2010c37b848d149a07e45268abf122a27a44d48bf683f304d45558551029e2c644024135837202a2047c55100861b4a004cb6f0012066c5b8400996c2002407187fa80132dc40898b6316ce04d45b68c2916c2158c04787d70ff61bec37e8b8f0a7e00220e1c37703861efa0ccc50b0a9504d60cc813501422e5a0cccb6101c61fea09acb670cb62d82089c11316de0d8c5b7811316ce04d40cc849303f2038c16885490f5e010c1cf8b41021f043c37b854483f32d9c4708c290a31071e19e89a283330dc45b8417596de0cfc62185611766227a09acb6711c230a40ba8b7103060b440898b6711c230a40cc8af51392271c5b084c9026a2aea0cccb71011e24aa0bacb6d02932d9c46b88370fd104d6190879d026a2fdc1198234826b152402181e481530b4402185490d8202a4179861482272d9c61488e10b6e14640898b6f03762d9c61488e10a32038c5cb89fd16e1044e0898af50292126c1e985510f3a28b45b087e50401044e04785af149a2dc207bcd8b0331023e5b781350926044c5b18b6700422bdc07b8367011e2dac614883702ea17e42d285950936252c4a48b61028217bc16c898d16e2053e2a8804301a213a43f8839f029e1b4a0bac0f70a1104d607b808f127e2daa089cb67185220dc24980f706ce0d245b388e101ee023c5b58af7185217e461b89490b6e126c0338b61108228b43f28a1881ef023c5b58af702261c1c5b08b6316ce238c0898af7011e2dac61480f70d42126a07bc0f716de2d9c09a81130926023c5b58af705a2010c21f81750dea043c24686f7100a126c2a886d3073e03440a7417596ce238c614851882d72df44af854d0c29053e0c18544826b30a45b38836822730a40898b67106d044e44a87d681ef2d9c07b8c29106d03de5b889e9112a1f5a05cc39f05c2060c05481c704fd02d65b6848f03b1023e6148b4316ce20da042c0a105ae171413d402180422d9a03fca7d12460f8a039cb6315b21aa4242402d84b637bc75482cd094a04d200ccb6700422d8c00c8b65103a2384016899f1685017622c807e805b00b41b38b6f06c62dc45b3802116d602245b140478806152a016cb7116d62d9c0108b6300322d944cd802d16c202244a48a40805b00645b28b6700422d8c4cd8b6f09262d840238b6f00322d945b0802d057e010c0398b67103a2f2418a80b4808f2db45b78b67103a00845b1883714820d242fc817a805b2d9c40e804680332d9c0108b63010a2dcc414814f16de124c071878b16ce038c0898d8b008603dc0428b73163601744148f7300422d8c5b784931e4a023c7548d9d1c322dac75e8ad900ce2d8447386f50df61bf4389816b01721a0c2f7833315d2340c0fc84630b560be420386f718622a7c4388f0301a20e7c208823b059a016c7b18ef11156345c1b481a7005a01fc2f1801906f60aca0a7c4f716c104b64e984cc8227119c042c08516ce00845b18a3b16c102165b38b61004202140a786fd0df6038c7b98b6300ba2dbc2498f2501ee2dc47b1844d05f22d0c5b386fd0df611346c5804300421bd468182cf16c6239c071808f1d52367470c8b6b1d7a2b640b583d3135e126c1a8899b03f615445748333059a101c068839f0dee0da4208823b00b6044c2f18ef106960f3c3d48221025a3c0c296812a810b2d9c5b086fd0df603dc02389b116e22c94042414f96ce2d8437e86fb0dea00845b188e701c6174c02e8b6f092603dc4148b1b00461a0c45685b705f20b6421484070bfe1dbc02186f706a61e2c5b58ad90cda07e4033806101a20e7c18d841100b6094c0d38175029e))) (q (q (ReplayFast.packedGroup 6 0x4f40118aff107a20fc1f9870716c620d45b282450926066c02182ab13d22aac2018551030603442e983b7034d028e0ca85d302fa13c2033c09b1126045a01fcb6f16ce008c41a8b65027a000c57f883d107e0fcc3838b63087e1e5c2498b710ede00fc5558c11081a2c4a01fc13d07e630845558ac703ea030c3dd400396de2d9c011883516ca2bfc5798b0109262dac1ad80a301422db40538067000600fc40383e106360e7c4d685510b8205c40ce82f50352287c2eb87c880cf2dbc249802316d60d6c05180a716ce20d45b28829048a010c0e48aeb09621e2c2ca85f501d2019a053cb7116ce20f441f813d1815019e0a682c500ce0e7c07780d3077a153442a40a396d62dbc5b3802310520b4424980a30c3a144a051c04300462dac5b7835b16ce20d45b28829048a0b44249806707c20f6c1e3827b0b2a144a033c18500ce2bfc579839f18560e8a033cb7116ce20f441f8aff15e604f455f83e50f95008e5b7813d0926008c010801916c6019c5b88a4d04ae0be45b584b10bfd019e07184f716c1008e1688b6f027a124c5b88a4d0046117c58a89fd16da30340338b6b0086072462587450fd2028c09e8b7100462c545b78b6d1116124c4fe806716d6066c02182d1181a117c6258745022e01f45df83190d92029c0c18b230a55029e5b7849316e2008c58a89fd16da222c5b3806716d6010c1688c0d08be312c3a2811700fa039c5b080a70f2e2d944718148814f2dbc09e84930336010c1688c0d18961d1408b8bbf16da0c640d38161039208242d285f50c3a040c0b58c07039a24f443740a396c60be41478ad9037629bc10487b516ca09ec2fa83f480cf2dc40118b1516de124c4fe8c0d08be2dbc1ad8493189612c434b4023804604f45b78b71149a2c342ee840904ee028c050831116d6019c0048b65032a2ef4172818f0f4a37641c78def04aa38640cd8d8b109607fc0a983690cba09bc75e8f7305560724778809501363d8c7928b611a2e076c3ac8773167e05b4053813d149a0b445b7849316ce0a3c473849b11ae1a9c0a740a79b3e130c46c814314fa098414f891b0566277405380e101d203cc3a282711a5a340c3c7842b04ce15b41c589f90d2a1a4c119816e814f04f45b78b7100122d941558b61004604f404d8a4d05a22dbc249849b127a1f1c229814f0e32029a033c13d16de2d9c0cd82d1149a2c340048b650556010c2498b630e0e0a3c56c894b1292019c1cf80d116c2239c5eb86a70797043c0c1866086230b9409e8b6f16ce2dc45268023161a00245b282ab04ee02542498b6103662d8c473899f096217fa0d9c18f03650b9609e8b6f16e229340118b0d00122d9415584930edd0aae3cb84e5088509de011813d16de2dc45268b0d00122d9413b87970886165c625427796de0724188840900462dc45268b0d00122d9412182d109260f2c5b781c9062210240118b71149a2c340048b6504860b4424985a30b2e11e413b827b030a0aac152860f10ba0b921e5c3cb0b2a17d430e827b07ea0614307876c87972dbc2498b71149a2c340048b650692038c5b084f716c6063c37384ac8623008c09e8b6f16e2293458685dd00122d9420484250b2a165c18d849308860d241888b890fce1a02188c023027a2dbc5b88a4d161a17740048b65081210942ca85970926110c5b0834901c613dc5b1818f095a0c4412182d108260c6c233813d16e22934168804306362dbc2498595161a00245b2859708862d841a480e309ee2d8c11583cb00122d940c784ad0186148c4b243cb83ca2c7c1e54467834e0f1c3f78c13135215441e5444386ce0d6c3cb8b6b031e02245b143cb808616fc2ca8b6f161a0b4424980d106922d8422180170795110e1cf80d1034e228c34087190e2a0f521e5c0e300122d9412186a709ee08341e58b62884b0c6c1218b71149a0b445b7849304ee09ec0c283d10c1e154402181c918961e5c06884db0bea16d406382088813008c5b78b71149a2c340048b6504860b442498b6d0886028420c80b50516154455f80bc80470b445b7849316ce008c5b68c0d0142010c627874508120d6c3cb8365100a2dac5b28c3f097202fc09a440980462db40508b6f092616fc20c82d115e22bf405a8043181a313c3a2811700fa039c18c8b710692169413c8103051621640608c070aa22afc43a43f1938a068a1bbc31b169d0dd65b583e31d7e3aa45b2838f0ee61ea453a8dd911b213544c9852d16590c864038b6a81270284049846716c90b9e42c8b5a840f2d9405ec0a10b7e0b4442c8c4b03b2107405e8043034e1d141038116852f2db4050837482ef124c14b413d82ee2db409e8b6516ce20d40048b7103f32c54526880e82ef05dc5b0813d16ca19620bbc89516de05dc05085bf03f2123c20c89790bfa1cdc21184250b6a09441f841f996c204f45b28b6711c620d41908009112a0b9c2d3859f0ac62dbc0bb8a990f1e07e419e84f908121f32173c89505cd07660ec841886432d8c09e8b65112a2d9c41a88e10fae038c28c42af96ce20d40048a6702922db2128c0df1721041e5b18b6111ce041a0bbc00f00220ddc1ab417390b20c820a6c24307c20f6c162413d96de04f444a836d0f6504f65b5848516c62dbc24f8b610cda2d9c47380df01c60abc5b681bd04a22f945b8814d0afa293456c817302ee) (ReplayFast.packedGroup 6 0x22246278043094216fc0ec8b6101aa069c02d8b630d92040c5b887e3150600ac04381a716c61b2400c8b710b7e1f8c1688a83008603340b180c1011a153c30a89df06ce0f0c503408d80ee2d8c021816b03c6277c1ad8b6e810f021c5b580430a9e18541e184e8810f2dbc3a285f50fd2045c0b180c102d6078c1d9820680ef2d8c2ba811d0439016e00c8b6d0b7e0b44050808710b200645b685bf05a22a0c03b888916da016a03bc07700322db41688a83189e22242df80a10942010c5b582e116de2d9c0e4874506b6106408187e9022e0e845b080e7018215344738b7d180e235c2e6826e810f29bc5b387e90dc22d8202dcb7116de00fe5b08019189e0b4405084a100862d9c3a280890fd211641b386f503ba0d4c34b402b807e2d8c015836716e202245b5835b16dd00ae5b7801916da00ac62788890b7e00fc5b182d101421284021874508321fa408b8a6f10b21f8c4f381cd074100ae5b68b670056038c3f486f516c100ae5b6803f16c62dc408a8b61005600640c0803f16c62db41428b65047e274405082d1010e2dbc5b8811505f212845b0833116d602e45ec869a80570cc402d8b6b005618d202dc03f16c62db41428b6516de00641688b71022a0be402d8b6f00320b445b680a10942010c06f82410a4a045c0468251084e0d4c3bf834e80b7128402181a304a20c541ce8453039a13045b5880716c2275c020c24509ed00fe0208b6d0942006401f8bdf036a06dc7b18b711e4a38645b382d1014237640218ea91de6060c157808f022a1094260805b17b22aac5b58ebf06ce26145a182bf096a0c5420e8589088e0e742e2828f100207446cf8d8b0259016e5b98a4d156101065b684a116de06d40db8b6705a202840218041111230fc0d189850e8a12e45b0840d16d602fc5b288e30f0501065b684a116de0b440218041081a10545b281d516c101060da8b6f16e22db42508b13100a03a425a831509820c8417e403f836e00645b88b6705a22db4050803f0306023c1578115084a13045b5823516ca0d142d5403f96ce06d40db8b6f16da0b442508043050200fc18c892d01b203f41cd836713d900fe02182d1036a06dc5b3828116de027c5b88b6d017a2d94141845f0b8617142d58245008206545b782d10142128402181a30e8a12e408b80ab017e069c0b1805b02c200c423f804306ce0d6c17c8959007e2daa23fc3570d2e0e8408d8498850706540da81b700322dc45b682d101421284021841d12d613cc0d18745039a09e43a484b9022e0a0c02d803107420d9c17c894e868b117c4b542af96da02842df8c3f10b109465b68319151e03f2020c01916de2dc45b682d10942005418a835f01d224b4030876d098207344f38b6b0082275a05ecb67055e238c5b0409f96da006416880a10942010c2df8889187e146c04f87e303461d1417181a716c20734128811708b202f405f805b16ca25341d08a3d10850a065b78b7116da02842508725022a0c744448b650e8a0b8c5b088e30da2116437a859905020d4c07f8b6a845f128402182d116de2bac5b08b6b093603a4206841503aa2d92074c1b509422c4c40289e281932db42df80e9068a08bc211847f019211e223fcb6d068a108c5b7874508fd08be1178b6e8a5715e438785988a472b0450381e313520d9c59b451b96da02842df848f03b1142670c877289e7219c21744c78306100a0ccc2d103022262098ca35033204c2240c77f0e22042a20ac09501be04321ffc49316dd0fe6168822b07f10d4606f8b78845f2db424780a106a105ce0b98414844b049c09486ab16e5073e0e78225045d000e240800309e50dd600c8374813f027c5b640a791c6029a1fbc07507fd0886146822081d7048407542c5858a0fdc5b941bf96ce06fc5b943a38b7e14221b9c721022900d61b98034846b08d45b942918446000c148434780060d1a03fc07f098d0dde1d083770745142e4cb8ac70d5225845c983f289bf096449442118d0a089426f81cf8422073a031cd9f16c60084031422d9b3e2d8c0108dd904b5084611680030421024e0498b7283f307e45b942af855e2dca201c40316e514265ea8b72801300245b9412b800604aa26ac9e916e5044e0898b72805b000c016440180061002266c0030a350ff600183fc844b000c112428780060a1a198c33116e507560ea8b7282f305e45b944c190262dca257c93d16e512b6001875081f3000c07c402980522dca144c003051106ee0dd8b728337066c5b9420f841e2dca254cbb916e5129660d8b72893f30845b944858c022dca176c00305d90e4e1c98b7288cf302c5b9445d80062e62221c00308b910ae5ee8b72884b2ed45b9441397ae2dca204cbdb16e50f6e3918b72877b1ac45b9438b97122dca182c00306090e1600185c8868b000c1a24371800622f218ec00311690c462bd8b7285eb000c2b542e5944e2dca162c9fd16e5078600181e085670dc45b942ab92ee2dca147c58f16e50a164b38b7284ef225c5b94271863a2dca137c0030dc908ce00182848413000c0f041f58006184a0d4c38516e5067630f8b7282fb000c2d9417194b22dca0b7cc3d16e5053641f8b72827b271c5b94115949a2dca077cb1716e503a6001859c81a720f45b940a7841a239c5178b62807f27943c14023822a2ec4085400396e200fc0018b6f16ce)) (q (ReplayFast.packedGroup 6 0x384007800d091e0b22003cb7116de000c55f8b67022a0f945b680a1091e0094155892d06360f44017832b16c200c40018abf022a2db40508025091e24b418d802f07ca0aac5b089a9000e0b44021839700561182018c7e70bdd00be001894509a900960018025128a1352015cb670656104c42081af068500965b38003157e04541f2832b00862db424782d1014211242228b61004a06b40928b6d16ce000c55f811507ca0cac00380a10df621045b186c9005606040d1841d08be26a44a98aaa805700840218115157e0b4401587fb16e500ae5b2896b08be00ac46d81e51626135411783870722126c5ec801308ea21141eb4025834a06bc1f3849b17b20d9c4a980130f562dac071874508ea0ce427b841d009a0f5c5b18269004a0e4452f402b822a2afc0bc89530bde1f9c1e8402596da060c17e82ab17a624b2009c367127e0e02003cb7116de04545b68003091e03844a88367127e17fc2588b6a80072dbc5b3805b000e2dac5b8819b16da00ac01280311c32009402d800716d62dc40cd8b6d005602842508043000602242608403129625242a881810c2a2d843a2841303a5000e3d280191bb2016c0038b6b16e2066c6c5884b03fe2db4792802b0026000c1c781151d7a021c7548ef31b3e081408282cf06d226ec01e8365005e2dc45b684a108be0e4c107809907061bfa017c2cd1bde1d6418687730f52140c01784c31a2d00f675480071d7a00646ec805b16d62dc40cd8d8b109607fc102810506d226ec1678d9f0f4a00945b68f2505a212840508013020600ac001808700863bcc68b84c312221eb418687a90a0600bc22f842b04f203543a2869706ae0a9439d811701ca046c046403196c60224260894b129215443608b610e8a104c3f4402f9ec613ec5b881151d7a2dac7798b6d059a23640a183bb12363dcc13182230f4e21841df402580b6001c5b58b7116da0454250831506be114c24d40138006016c5b8800716d62db42508241047e2dbc4028013062a114c260401396da016c0018b6709422dbc11f8241100a09445b8811516c2001c5b5819b010e00ac16880a1008610bc3a28a6b0ffa1a5c01782030dea039408d879100620cc40d38b6300fa119420c85c502d5000e02d8b71022a0b445b680a10942010c5b2800900260914001811711762dbc5b381bb059a2c745b1898b04ee10743a286d70049000e5b78013048a016c5b280091bda2dc408a800716d6021c01582d116da0284250804316ce066c166898b058a09dc20e89e700fa3b4c0d3805916da016c5b38f25000e2dac5b8819b1c323d8c75e802b003237647548ef303762d8c1168205007a0414167875906d21dcc1d389bb0f5220347b9800280b3016420a87fd0106236a009c05b16ca002400c808700560b445b680a10942004c006800f002200bc5b788050e8a080c1288031034e23d417283a280272d940098b6f16ca001c5b582d116da0284250804301be12e405f8b67026900be1688043022e03845b7401380b62dc408a820f059a2d9a003c05b05a22db405084a100862dc408a806b00262d9c5b7809f022e038405e8b6f0962016c0358b6716da2dc408a801316de010c05084a105a2027c08b80e1012e083c1668479000e2db402d8b6f0086006405084a105a2027c08b80e1117600ac043806b0026025c5b0830116e204540848119023a083c0178b6d030a06041bb81a305c20c541e4841a805f0fa44e889d705c201dc19284c1005e0ea2003c01300d62db45b8805b16ce2dbc021801901421284168809f022e038404b820f1176021c0158115018206140c0837703460b841ee83e100020c541548085073a114c0eb8007041a02ac22840c18942010c1808b7100320b4405083e90fc609fc4eb85c5054a0fd440380850516136205ecb65041e0b32055c0e30b560cac555813b17421c3c3a9409f96da18d45b6805b010e01ac04b8b6701562dbc25080430602004c015801916e2045416880a101c211d4076820f059a2d9404f8b6d030a06041bb83430181027e3f180bd0b8a027a042c4a100860c0400c82d117fa02344ef83a1078e02143f940c193ce106a05ec11905a20fa44e889d705c200c426083a881572dbc169875d01c203b404f84b71269027e250804306021e445c3801905a2027c1d0876d011a0d0c2e18c46813f1fcc2e18a9c812f0d6c5b7401380d6021c00a801300320b445b680a10942010c5b7835b01be0c0404b81030d2e045c03780e5096e0b840d383a102c202362a68a7080d72db4046806b16de12c407f408d848a021c1688b6d01422d8404f818116ce2dbc04687fd03461dc45b188e711ad027e5b0805b010e09145b38b6d16de02345b881150032027c22f896b16ca238c0a4409f859a2d9411f8984811b0d6c5b680a109420c5420d880705f9021e02d802b00320b445b680a10306021c11a8b7116ca2d9c08a896b084e05fc212845f051e2dbc2d58b61168626145aa81891249021e015805b16d6060c1688b7107d2130202dc02b00320b445b680a10b7e016c5b180870306089c1578859164e236c5b8824516ca02343b88b6e811b2dac2748997149e0232043c019010e30fc125805b16c62db462788890b7e00ac16880a10942010c20c81d916de1d1440281170f7e2672046cabb16c1021e5b685bf08862db400c80a105a2) (ReplayFast.packedGroup 6 0x293c4b08245048e090c420836b0f722d945b188e309ce15bc27c8a0516be0f641c6400d800612c43f68b61147e0b4408f800700ae294452789610e4a174448a8a8303ea117c0068b74801f26dc2268b2b0c9615c4314846d001e09140fa845f010e223404d82d104fd003e4208abb013e2d8a006cb65013e02cc3d08b63029613da003ce190ba22d847b98abf08b6007400b80031a2e001c03d806f02be01f40ae80751c0603fc5b58ebd008e24fc27e832709d237641f38b631b3e08b46c5820505a2041400687a5087e027c2618c1306d23c9425e8243167e37b45438f6313b601fc26784fb00e23c0c060861b08720a1c48d84b3067a050c4ee87451de2084402184930392009c5244007957e2d8401d8b6304ae25445ec8b6b06ce1eac19f84b10fda0f5c2fa85f100ae01e401d8b6304ae2dac25887ed025e2afc1f28b6100062454059806d16ca2dd4479899b01d60ccc41b800f13fe27e4003826d152d01e607f807905a2095c5b5808104ae2dac0978abf07ca000c5ba899b017a304c5e8800681032d9404380bc80e3238c00186a912c228c202bc071010203fa01dcabf07ca17445b0801f002e000c21f809f11c6026c168803b05520b0c038808101fe2dac49f857300ae0b4404d833d0e8a036401b8bfa80af10e435488f30c1603ec0cb873f0a0900ee01082d101362d8404f88e3087e2afc1f285d100062454609824517a2092c13a81850b9e00ec168809b013e10fc2e8801701f6038c39f874503c20cf43bd8475134611b431082f080772dac02b833f09621fb42b7836b0daa141436880ed072a065c27c805f0606281401d40ff8ba20cfc258844081f7010c08b849281eb000c08a891d059903b604d8c4b05a2000c00086a916d61dc454c88ff01b1001e0928129092e001c0c2869e810f00840438b6281d3010c168809b003e00743bf848111761c2c1ea40e79ee60ff206cc3510345016e00c824313a206043cb85d303920b4404d8043003a1b74086810b0ffa1cfc0ad815d0412016c2fa885d0a9a030c1cf80f501f62f1206ac01905a2026c0018b7101b203f45b282a901aa242c1ed86bc81b30ffc5b8801905a2026c021801f002e2dac1ad80d900062dc412280e70486242c35e40e7848a2dac5b280e701d1036620888f504f20b9c43b8b65022e0b0415e80d90e8a0724221833b0bea11d407640fd80061aa4168809b07fe010c47186d10f06038c5ce866911e603a2076c26b103503a6471858881cf0d6c1ff84b10bfd03660018115087503561218410819317d40e487f3070a07242fa859106c103164b988a90569030678189730eed02f60018243038a304a05dc923053d02d63d48a7502da04aa055c02f0f5102561b2847280cf0084168808f03060604249804316ca090c063874500aa069c3a4858d00cd01561688c1100aa0254589409f96ca090c2eb83b68133051c0a28584812f2384303409196de12c423c408b8fe60aec165827903062a92009c7450d2e1164301400f96e204bc0078121023e251c416895116ce11ac0228b6f078a1b841e1400f96e2313c009800f16cd004e5b88abf025e240c0d28b6f16ce022c4188b65063a1cfc009400f835a049409785bf11ce1bec5b7848f06d62104243814516ca0c7407c84e30e7e1cac007408b96e22afc4818b6711ce1a9c009408796ce28ec37e86fb0032000c5b8812f164a11345908a4081070dec4cc81e680b7301c02d4007800e2d9203bc0a10942045a035c1831699016e2e3820880b3010c3c1404f9d7a1ea4781813116d5011e023804f13722dc45b5801900420acc5b1404f80422dac5b18019064e2dc2023cb6b008e00845b18ad90032292c17a400b80423674005404780422d8c00c8b6b05662dc201ecf07008d00c67798b6d06fe079a017cb651bde230a015c7590a11009627482430785003612c84df09fa19ca001c00316dd001e470836e8007001c0018b6d091e00345b1802101420b442df80b50a361064012802b06ce24fc5b5877100620b9c2d08a99018600ba018cb6b16c601441ca402f80422db42df80a105ce166c1d880bb05f900ae0038b6d16e2000c55f83e715561c9418e8b65025e2d8455d8245078500965b0800716da00345b18021016a16fc24780a108320b446278003004a03241a386d7048a092c5b284ff0056031406381e1084611e2015ca99162600dc45b837d03d20e5a012cb6d016a16fc16880a116ce123c07186f5116e05cc09c80c515310036006800716da16fc2218b6d001a000c5b8802501c204e41b988ee804b001c5b685bf091e028420c80b5001a2a6406280c702fa108c241400d8056001c5b3800d16ca23845b88003064e2dac09782450b2616842cd858914da16dc16c8025133629045b0402b96da00345b28b71000604bc55f802b01c6121c1e183e480572db401580a105a2001c2df848f10b200345b28b71000604bc14b8933012100ae0068b6516e2000c097899b14822d82012cb6d091e028428d84190222013c03e81a70176022c3cf400d800e0034012802b01c628ec5b0402b96e2000c097802b14a229045b0402b96e22db4001801312a100961218b71000e2db45b38003064e2dac2478c4f01420b442df831d16c20ee407c84e30e7e239c02781fd06b61bd405f800f8d2e0d4c295400d80062dc45b6832716d6)))) (q (q (ReplayFast.packedGroup 6 0x94023824305da11745b88b6716c606540c78d9f132e2d842748a4f12c23dcc56085d7070a17d42f8803f060a117c7b1840d00223bc46ec8f25000e000c70c857105fe2b5461b801509e22c4c0d186c9175206ac1d5820d05be21ec4d28b7500be01242bc80990696147c3f388cf118228f42d881cb1e062454016400f80aa0194196821f089a3aa40078f030a5a02d47c2880d14c22844151406d947a25b47818ed5001d019e0238dd916d638645b3802f00ce0bfc56c8b6300ae063c6c581a309d2265c0d58b7680cf2d9c0238e191bb200bc47182d116d6001c02a8d8b00ca015c0448327047a0d9c22589491a062dd447980f7024a29442c48059829e2b3202bcb631b3e1e942ae405596ce13a44cb8ac7149e252c5ba403f9a2e2d845b3863109c2076c0c78d9f1b162b6404482e911ce19b44cb832506ce112c4a4894b089a21046818195013201a41a987390d2e156c3c7400d80061aa45b08b6700190096272879716e2138c39f8f730e4a2d9c5b5845d0086124c003849b11f62afc22980d1073e00fc5b5845d11f62d843928b6709d2010c168849311ce0f2c5b08b6711ce2dac22e8ad9000e08ec392849b157e3aa468b8e19008e37642748d8b109607fc012810506d20b3c0088ef11e4a08f437a88d7005e019c09f809d1b3a3c0c1bd84c311b2100201fcb63011e015456140259b16076c68b401592ca033c278401196e22d9c00a801116c61174193803f002a0c542484015802a2d941af8365095a11dc54c80a1091e2d9c5b088e30512139406c80bf05a2016200ac31d09ca1e5a008c45d004202842df8493000e00445b884e9149e1c944cb8015004a2d940d58b7516c100563758a990511004662782d10086072400a801101c220240db86e906ae1a5c03b8b6100d6025402f85f506a603943aa805b034e216c2c08319083e2d9405f816b048606541504015804202842df849305a2010c0e48057002a092c06f8b91091a12ec34b827b00ee02fc2fa835301ca1e0c1948b61041a238c22c8b650b020654207898300be257c2ad821a80af068c36a86ea804b00945b8404583322142013c6d516d60d5445980a5004e069a01dc0430aa2023c0d8839e804f1b541d7400f80060da44dd82b9004613ec007402383ce266412f400d89d2142c4cb8a9512c211a2003cb7108b6007c00e80170006001c75480190086376422b809b05a22dbc2498d1703da07fc5b0805b0046001c00c809b16de010c168849316c2016c0138b6b00ae0914006806f08ea01b403a800d16de01bc23a80070032026c5b0805b00ae09140138b6b11c620cc418803b008a1d1400084ef0e2e15e203ac03b021611c42c588f48047045448e80f51ee62d946f781531e4a200c01180f516ca0aa40598115000624744018071097e0cc43ff8b6280472dac75f83e315360afc7788023048a217c1db83790fde3d8c5b18d9d0c62065c29187591b16269c26189bb0266142426787a909f629d4130891b080e098c4238a491e0e241433187531e05008e08a802280e3007c00b83b706f2029c12e406d848a007c00e801716ca027c05982a90bae217c036406f96de0034070809b16c2016c02b82450eea1332006cb6f000e006404d804305a2124c5b0805b00ae09143ba811700f600340c0880506922dbc00380190136010c168849316c2016c02b82450eea045c03d800d0302201447a85b902ba01f40ad806f172e009c5b581c9003e005c2fa858b180e029c42e878300e2010c11e83b30f9a2d8c0b580c3162501c604f806d8536065c100405b81c61bd45cb4057800e010c00c82d116de124c5b0809b00ae2dbc5b0802716d613dc5b1809f0076174439f843f05ea1d1423a81c680af045c03d806f00fa00340c084f716c6010c1688b6f09262d8404f88e306a220140138b6b0136174407e8439067a03645678012807703f45b0402796de010c16884930136007c00e803b0f16038c036807100da001c00c8b6f09261e2c070802701be038c01d835b09620b4404d801f002e09142e880570e7e0dc4053800d04f6060422f87b90e8a0c6c000805b11e604ec3a981f713f603a202dcb6501661e8446f805b0c861c3c4fd8a010b3101c627b8b63013e238c27f89870ea61dfc387810a80db2dbc25887ec808b0b4404d8181189609fc2c58c228077001c5b7835b0962006401d800700322dbc3b88027013e12c41688043008a03f43f64045813e238c1ad84b10926026c00f801d0f16038c3f6856f04321b4402f8b5f0ea627ec4fa877f09020fb40ab810a80772d8c4738089158e0cfc3f680d50ae226441eb8bd106b612c402182d10926026c00f801d0f16120c071857901921d4c38787910215009e00e8017189e16fc2a98315015a0362007c287005e2b8a006c27517a209fa003cb6f157e000c0138b61000e2944527800d16d60c9c5b1809f001e091455d400f96c200345b58007008e0c9c5b1809f087e0b445288a4f0ba21dd4007811f16e9009e08a891d07ca200c204893f128a2dac1958023867e12c42d589a2801f026c49f8a51149e25843928003122a005c22684ef0356192c326804503461dec23683f7004500360038a5116c2293c4b087250ba2000c48a8abf002e015c0078b61000e293c528800d048a009c4208818804f12c43f68b610d9a06b4003833f14a2) (q (ReplayFast.packedGroup 6 0x12400682430e7e08cc23a85d316ce11740078b6101c60d6c003802316c613dc4188863005a0094021800d16ce11740118b630092038c0078b6104861cfc11984f710c60b5423a8b7106b6001c0008a4f0e8a060401d800d009200043a281930e7e008c5b185d3105500ee1c48ab1012e017c2a883fb061500b65ba8b030ae20cfc00a4025801a2d9c0118b630092038c0078b610e7e13dc4198b71158200945b38b61001a01240118b6301c613dc43188e911c6199c3f0860c804b0094226800101e21a6c3a240238092003439f80df0366003a006c049001a09145b38b6111c6038c28c400d96ce37b40068023024a047c5b0812716e9009e021877f0199008e22e8b67000e003c249835b16e2008c02c802700462dc4007835b09262d9c22e8007005a24fc4a58c3700762b32016c023009200fc0e48b6708ba003c1ad80070e7e0dc42b7843f0e8a0cec04884b10bea00b2013c05516ce1174007804901be03841ad80070ade009a02ccabf007501565b88b6708ba003c1f38055024604dc24d872509d90156024800f034a00041aa8744805b0c2400a858b0115008e70c803f1bb22d9c22e800f1a2e07b40ff8d8b03b604141b4875900922d844718b7101c63bc41f1800700062d8c6ce84f709863dcc418883300462d8c43e808880473afc26f8055136e3aa44dd82b9004600b453a87a90ee610dc3c984ca80ab2d9c22e800f00921cfc5b8835b000e2b1c2b885d1041211d419f8014805b3d8c5b3845d1e4a13ec5b88ef1007e001c0018e1904c2246c1fe89dd128608441758992801b37b45b8804901c600fc6ec845d1a2e2d8470c83371a0600b40068b631b3a18c42aa87591ee6088402c8ad900a901667b18b6708ba3c940018ea9015e38640078b611a2e00fc6ec805906d2178c2f58ef107c60f3c01184fb16e2001c75f87a914ea098448d83fd13ba250c1088993000a1344175400d96e2012406f80e116ce1174007835b000e1cfc2b784ed001a009a02cc1ed03fe04145d381fb00d100b65b3804901c611740078b6111c614644188b9316e20d6c097802d13221cb2024c00f168500fe007802116c62d8451d80e3168500b655f854114a22caa005c24d00163762012cb67005a121a00ac50f113e004606d83d6801f3d8c0248f031c32009400780471bb200fc6c5884b03fe214c1b482cf16e22dac0088ef11d7a2d9c22e8f25000e000c02c809d06f613ec0338f73064e3aa43d4805d1236277410880151f063e143d3834b0f321484356829880cf2d9c22e8f25004a011c6ec8e19007e362c42581ff059e01247818b6b00223bc4007885306d2016404e837b09f62dc46f68ebd000e000c6cf8f731a2e130c0338ea909fa0b6c48d89dd042200547c18f850f4e0bac3cc85210d5a14ba033c03f1b16367c68b84c31ee62d9c22e8f25004a011c6ec8e19109607fc16780491e062dac0088ef1001e214c1b48059013a0dec27d8b711bda3af4003805d12362774108801506960bac3cc8217009d016601f8d8b004a011c6ec8e1900b22d9c22e8f25004a011c6ec8e19007e362c42581ff059e2dac0088ef100923c0c0078ded0eb21dcc19789d309f62dc40038793101a24bc4298f730422277448d8777061a0c9c754405980ae345a024cb6108ba000c5b88b6b0d520b440078b6516ce001c02480e30dea1bf437d8961089a06bc24d8abf09261234402814f00e501260078b6516ce238c22e800316e22dac3548049129623cc28c404996ce2dac5b8845d001e2d9447180030d5214644188833026d00fe5b5845d16c22dc40078b6500aa2d9c2748a4f132e25844748b75023e30dc3f58a44805b1bf437d8500804b2d8422e8b71004a003c5b28b6b051a367c56c8054804b362c13940158d120a4c0e7400f808e0b440128b7104860bb42f885f5070a10342eb8b6b00223bc46ec8ebd08ba3c940018e1916c2345c0f681ff007e0b3c082836900ce027459f800f1b1600545b082d116e22dac5b3845d000e2b64044832700ca0d9c2258949005a2dd42438141024a286452880e300b100b6012804704860bb45b5845d16e22d9c193804301122524225836715b201945b0866d11ce003c6ec8d1703da07fc2eb83850bea17c401f81051c320b3c1688f63005a01b4566855101a20e7c26d829d017e1cbc19480e30bfe043c21680b6802b2d8c6cf818f0f4a130c0378b63031e2d9c22e80070ae20bfc00a8b1303461b241d580370092028a037c06f16ce11745b5806516c201d4092812716e901d65b38b6b00ca0b440038075089a00044a48b5d15662c4c2a8804309260bca03acb6711c62dac0038065158e21fc0a088f3159a11341b3844b0b12053a037c21f11b2008c0a1826100de250c51a8ea9127e2b1a037c45d1e4a039a036cb6116ce239c0928099108100b65b5845d064e3aa47b9808900223bc40238dd91d7a3c9470c806c801f011c6ec8d1703da07fc22e8b6b004a175c12182ed070a17d42f88b71007e041470c82cf16c23d8c0088ef11d7a2d9c79284e9132e3dcc527800f15b2022419388e70cda210402a83f31d5201b404c400f804a011c12182ed16d611745b88b67132e2d842748a4f12c23dcc2068d170bae0e142fa85f1007e019c70c8dd903da07fc0828369059e0c1422f8f6300223bc475e8f25000e000c5b1800f16d6) (ReplayFast.packedGroup 6 0x2d0c792801900a23bc475480af1c32003c6ce8dd904b62dc401f8b67004e00f406c815306d2178c1f18f7316c23d8c5b180e3009a345c00880050661004600384e11d7e0d2c008405180122dbc01385db067e12c40078b6316ce0d6c5b088e704ca10f43e480a116aa06842058858804f2dbc19f84b116da009c001402b80122dbc5b3802b16e200f45b0800f16c6021c04e80bd099202442ee8081012a065c0d783ef08f901365b7800909622ecc19f85db10d213ac27a403b805600ec0434027801210f42ed817480432dbc1ad847b092500464dd80aa801f2dbc0048b6716c2003c0108007032a15bc258840d0aae176c19f8b7100b21c9421880e906b6036c2518011042a0a9c0c38b55168500865b780090ee21862007cb6f0012003c3b88618801f2dc40048b6f004237641168d9f16ce345c2708105032a001c031808516da0e3c01e80e9007e176c6f78759134e0adc013840d08620164007891513660144251400f96de3c94042802116ce3d8c19f84b101d213842b78f73000e3bc46ec8ea907c60d6c2f1800f016a3afc02689bb06963864055400f96de00247928ea9010a00845b38f630aae3c0c07484e11ee6001c77887a50ee20b446c584c3001e17ac04681b503020fe4035834b018902360048b6f1e4a0d6c1f184931d52376423e80c7100e38641a588d9017501665b78b67000e1544560804316320dac2498058804f2dbc5b38007004e0ffc1ad8058804f00245b7803f010a2db401e8b6700aa020c0438029048a176c0748007011a0f941ad80df15560ffc09d8027140a0562046c08516da00fc5b3803d010e01bc48680c100aa020c00385c1067e0232013c0090ade06545b382e117161db41a980d7004e160a046c00916de15bc0ca81df041502165b7800916e2123c3b882d106b6010c0428245085e0c5404c808d0372152404782b1010e00c42ee84dd139a11ba046cb6f0012123c0108b710ee202142178315013209141ad8b670006001c02c803f019a021c2f089d50f9226a4205896a810b002401080a116ce307c04282e1000e00245b7802105a22ff40c5848f06da0b841ee83df01622f3c5be408596de0024021877105a202140048b6f0042028460f835b16e22d9c0468b6f001200840508c1f00860d6c5b08bc900122dbc247836d008615240b281b900422dc4047877105a207cc570831b01da069c3648399114e0eb4171408d800e02d42588b8a810b02140dc81f315c2066442783f1167902160048b6f0042028460f835b16ce001c0428b6f16ce2dc4003848f06b6016406d4085971612ac25b8b6f001200845b38b7101d2065401f8003007a176c1188007091e0d6c02c82d117fa010c042808d122a26a436940b181620022073c0671749039618988b0815702ac05b40bb89a602de0018923017629d427d800b123602da034c129024e039c1e9400996c22d945b388e300d200245b6814880132d9c5b28069001203945b840ed81420aa42f2841081d70b642bc40239246008a074c00501e9031600280c48127001404940e7800a05c2072c00503f1038600282b281bf001426040db800a130206cc0050599035600281be81a7001411b4009800a0022067c0050445033600286bc81930014089401b800a006a060c005044902fe002853b16e502f600282dc816f00141314029800a00a205ac005033502b600284a8814f001425240a5800a127a051c00504fa2dca04fc0050909027600283a4813300141c94097800a119a04ac005123d0246002817a811f00145268b72811700142124089800a1012043c0050b55020e00287c0810300141de407f800a0e2a03ec005121d01ee002831080f300141384077800a1af203ac005035101ce002819c80df0014195406d800a05ba034c005060d019e002814c80ab00144854049800a04f201fc005022900f6002891c807700140774031800a16ea016c00501a500ae4ae8005800a2dba006ca35001a0a547788942804b1544021839e80470a7c018400f9bb22d946f7838f00550036262803c801709841dd8b6c800b001400783590b7e2d0c2e889850e7e091c0fa400588ba2d9c0078d1703da00fc6ec81ff00163864006815306d20adc5b28243071e37bc7b18b710092037c07080e31de22d841f1835b09263c9400380030046239c2bc80f90e7e0dc42de80251b3a18c4017831f005a12c4289833f0bea020c27d80051236098453a851113b600ec0218d2f1a5a05a439c8167011a0f7c1358327073d00ee31b8d0301e623343878c1f1b160b8426188d900aa2fbc3a980c0800b11740118f731ec6277400784b116ce3bc45b88e19007e345c0f68dd903fe00340a98369004a18c4017802d1bde1d646ce8b6500921cfc001892701c62d84473857909ee0e3c1f1835b1e4a001c14882111f063e143d38577069620340028a8107c200ec2888a75050e250c7818a1100ce2d84473843305de2d1a033cd0300ce2b6451e810680cf13446f78ef11e4a000c75f837504ce2afc48a812f1b1605540a582d680ab017c336830a80772d941c78def1a2e276c46c82fb0986340c4668d8a805b0f3c26b816c804b012439f800f001a155c5b24023801e00345b18b650092037c0708355020100365b8804901be038c22e800f16c2003439f8023004a2d9c27b82f7011100960d98b628047))) (q (q (ReplayFast.packedGroup 6 0x3400a805c801b00fc01e800d00263dcc00d400d80c61e04006806d00de005a006c0031e4a00540064029805e0104022807b008e00d401481ab00ca00ac00980a516e100ae2b8802b00e22d8c2a88043004e01cc0338b1880e7021404380c7018601ca043c06717c22dba042c21316dd0116016804480d3004c034801080cb004c0088b7100c9020e009802d0e0e0042002c0670026004400284c68103004c5b88011000a12ba038c0130022037c5b8406380263dcc067401d80e2018c0378019003a095202fc06f00bd01fe009801116e20c9a029c07100a501f601682d100422202023c02d008d01ee5b8807d000501e600388a880ef001c364407592960042004c195001101c6038807500da212a03ac01903fd01c6035815280df01ac6f7406d80ce362a035c01316ce03a45b8406780262dc405a8010800f004c0038b6680c7003c253405f80321d6202dc0150f51016600c88d880ab00745834053803a269a028c015167d013600a89ba802f005c31980088097176c0044047804202245b340458042021a020cb7100061aa4008403f9e4a13ea01ecf25123500ee004840d16dd00e60378b66806f239c5b3403580ce2d9a017c055000500b601f8b7080572b640084029805a2d9a013c49316dd007e51e80108027007c0098b62803f007c29c8b6f003e2ecc3eb402596ce000c5b8806f0191007e2a4800316e200245b78021007e176c2b181950a1a223c0dc8c4505a2032c30c871b038600dc2a183c7110217cc28e8517003e07a40f8818500fd00865b8803d0005007e00482290d92257c059844f02ba2b2a001cb6f0012000c0108b6d003e19fc050848f004e2db42e18024804f1064210801316c614e44f9402596de00445b3800916da000c490802117d217cc00f8b61091e273c244867f0966103405082d1037a010c02d87310346116452181dd141206445b140218006007c5b68238803f2dbc0048b6d00062ecc0de871b0e8a1baa009c011002603845b8401380122dbc0088b6716c22b642ed801316da2dc401e803f01b2007c29f853d0a6a1f5c0718b5501aa01c40698429008a1274389401f80222d9c5b88b6111ce2b640098b6d003e034c010800900222d9c5b785390a6217dc2f98b71007e2d844738ad90bb6004c5b6824f1582034c01680750f0a02b416886a7032e05441a683170a1a14845c2879102ed008601686a70fad007e004801116ce2dbc5b8803f00262db401e80d916c2176c20684930152026c038805b0081004e009800916de00445b38ad916c2239c073824f01421034490801f16de06bc16887fc803f02fc5b8401380222d9c5b7849316c2239c33680a106c606645b882d100b6010c009831501c21d0a00ec38f001100666ec8017801e011a00ac00f1d7900465b5800f802a2dc401f801900222d840078b631476038c621803500562db200acb6f001e2dc401f8b6116c62d9c473801906da005c00e8ac101ce15845a180e3015a122c00a401d96de2dc401e803f00320db400882d1188a007455f89a90f6614a429f8052803b2dbc00c801109260d7200bcb6f001e2d9c5b18b71007e00445b088e700320db400b8b6d091e028400e80e316aa267c0d080ad00ce02e42458b6f00320db400884b108c500765b68c43003100565b78015002100665b7800f16c62dc4008835b0032038403d801480332dbc5b8803f06b6004424983e1004a03c406d82c6802b12c421a401180123c945b78f6316e2003c6ce8b6316ce38645b088e7007e0d6c7b980110076376412d8533002a000c00380e9007a015403b834b02a6176c041824500ce00b40148369056e0f4c04b80eb1d7e24a475489bb1a2e124c1f184e1005e1ea405b8ef1014202e40788ab1096228144c88159049100560048b6f16e200fc008801d16da00f402a85db010600540c683ef05a206f40218c450e8a27e4129401596de006400a87af034d00765b780090032124c00a8b71007e0d6c2ed801d0012176c0ba401d834e0cd442b82ad0a52149c01c84bb0096064c06e401980122dbc00a835b037a00645b6848f003a069c25880e50d2d00760048b7116ce00fc008803b01420b44049808b030601b41d1896a803300245b78b71007e005404f85db07822ecc29c8020802b002419f85db16de12c45b7835b08f22dbc5b3809b0ac2003c5b1835b16c2239c29c853f0096065c10083cd00be0ed45458019004e00245b785290a7e14e41f5804b032e003c5b18b7116ce0d6c5b088e70aca158410083cd002a017c1da8a8b013600740c2801f08be00f420b402796960eb45cb401f96de124c5b8803f06b60f4418d874280332dbc00481930a72007c5b88b67007e004401d800f16c62d844738b5503421d143f780a318320c3a00ac00916ce2d840078b6311ce017c1da8a8b16e200fc008803b055200545b78b6716c2003c5b188e700be0ed45458b71007e00441ad8515120a20540f5818500f22db429280e30ea50056236809f16da00545b78b71007e027c5b6848f030a029c4b1831b0131005600a8b55034224c200acb6f06b61492008c00916de00640268b71007e003c5b18011157e03c407085db067e12c41ad832314e614e400a401980122dbc5b8803f001e2d8c5b38011157e03c4258835b067e03841eb8027013e176c003851f0a0e063446987c88023) (ReplayFast.packedGroup 4 0x1f4781834100762c4c00a822b00ee004c003834a8027006400f801306323bc2009c01300ce00cc001401f800e3dcc0098f2501890066003820a802b0b44033802d004207ba007c02d0c09002e0128121023e01d400586f916cd002e70c8b611a2e002c036801900ad002e013800b0cd20042005c00b00da130a005c05b0e2e1c34005806b00b1002e49180230bde002c00a8a34801700fc1228295005e002c00f803d00c63c94007804e805f012c2c18b66804f2d9c5228010804b006c00680050086009c0128039035e00bc0388b610aa200ec018880516dd00c6018839f006a0c6c01b8007092900de58988d700fa0704063803711d62d9a01bc19f006e01140238a390021011e02386230005011e003888316e10116025877a806f20845b8403580ce0b44003873a806301845b7402f805a0084018401d803a00ae029802900bd0026004801a8053005c033820480372d8c00bc00d010601a403a8039002e2d045b3401789ee2d82006c00d00fe020c00b806906ce112c03a855100860e7c068803916c200dc353801b03060b4403386610021006e168810f16dd005e0098b7101b60042006c0811a0600340368272801b017c029800d00de01b400c8454801b0154028802916c6345c3d28d9f1e060074754800500b63d8c03c89230046)) (q (ReplayFast.packedGroup 1 0x3aa4002804d1ec601e4005802b0036002400e8f631d52013400280430002001c0248002800f001c5b8890d0005001e020800712920042003c00f00f6) (ReplayFast.packedGroup 0 0x204015801b002e00a400080171b3d000600680010f4a006a000c01d0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400084004000000000004000000000000000090008420000420200060000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400084004000000000004000000000000000090008420000420200060000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400084004000000000004000000000000000090008420000420200060000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 30, 45, 53, 58, 77, 82, 87, 100, 103, 170, 218, 230, 235, 250] 0x400084004000000000004000000000000000090008420000420200060000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j11.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j14.mp hpred)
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
    exact (j5.mp hpred)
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
