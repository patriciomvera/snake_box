import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x13a2340e80d)) (.fork (leaf 0xc217c2d84f) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1035ff3fc)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0xcdd94242)) (leaf 0xfe1ec3986b)) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x137e684ce)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1da3ac668cb)) (leaf 0xe21bc3384f)) (.fork (.fork (leaf 0x1021041f831) (leaf 0x11b62f26e)) (leaf 0x388350660c818a30842044))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xe7dc8250)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x14785e)) (leaf 0x1e23bc758cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xa213c2684b)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x2b7))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x110619268)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xdcdb224a)) (leaf 0x19a2b44688b)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1438d6)) (leaf 0x1be36c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x11d88a)) (leaf 0x1e83b0740e618829032)) (.fork (.fork (leaf 0xd216424809) (leaf 0x12a64d276)) (leaf 0x1de33c6384f))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x12d8aa)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1626bd578)) (leaf 0x10ea1b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(prev h 23 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(inc h 8 4 (by decide))⟩,(up h 61 [63, 57, 53] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 38 6 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 55 [56, 51, 39] (by decide))⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 30 5 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 15 7 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 27 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 12 6 (by decide))⟩,(up h 70 [69, 86, 102] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 111 [109, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 57 [58, 59, 61, 49, 41, 25] (by decide))⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 34 7 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 50 7 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x14227c1081f)) (.fork (leaf 0xe619c31823) (leaf 0x15587a))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x10a60d418)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xd5da4246)) (leaf 0x14622c41803)) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x13d673282)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xb5d64234)) (leaf 0x1021c436869)) (.fork (.fork (leaf 0xce13c24847) (leaf 0x12363f272)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xeedd63aa)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x15b6af292)) (leaf 0x3e87b0f41e638859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17a2b44e88d)) (leaf 0x1d61bc3582b)) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x11562326a)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xe2dbe24e)) (leaf 0x1aa2744a893)) (.fork (.fork (leaf 0xe615429813) (leaf 0x149e8c288)) (leaf 0x1da3ac658ab)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0xc658523e)) (leaf 0xee1cc2b837)) (.fork (.fork (leaf 0xd616c25843) (leaf 0x132e5e27c)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0xfe5f525e)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x14e8ec)) (leaf 0x2102202402803004))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 25 6 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 10 6 (by decide))⟩,(up h 65 [69, 81, 1] (by decide))⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 40 3 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 1 5 (by decide))⟩,(up h 56 [54, 52, 64] (by decide))⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 32 7 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 17 7 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 48 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 53 [55, 21, 117] (by decide))⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 28 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 14 4 (by decide))⟩,(up h 74 [73, 78, 106] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 43 7 (by decide))⟩,(up h 117 [118, 101, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(inc h 6 3 (by decide))⟩,(up h 59 [57, 43, 27] (by decide))⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 37 3 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(inc h 22 3 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 53 1 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x7e0dc0f817)) (.fork (leaf 0xbe15c2781f) (leaf 0x153876))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x107607262)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0xd1d9c244)) (leaf 0xf61cc2d83b)) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x13ae6e280)) (leaf 0x3e86f0dc1b63284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xb1d5c2b6)) (leaf 0xfe1bc3384f)) (.fork (.fork (leaf 0xaa12422843) (leaf 0x11f637270)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xeb5cf252)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1566a5290)) (leaf 0x1ea3cc698b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x20238440861)) (leaf 0x1d21a433849)) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1358ba)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xdfdb824c)) (leaf 0x31c3385709011e2284300e)) (.fork (.fork (leaf 0xae15429843) (leaf 0x146685508)) (leaf 0x3b0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0xc2d7e23c)) (leaf 0xfa1d42a835)) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x13d84a)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xfb5ef25c)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x165ec4586)) (leaf 0x5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 24 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(inc h 9 5 (by decide))⟩,(up h 61 [57, 45, 29] (by decide))⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 39 5 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(prev h 0 4 (by decide))⟩,(up h 55 [51, 63, 39] (by decide))⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 31 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(inc h 16 7 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 47 4 (by decide))⟩,(up h 121 [122, 105, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 52 [51, 36, 116] (by decide))⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 13 5 (by decide))⟩,(low h 71 [72, 69, 67, 87, 103, 7] (by decide))⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 42 7 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(inc h 5 3 (by decide))⟩,(up h 58 [62, 42, 26] (by decide))⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 21 4 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 51 7 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1622b41882d)) (.fork (leaf 0xee1bc33863) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x10d613424)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xd95ab248)) (leaf 0x15226444809)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x14167b284)) (leaf 0x3b83f0700dd1a83304e05c)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xb9d6c236)) (leaf 0x1e61ec39863)) (.fork (.fork (leaf 0xa212423809) (leaf 0x126e46274)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x12c828)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x15eeb656a)) (leaf 0x1ea3cc6a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1da3ac568ab)) (leaf 0xfa1b43584d)) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x11862926c)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1288a0)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0xea15429845) (leaf 0x14d69328a)) (leaf 0x3e8770ec1d63886506a)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xc9d8c240)) (leaf 0x1021e434839)) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x134e624c2)) (leaf 0x1ea35469855))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x130830)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x1706d929e)) (leaf 0x14620c11803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(prev h 26 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 11 6 (by decide))⟩,(up h 68 [76, 84, 4] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 41 4 (by decide))⟩,(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 2 6 (by decide))⟩,(up h 57 [61, 49, 121] (by decide))⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 33 7 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 49 7 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 54 [53, 62, 38] (by decide))⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 29 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 44 7 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 7 3 (by decide))⟩,(up h 60 [64, 52, 28] (by decide))⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(prev h 37 7 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x7a0d40e815)) (.fork (leaf 0xbe16c2b81f) (leaf 0x152874))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x105e04262)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x122814)) (leaf 0xfe1ec3583b)) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1408d0)) (leaf 0x1be36c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1be36c6b8d3)) (leaf 0xde1ac3382f)) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1388c0)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0xe95cb252)) (leaf 0x17a2744681d)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x153ea028e)) (leaf 0x2023c4778e9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0xb215c2a853)) (.fork (leaf 0x1d21c434867) (leaf 0x2bf))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x11161b434)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x12689c)) (leaf 0x13e2444788b)) (.fork (.fork (leaf 0xc214426811) (leaf 0x145683504)) (leaf 0x1ea3b4728c5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0xc0d7a2f2)) (leaf 0xfa1d439835)) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x12c651278)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xf8dea25a)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x164ec2582)) (leaf 0x3f47d0f41d83705e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 24 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 61 [63, 53, 29] (by decide))⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 55 [53, 51, 23] (by decide))⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(inc h 16 3 (by decide))⟩,(up h 78 [70, 94, 14] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 46 6 (by decide))⟩,(up h 120 [119, 116, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(prev h 27 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 71 [72, 69, 79] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 42 5 (by decide))⟩,(up h 114 [118, 122, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(prev h 4 6 (by decide))⟩,(up h 58 [57, 62, 26] (by decide))⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 35 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 20 6 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 51 5 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0xde19c17827)) (.fork (leaf 0xee1a433863) (leaf 0x185703604))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x10c611266)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x124898)) (leaf 0x18628c41803)) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x13ee76282)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xb7d68236)) (leaf 0x1e61d439863)) (.fork (.fork (leaf 0xce15c23843) (leaf 0x125643274)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xf0dda256)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x15deb4566)) (leaf 0x1fa3d4798e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17e2dc4f897)) (leaf 0x1d61ec3582b)) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x116e2626c)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xe3dc037e)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0xe615c29843) (leaf 0x14c69128a)) (leaf 0x1d632c5586b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xc7d8830e)) (leaf 0x1ee1dc33857)) (.fork (.fork (leaf 0x19a13425845) (leaf 0x133e604be)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xff5f73ec)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x14f86e)) (leaf 0x3f07c0f01c030040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(inc h 26 3 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 65 [81, 97, 1] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 40 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 2 2 (by decide))⟩,(up h 57 [58, 49, 121] (by decide))⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 33 4 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 18 4 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 49 5 (by decide))⟩,(up h 122 [121, 126, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 53 [61, 21, 117] (by decide))⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 29 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(prev h 14 6 (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 44 5 (by decide))⟩,(up h 117 [101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(prev h 6 6 (by decide))⟩,(up h 59 [51, 43, 123] (by decide))⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(prev h 37 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(prev h 22 5 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 54 0 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x4207c0e81b)) (.fork (leaf 0xe61ac33863) (leaf 0x154878))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x10960b414)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x123896)) (leaf 0x1021fc3d85f)) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x13be70280)) (leaf 0x3e86f0dc1b63486509a)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x11a804)) (leaf 0xfe1bc2782f)) (.fork (.fork (leaf 0x9e12423843) (leaf 0x12163b272)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0xed5d3254)) (leaf 0x17e2844f897)) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x1498e2)) (leaf 0x1ee3cc69873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x2023c440871)) (leaf 0x1d61b435863)) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x11462126a)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xe0dba24c)) (leaf 0x16625449883)) (.fork (.fork (leaf 0xb615429843) (leaf 0x148e8a288)) (leaf 0x1f23a472869)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0xc4581300)) (leaf 0xf21dc2b837)) (.fork (.fork (leaf 0xd613c25843) (leaf 0x13065927a)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0xfc5f13e0)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x168eca592)) (leaf 0x4e01c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 25 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 63 [64, 61, 47] (by decide))⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 39 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 55 [63, 39, 23] (by decide))⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 32 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(inc h 17 4 (by decide))⟩,(up h 79 [80, 75, 95] (by decide))⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 121 [123, 105, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 53 [54, 49, 117] (by decide))⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 28 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(inc h 13 7 (by decide))⟩,(up h 73 [74, 65, 89] (by decide))⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 43 5 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(prev h 5 6 (by decide))⟩,(up h 59 [60, 43, 27] (by decide))⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 36 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(prev h 21 6 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 52 6 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0xba15426845)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x10e615428)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xdbdb024a)) (leaf 0x15623c45883)) (.fork (.fork (leaf 0xe214427849) (leaf 0x14267d284)) (leaf 0x1be36c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0xbcd722e2)) (leaf 0x3c83d0740e618829032)) (.fork (.fork (leaf 0xb212422809) (leaf 0x128649276)) (leaf 0x1be33c6584f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xf4de2258)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1616bb296)) (leaf 0x1fe3dc798d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ee3cc5b8b3)) (leaf 0xe21b42682d)) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x13783e)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xe6dc6250)) (leaf 0x17a2844e895)) (.fork (.fork (leaf 0xea1642a845) (leaf 0x14f69728c)) (leaf 0x1da3ac728cd)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0xcbd9031e)) (leaf 0xfa1ec3983b)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x136e664ca)) (leaf 0x1ee35c4b857))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1025fd3f8)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1736df2a0)) (leaf 0x15222414809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 26 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(inc h 12 4 (by decide))⟩,(up h 69 [71, 65, 85] (by decide))⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 41 6 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(prev h 3 5 (by decide))⟩,(low h 57 [58, 61, 49, 41, 25, 121] (by decide))⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 34 3 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 19 5 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 50 5 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 54 [56, 38, 22] (by decide))⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(inc h 15 5 (by decide))⟩,(up h 78 [80, 74, 94] (by decide))⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 45 4 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(prev h 7 7 (by decide))⟩,(up h 61 [62, 57, 29] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 38 4 (by decide))⟩,(up h 107 [123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(prev h 23 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x7e0bc0f80f)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x131832)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xced96242)) (leaf 0xfe1ec3983b)) (.fork (.fork (leaf 0xde14427847) (leaf 0x1386694d0)) (leaf 0x1ba36c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1de3ac678cb)) (leaf 0xe21bc2782f)) (.fork (.fork (leaf 0xc611421803) (leaf 0x11c63126e)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x129822)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x152e9e28e)) (leaf 0x3dc3f8780ef1cc3385706e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0xde1ac2784b)) (.fork (leaf 0xe21a433849) (leaf 0x2bb))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x110e1a268)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xdd5b324a)) (leaf 0x19a2744888d)) (.fork (.fork (leaf 0xe214426849) (leaf 0x144e82502)) (leaf 0x1be35c6789f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xbfd782ee)) (leaf 0xf21d439835)) (.fork (.fork (leaf 0x9e13425843) (leaf 0x13c8c8)) (leaf 0x1de37c6784f))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xf7de825a)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x14c8e8)) (leaf 0x2023f47a8dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 8 6 (by decide))⟩,(up h 61 [63, 57, 29] (by decide))⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 38 7 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 55 [56, 39, 23] (by decide))⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 30 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 46 4 (by decide))⟩,(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 27 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 12 7 (by decide))⟩,(up h 70 [72, 78, 102] (by decide))⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 42 4 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(prev h 4 4 (by decide))⟩,(up h 58 [57, 60, 26] (by decide))⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 20 4 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 126 [128, 122, 110] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x15a29416825)) (.fork (leaf 0xe61ac31823) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x10ae0e41a)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0xd65a5348)) (leaf 0x14624c41803)) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x13de744e6)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xb6d66234)) (leaf 0x1e61dc3a873)) (.fork (.fork (leaf 0xae13c23843) (leaf 0x13a8c4)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x12b8a6)) (leaf 0x1be27c4781f)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x15d6b3294)) (leaf 0x3e87b0f41e6388690b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17a2d44e895)) (leaf 0x1d61ac3184b)) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x13683c)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xe35bf24e)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x14585a)) (leaf 0x1de3ac658ab)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xc758723e)) (leaf 0xfe1dc2b837)) (.fork (.fork (leaf 0xda13425845) (leaf 0x13365f4bc)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0xfedf63ea)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x16c6d129c)) (leaf 0x2402803004003004))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 25 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(prev h 10 7 (by decide))⟩,(up h 65 [73, 81, 1] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 40 4 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 1 7 (by decide))⟩,(up h 57 [58, 59, 121] (by decide))⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 79 [71, 111, 15] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 49 4 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 53 [49, 37, 117] (by decide))⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 14 5 (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 117 [119, 101, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 6 5 (by decide))⟩,(up h 59 [63, 43, 27] (by decide))⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(prev h 37 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(prev h 22 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 53 6 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x13e25c0f817)) (.fork (leaf 0x1021842c821) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x108e0a264)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xd2d9e33a)) (leaf 0x1021f43a86d)) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x13b66f280)) (leaf 0x3786e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xb2d5e2ba)) (leaf 0x1de1bc3384f)) (.fork (.fork (leaf 0xaa13424845) (leaf 0x139842)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x12a8a4)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xb215c23817) (leaf 0x1576a7290)) (leaf 0x1ea3cc59873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0xee1cc33863)) (leaf 0x1d61bc3686b)) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x113e2026a)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xe05b924c)) (leaf 0x12223c46889)) (.fork (.fork (leaf 0xae15429813) (leaf 0x1448d8)) (leaf 0x3d0760e81ca38862064)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0xc357f2fc)) (leaf 0xf21dc39857)) (.fork (.fork (leaf 0xd61342580b) (leaf 0x12f65727a)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xfbdf025c)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1686c929a)) (leaf 0x7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 25 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(prev h 9 7 (by decide))⟩,(up h 62 [64, 58, 54] (by decide))⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 39 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(prev h 0 6 (by decide))⟩,(up h 55 [51, 39, 119] (by decide))⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 47 6 (by decide))⟩,(up h 121 [122, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(up h 53 [54, 55, 117] (by decide))⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 28 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(inc h 13 6 (by decide))⟩,(up h 72 [71, 70, 68] (by decide))⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(prev h 5 4 (by decide))⟩,(up h 59 [60, 57, 43] (by decide))⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 36 3 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 21 5 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 52 5 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1722dc1c837)) (.fork (leaf 0xee19c31827) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x10de14426)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x12589a)) (leaf 0x11e23445883)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x141e7c284)) (leaf 0x1c237c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xbbd702de)) (leaf 0x1e61cc31853)) (.fork (.fork (leaf 0xd212423809) (leaf 0x13b846)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xf3de0258)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x14b8e6)) (leaf 0x1f23dc798d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ea3cc5a8b3)) (leaf 0xda1ac2682d)) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x118e2a26c)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xe65c5250)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x14685c)) (leaf 0x1e23b4758e5)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xcad8e240)) (leaf 0xfa1ec3986b)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x13666527e)) (leaf 0x1ba35462855))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x101dfc260)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1508f0)) (leaf 0x12222408809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(prev h 26 6 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 69 [70, 71, 65] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 41 5 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(prev h 3 3 (by decide))⟩,(up h 57 [49, 41, 121] (by decide))⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 19 3 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 54 [53, 38, 22] (by decide))⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 29 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(inc h 15 4 (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 7 5 (by decide))⟩,(up h 61 [62, 57, 53] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 38 3 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 23 3 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x13a2540e815)) (.fork (leaf 0xbe16c2781f) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x106605262)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xd0d9a244)) (leaf 0xf61cc3585b)) (.fork (.fork (leaf 0xde13c25847) (leaf 0x13a66d280)) (leaf 0x3e86f0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xb0d5a2b2)) (leaf 0xfe1bc3582f)) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x11e635270)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0xea5cd252)) (leaf 0x1ba2f44e81d)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x148860)) (leaf 0x1ee3d4798b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0xee1cc2b853)) (leaf 0xf21a433829)) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x111e1c436)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xdf5b724c)) (leaf 0x19e27c4788b)) (.fork (.fork (leaf 0x1a214426811) (leaf 0x145e84506)) (leaf 0x3d0760e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x11e80c)) (leaf 0x1ea1d439835)) (.fork (.fork (leaf 0xb613425843) (leaf 0x12d653278)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x12e8ac)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1656c3584)) (leaf 0x2023fc778bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 24 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(inc h 9 3 (by decide))⟩,(up h 61 [57, 53, 45] (by decide))⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(inc h 39 4 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(prev h 0 2 (by decide))⟩,(up h 55 [53, 63, 23] (by decide))⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 31 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(inc h 16 5 (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 121 [122, 123, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,(up h 52 [51, 60, 20] (by decide))⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 27 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 13 4 (by decide))⟩,(up h 71 [69, 79, 103] (by decide))⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 42 6 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 58 [57, 26, 122] (by decide))⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 35 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 51 6 (by decide))⟩,(up h 127 [128, 119, 95] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x620bc1682b)) (.fork (leaf 0xd219c31827) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x10ce12422)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xd85a9248)) (leaf 0x15224444809)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1428d4)) (leaf 0x1fa3746d89d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xb8d6a236)) (leaf 0x1e61dc39863)) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x125e44274)) (leaf 0x19a32c6284d))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xf1ddc256)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x15e6b5568)) (leaf 0x1ea3cc728b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1da394568a5)) (leaf 0xe21b43584d)) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x11762744c)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xe45c1380)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x14ce9228a)) (leaf 0x3e8760eb1c43285506a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x120810)) (leaf 0x1ee1dc2b837)) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1346614c0)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xffdf83ee)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x16f6d729e)) (leaf 0x11620c05803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(prev h 26 4 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 11 4 (by decide))⟩,(up h 68 [72, 84, 4] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 2 4 (by decide))⟩,(up h 57 [59, 49, 121] (by decide))⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 33 5 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(inc h 18 6 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 49 6 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 54 [53, 56, 38] (by decide))⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 29 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(prev h 14 7 (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 44 6 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 59 [43, 27, 123] (by decide))⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 37 6 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 22 6 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 54 5 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xf616c1d81b)) (.fork (leaf 0xd619c31823) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x109e0c416)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xd4da2246)) (leaf 0x3f83f87a0ec1b82f03e)) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x141852)) (leaf 0x1c23746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0xb4d62234)) (leaf 0x1021c43786d)) (.fork (.fork (leaf 0xce12423843) (leaf 0x12263d272)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xee5d5254)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0xee15c29847) (leaf 0x15a6ad292)) (leaf 0x3e87b0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2023f44087d)) (leaf 0x1d61bc35863)) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x114e2226a)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x12781e)) (leaf 0x1aa2644a893)) (.fork (.fork (leaf 0xb615429813) (leaf 0x14968b288)) (leaf 0x1d239454869)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x11f80e)) (leaf 0xee1cc33857)) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x13165b27a)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0xfcdf23e2)) (leaf 0x1101a7)) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1696cb594)) (leaf 0x73066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 25 5 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(inc h 10 4 (by decide))⟩,(low h 63 [61, 59, 55, 47, 31, 127] (by decide))⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(inc h 1 3 (by decide))⟩,(up h 56 [55, 54, 64] (by decide))⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 32 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(inc h 17 6 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 48 5 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 53 [55, 49, 117] (by decide))⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 28 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 74 [73, 76, 106] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 43 6 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 59 [57, 51, 43] (by decide))⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 36 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(prev h 21 7 (by decide))⟩,(bitC h 18 1 1 (by decide))⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 52 7 (by decide))⟩,(filled h 50 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0xde19c27847)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x2b3))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1348b8)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xdc5b124a)) (leaf 0x15a2744688b)) (.fork (.fork (leaf 0xc214427811) (leaf 0x142e7e284)) (leaf 0x1fe37c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xbdd742e6)) (leaf 0x3c83d0760e81cc29032)) (.fork (.fork (leaf 0xb214424809) (leaf 0x12964b276)) (leaf 0x1de37c678c7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xf5de4258)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x161ebc576)) (leaf 0x1ee3cc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ea3946a8c5)) (leaf 0x1da1b42682d)) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x11a62d26e)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xe75c7250)) (leaf 0x17a2844e88d)) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x15069928c)) (leaf 0x1da3ac668ad)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x121892)) (leaf 0xfa1ec3583b)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1376674cc)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x102dfe3fa)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x151872)) (leaf 0x7a0b40e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 12 5 (by decide))⟩,(up h 70 [69, 78, 86] (by decide))⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 41 7 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(prev h 3 7 (by decide))⟩,(low h 57 [58, 59, 61, 41, 25, 121] (by decide))⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 34 5 (by decide))⟩,(up h 103 [99, 111, 119] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 19 7 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 50 6 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 54 [38, 22, 118] (by decide))⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 30 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 15 6 (by decide))⟩,(up h 78 [80, 70, 94] (by decide))⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 45 6 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 61 [62, 53, 29] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 38 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(prev h 23 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0xda1341680d)) (.fork (leaf 0xc217c2b84f) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x103e00260)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0xce595242)) (leaf 0xfe1ec3985b)) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x13866927e)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1be36c678cb)) (leaf 0xe21bc3382f)) (.fork (.fork (leaf 0x1021041c821) (leaf 0x11be3026e)) (leaf 0x10f1c5))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xe7dc838e)) (leaf 0x1ba2f45089d)) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1478de)) (leaf 0x1fe3bc758cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0xda1ac2684b)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x2b9))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x110619430)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xdcdb2362)) (leaf 0x15a2744888d)) (.fork (.fork (leaf 0xc214426849) (leaf 0x144e82286)) (leaf 0x1fe37c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xbf57723a)) (leaf 0xf21d439855)) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x13c848)) (leaf 0x19e31c4784f))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xf75e725a)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x14c868)) (leaf 0x110a1f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(inc h 23 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(inc h 8 5 (by decide))⟩,(up h 61 [63, 57, 45] (by decide))⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(inc h 38 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 55 [56, 51, 23] (by decide))⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 30 6 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(prev h 15 7 (by decide))⟩,(up h 78 [80, 94, 110] (by decide))⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 119 [117, 127, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 27 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(prev h 12 6 (by decide))⟩,(up h 70 [72, 78, 86] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 42 4 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 4 3 (by decide))⟩,(up h 58 [57, 60, 42] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 20 3 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 51 0 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x7a0d416825)) (.fork (leaf 0xe61ac31843) (leaf 0x1558fa))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x10ae0e264)) (leaf 0x1ea2d44a835))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xd5da4346)) (leaf 0x18622c41803)) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x13de74282)) (leaf 0x1fa3746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xb6565234)) (leaf 0x3c03886e0d81a028030)) (.fork (.fork (leaf 0xce15c24847) (leaf 0x13a844)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x12b826)) (leaf 0x17e27c4781f)) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x14a864)) (leaf 0x3e87b0f41e638869072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1be33c4f88f)) (leaf 0x1d61ec35863)) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x115623444)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xe2dbe37a)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0xb615c29843) (leaf 0x149e8c516)) (leaf 0x1da3ac6586b)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0xc6d8623e)) (leaf 0xfe1dc33837)) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x13365f27c)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0xfedf625e)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x16bed029c)) (leaf 0x610a212422843084))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 25 7 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(prev h 10 6 (by decide))⟩,(up h 65 [69, 97, 1] (by decide))⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 40 4 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 1 6 (by decide))⟩,(low h 56 [55, 54, 52, 40, 24, 120] (by decide))⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(pinD h 49 0 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 53 [49, 61, 117] (by decide))⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 28 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 14 4 (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 43 7 (by decide))⟩,(up h 117 [118, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(inc h 6 4 (by decide))⟩,(up h 59 [63, 51, 27] (by decide))⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 37 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(inc h 22 4 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 53 5 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0xbe15c0f817)) (.fork (leaf 0x1be17c2b84f) (leaf 0x1538f6))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1328b4)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0xd259d338)) (leaf 0xf61ac2d83b)) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x13ae6e4da)) (leaf 0x3e86f0dc1b63484d05a)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0xb255d2b8)) (leaf 0xde19c2782f)) (.fork (.fork (leaf 0xaa13422843) (leaf 0x11fe38270)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x12a824)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x156ea6290)) (leaf 0x1ea3cc69873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0xde1ac33863)) (leaf 0x1d21a433829)) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x11361f26a)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xdfdb836e)) (leaf 0x10d18f)) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x144858)) (leaf 0x3d0760e81ca38852064)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0xc357f23c)) (leaf 0xf21dc39867)) (.fork (.fork (leaf 0xb61342580b) (leaf 0x13d8ca)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xfb5ef3dc)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x14d86a)) (leaf 0x85))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(prev h 9 6 (by decide))⟩,(up h 61 [53, 45, 29] (by decide))⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(prev h 39 5 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(prev h 0 5 (by decide))⟩,(up h 55 [51, 39, 23] (by decide))⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 31 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 47 5 (by decide))⟩,(up h 121 [122, 105, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,(up h 52 [51, 20, 116] (by decide))⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 28 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 13 5 (by decide))⟩,(bitC h 6 1 0 (by decide))⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(inc h 5 4 (by decide))⟩,(up h 59 [60, 57, 51] (by decide))⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(prev h 21 4 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 52 0 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1722d41c835)) (.fork (leaf 0xde19c31847) (leaf 0x15787e))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x10de14266)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xd9dac248)) (leaf 0x19226444809)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x14167b4f4)) (leaf 0x10e1dd)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xba56d236)) (leaf 0x1e61ec39853)) (.fork (.fork (leaf 0xb212423809) (leaf 0x126e4648a)) (leaf 0x1ba3346284d))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x12c8a8)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x14b866)) (leaf 0x1ea3946a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x17a2ec5a8b3)) (leaf 0xfa1b43582d)) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x118629450)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xe5dc4250)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x14d693524)) (leaf 0x3e8770ec1d6388650aa)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0xca58d240)) (leaf 0x1021e42c839)) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x13f8ce)) (leaf 0x1ba35462895))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1308b0)) (leaf 0x15a2ac5282d)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x150870)) (leaf 0x18620c21803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 26 6 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 11 7 (by decide))⟩,(up h 68 [76, 100, 4] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 41 4 (by decide))⟩,(bitC h 45 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 2 7 (by decide))⟩,(up h 57 [61, 41, 121] (by decide))⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 33 7 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 54 [53, 62, 22] (by decide))⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 29 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 15 3 (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 44 7 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(inc h 7 4 (by decide))⟩,(up h 60 [64, 44, 28] (by decide))⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0xba1540e815)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1528f4))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x105e04406)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x122894)) (leaf 0xfe1ec2d83b)) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x139e6c280)) (leaf 0x1b634c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ee3cc6b8d3)) (leaf 0xfe1bc3584f)) (.fork (.fork (leaf 0xc614c21803) (leaf 0x11de34270)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0xe9dcc252)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1546a128e)) (leaf 0x1ee3d4798d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0xea1cc2a853)) (.fork (leaf 0xf21a433849) (leaf 0x63e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x111e1c268)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xdedb624c)) (leaf 0x19e27c4888f)) (.fork (.fork (leaf 0xe214426811) (leaf 0x145e84286)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0xc157b2f4)) (leaf 0xea1cc2a835)) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x12ce52278)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xf95eb25a)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1656c3298)) (leaf 0x2023fc7b8ef))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 24 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 61 [63, 45, 29] (by decide))⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 39 3 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 55 [53, 63, 39] (by decide))⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 31 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(inc h 16 4 (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 46 7 (by decide))⟩,(up h 121 [122, 123, 105] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(finish h)⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 27 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 13 3 (by decide))⟩,(up h 71 [72, 79, 103] (by decide))⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 42 6 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(prev h 4 7 (by decide))⟩,(up h 58 [57, 42, 26] (by decide))⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 35 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 20 7 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 51 6 (by decide))⟩,(up h 127 [128, 123, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0xee19c1b827)) (.fork (leaf 0xd219c31847) (leaf 0x15687c))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x10ce12266)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xd7da8248)) (leaf 0x13224444809)) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x13f677282)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0xb8569236)) (leaf 0x1e61ec3b873)) (.fork (.fork (leaf 0xce15c27847) (leaf 0x125643484)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xf15db256)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x15e6b5294)) (leaf 0x1ea3cc728d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1be35c4f897)) (leaf 0x1e83706c0d61882502a)) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x11762726c)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xe45c124e)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0xe615c29813) (leaf 0x14c691520)) (leaf 0x3e8770eb1c43285506a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xc8589310)) (leaf 0x1ee1dc33837)) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x13466127c)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xffdf825e)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x14f8ee)) (leaf 0x7f0fc1f03c0700c0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(inc h 26 4 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(inc h 11 3 (by decide))⟩,(up h 68 [72, 76, 4] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 40 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 2 3 (by decide))⟩,(up h 57 [59, 61, 121] (by decide))⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 33 4 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 18 5 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 49 6 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(low h 53 [54, 55, 49, 61, 37, 21] (by decide))⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 29 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 14 7 (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 44 5 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(prev h 6 7 (by decide))⟩,(up h 59 [51, 27, 123] (by decide))⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 37 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 22 6 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 54 1 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x7a0ec0e81b)) (.fork (leaf 0xd619c31843) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x109e0c264)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xd45a1246)) (leaf 0x1021fc3d83f)) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x13be704de)) (leaf 0x1c23746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0xb4561234)) (leaf 0x1de1bc2782f)) (.fork (.fork (leaf 0xae12423843) (leaf 0x121e3c272)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0xeddd4254)) (leaf 0x1be2844f897)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x159eac292)) (leaf 0x1e634c59873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x2023e440879)) (leaf 0x1d61ec3686b)) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x114621440)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xe0dba372)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x148e8a512)) (leaf 0x1d239464869)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xc4d82302)) (leaf 0xfe1dc39857)) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x130e5a27a)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0xfcdf225c)) (leaf 0x34c3985b0ae15029c43026)) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1696cb29a)) (leaf 0x5d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 25 5 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 10 3 (by decide))⟩,(up h 63 [64, 61, 31] (by decide))⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(prev h 39 7 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(inc h 1 2 (by decide))⟩,(up h 55 [39, 23, 119] (by decide))⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 32 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(inc h 17 5 (by decide))⟩,(up h 79 [80, 75, 111] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 48 4 (by decide))⟩,(up h 121 [105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 53 [54, 61, 117] (by decide))⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(prev h 28 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(prev h 13 7 (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 43 5 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(prev h 5 7 (by decide))⟩,(up h 59 [57, 63, 43] (by decide))⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 36 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(inc h 21 7 (by decide))⟩,(low h 83 [84, 87, 91, 67, 115, 19] (by decide))⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 52 7 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0xbe15c27847)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x134838)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xdbdb035e)) (leaf 0x3285509a11c2304580a)) (.fork (.fork (leaf 0x1a214427849) (leaf 0x14267d4f8)) (leaf 0x1be36c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xbd5732e4)) (leaf 0x3c83b0740e618829032)) (.fork (.fork (leaf 0xd212422809) (leaf 0x128e4a276)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xf55e3258)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x161ebc296)) (leaf 0x1fe3dc798b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1da394668c5)) (leaf 0xfa1b42682d)) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1378be)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xe6dc638a)) (leaf 0x1ba2844e895)) (.fork (.fork (leaf 0xb215422815) (leaf 0x14fe9828c)) (leaf 0x1da3ac728ad)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x121812)) (leaf 0xfa1ec3585b)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x13766727e)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x102dfe260)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x173ee02a0)) (leaf 0x19222424809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 12 4 (by decide))⟩,(low h 69 [70, 71, 77, 85, 101, 5] (by decide))⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 41 6 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(prev h 3 6 (by decide))⟩,(low h 57 [58, 59, 49, 41, 25, 121] (by decide))⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 34 4 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 19 6 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 50 6 (by decide))⟩,(up h 123 [121, 127, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 54 [62, 38, 22] (by decide))⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(prev h 15 5 (by decide))⟩,(up h 78 [80, 74, 110] (by decide))⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 45 5 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 61 [62, 53, 45] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 38 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(inc h 23 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0xde13c1780f)) (.fork (leaf 0xfe17c2d857) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x105603262)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xcf597242)) (leaf 0xfe1ec3585b)) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x140850)) (leaf 0x1be36c6985b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ba36c6a8d3)) (leaf 0xde1ac3384f)) (.fork (.fork (leaf 0xc611c21803) (leaf 0x138840)) (leaf 0x1ae31c61847))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1298a2)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x15369f28e)) (leaf 0x1101ef))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1a233c2884f)) (.fork (leaf 0xe21a433829) (leaf 0x2bd))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x11161b268)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x12681c)) (leaf 0x19a2b44e88d)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x145683286)) (leaf 0x2023846e8a1)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xc05792f0)) (leaf 0xfa1d439855)) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x12be50278)) (leaf 0x1de33c4784f))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xf85e925a)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x164ec2298)) (leaf 0x2023f47a8bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 24 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 8 7 (by decide))⟩,(up h 61 [63, 53, 45] (by decide))⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 55 [53, 51, 39] (by decide))⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 46 5 (by decide))⟩,(bitC h 54 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 27 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 70 [78, 86, 102] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 42 5 (by decide))⟩,(up h 112 [110, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(prev h 4 5 (by decide))⟩,(up h 58 [57, 62, 42] (by decide))⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 35 3 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 20 5 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 51 5 (by decide))⟩,(up h 126 [128, 122, 94] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x7e0dc17827)) (.fork (leaf 0xde1a433863) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1338b6)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x124818)) (leaf 0x18624c41803)) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x13e675282)) (leaf 0x1ba36c6a85d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x11b806)) (leaf 0x1e61ec3a873)) (.fork (.fork (leaf 0xce13c23843) (leaf 0x124e42274)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xf05d9256)) (leaf 0x1be2fc4f81f)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x15deb4294)) (leaf 0x1f23d4798e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ba3544e895)) (leaf 0x1d61ec3584b)) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1368bc)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xe35bf37c)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0xb615c29813) (leaf 0x14be9028a)) (leaf 0x1de3ac6586b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xc758730c)) (leaf 0xee19c2b837)) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x133e6027c)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xff5f725e)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x16ced229c)) (leaf 0x640a813024043084))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 65 [73, 97, 1] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 40 5 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 57 [58, 61, 121] (by decide))⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 33 3 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 18 3 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 49 5 (by decide))⟩,(up h 122 [121, 124, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 53 [61, 37, 117] (by decide))⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(prev h 14 5 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 44 4 (by decide))⟩,(up h 117 [119, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(prev h 6 5 (by decide))⟩,(up h 59 [51, 43, 27] (by decide))⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 37 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(inc h 22 5 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 53 7 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0xee15c1b817)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x10960b264)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x123816)) (leaf 0x3f03e87a0e81b02e03c)) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x13b66f4dc)) (leaf 0x3e86f0dc1b63486505a)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xb355f2bc)) (leaf 0x1de1bc3382f)) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1398c2)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xecdd2254)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x157ea8290)) (leaf 0x1ee3cc698b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0xf61cc35863)) (leaf 0xf61b435863)) (.fork (.fork (leaf 0x820f41681d) (leaf 0x113e2043e)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xe05b9370)) (leaf 0x14224447889)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x148689288)) (leaf 0x1e23a472869)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xc3d802fe)) (leaf 0xf21dc39837)) (.fork (.fork (leaf 0xb613c25843) (leaf 0x12fe5827a)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xfbdf03de)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x168eca29a)) (leaf 0x87))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 25 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 62 [61, 58, 54, 46, 30, 126] (by decide))⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(prev h 39 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(prev h 0 7 (by decide))⟩,(up h 55 [51, 23, 119] (by decide))⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(inc h 17 3 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 47 7 (by decide))⟩,(up h 121 [123, 105, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,(up h 53 [54, 49, 61] (by decide))⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 28 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 13 6 (by decide))⟩,(up h 72 [71, 68, 80] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 43 4 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 5 5 (by decide))⟩,(up h 59 [60, 57, 27] (by decide))⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 36 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(prev h 21 5 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 52 6 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x20230440841)) (.fork (leaf 0xce18c23827) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x10e615266)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xdb5af24a)) (leaf 0x15623445883)) (.fork (.fork (leaf 0xc214427849) (leaf 0x141e7c4f6)) (leaf 0x1c237c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xbc5712e0)) (leaf 0x3c83d0760e618829032)) (.fork (.fork (leaf 0xa212422809) (leaf 0x13b8c6)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xf45e1258)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x160eba296)) (leaf 0x1f23dc798b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17e2ec5b8b3)) (leaf 0x1da1b43584d)) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x118e2a452)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xe65c5388)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1468dc)) (leaf 0x1fa3b4758e5)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0xcb58f240)) (leaf 0xfa1ec3985b)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x136e6627e)) (leaf 0x1ea3746a855))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1025fd260)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x172ede2a0)) (leaf 0x1322240c809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(inc h 26 7 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 12 3 (by decide))⟩,(up h 69 [70, 65, 85] (by decide))⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 41 5 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(prev h 3 4 (by decide))⟩,(low h 57 [59, 61, 49, 41, 25, 121] (by decide))⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 19 4 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 50 4 (by decide))⟩,(up h 123 [124, 121, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 54 [53, 38, 118] (by decide))⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 29 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 15 4 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(inc h 7 6 (by decide))⟩,(up h 61 [62, 57, 45] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 38 4 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(inc h 23 4 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 55 5 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0xea1541a815)) (.fork (leaf 0xfe17c2b84f) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x106e06262)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0xd159b244)) (leaf 0xf61cc3583b)) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x13a66d4d8)) (leaf 0x3e86e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0xb155b2b4)) (leaf 0xde1ac2782f)) (.fork (.fork (leaf 0x9a12422843) (leaf 0x11ee36270)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0xeadce252)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1488e0)) (leaf 0x1ee3d479873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0xf61cc2d853)) (leaf 0x1d21e434867)) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x13583a)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xdf5b736c)) (leaf 0x13e23c4580f)) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x146685286)) (leaf 0x3d0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x11e88c)) (leaf 0xf21d42a835)) (.fork (.fork (leaf 0xd613425843) (leaf 0x12de54278)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xfadee25c)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x165ec4298)) (leaf 0x3fc7d0f61dc3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 24 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(inc h 9 4 (by decide))⟩,(up h 61 [57, 53, 29] (by decide))⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 39 4 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(prev h 0 3 (by decide))⟩,(up h 55 [53, 39, 23] (by decide))⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 31 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(inc h 16 6 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,(up h 52 [51, 60, 116] (by decide))⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(prev h 13 4 (by decide))⟩,(up h 71 [69, 79, 7] (by decide))⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 42 7 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 58 [60, 42, 26] (by decide))⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 35 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 21 3 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 51 7 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x7e0ec1782b)) (.fork (leaf 0xde1a433847) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x10d613266)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xd8daa248)) (leaf 0x19224444809)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x140e7a284)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xb956b236)) (leaf 0xf61cc31853)) (.fork (.fork (leaf 0x9211c22809) (leaf 0x126645274)) (leaf 0x1da3346584d))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0xf25dd256)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x15eeb6294)) (leaf 0x1ea3cc72875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x17a2ec568ab)) (leaf 0xe21b43582d)) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x117e2826c)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x128820)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x14ce92522)) (leaf 0x3e8770ec1d63885506a)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x120890)) (leaf 0x1021e43b839)) (.fork (.fork (leaf 0x19a14426845) (leaf 0x134e6227c)) (leaf 0x1aa34c62855))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1005f93f0)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x16fed829e)) (leaf 0x12620c09803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(inc h 26 5 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 11 5 (by decide))⟩,(up h 68 [72, 100, 4] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 41 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 2 5 (by decide))⟩,(up h 57 [61, 49, 41] (by decide))⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 33 6 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(inc h 18 7 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 49 7 (by decide))⟩,(up h 122 [121, 114, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 54 [53, 56, 22] (by decide))⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 29 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 44 6 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 60 [59, 64, 28] (by decide))⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 37 7 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 22 7 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1422741081d)) (.fork (leaf 0xe619c31843) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x10a60d264)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xd55a3246)) (leaf 0x12622c41803)) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1418d2)) (leaf 0x1c23746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xb5563234)) (leaf 0x1021c437851)) (.fork (.fork (leaf 0xae13c24847) (leaf 0x122e3e272)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xee5d53a8)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x15aeae292)) (leaf 0x3e87a0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x2023fc4087f)) (leaf 0x1d61ec3786b)) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x114e22442)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xe25bd24e)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0xe615429843) (leaf 0x14968b514)) (leaf 0x1de3b4758cb)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x11f88e)) (leaf 0xee1cc33837)) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x13e8cc)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x12f8ae)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x14e86c)) (leaf 0x79072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 25 6 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(inc h 10 5 (by decide))⟩,(up h 65 [69, 73, 1] (by decide))⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 1 4 (by decide))⟩,(up h 56 [55, 64, 40] (by decide))⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 32 6 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 17 6 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 48 6 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 53 [55, 61, 117] (by decide))⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 28 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 14 3 (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 43 6 (by decide))⟩,(up h 117 [118, 119, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 59 [57, 51, 27] (by decide))⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 53 0 (by decide))⟩,(filled h 56 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0xee19c2b847)) (.fork (leaf 0x398370680ce18823026) (leaf 0x2b5))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x10fe18268)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xdc5b1360)) (leaf 0x19a2744688b)) (.fork (.fork (leaf 0xe214427811) (leaf 0x142e7e4fa)) (leaf 0x1be36c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x11d80a)) (leaf 0x3c83d0760e81cc31032)) (.fork (.fork (leaf 0xd214424809) (leaf 0x129e4c276)) (leaf 0x1de33c6388f))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x12d82a)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1626bd296)) (leaf 0x2023e47b8e9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ba36c668cb)) (leaf 0xe21bc3582f)) (.fork (.fork (leaf 0x1021041f839) (leaf 0x11ae2e26e)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xe75c738c)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x150e9a28c)) (leaf 0x1da3945686d)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0xcd593242)) (leaf 0xfa1ec2d83b)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x137e6827e)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1035ff260)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x1518f2)) (leaf 0xba1340e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 27 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 12 5 (by decide))⟩,(up h 70 [69, 78, 102] (by decide))⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 41 7 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 57 [58, 59, 61, 49, 25, 121] (by decide))⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 34 6 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 50 7 (by decide))⟩,(up h 124 [123, 128, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 55 [56, 53, 23] (by decide))⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 30 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(prev h 15 6 (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 45 7 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(inc h 8 3 (by decide))⟩,(up h 61 [62, 45, 29] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 38 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 23 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 56 1 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13ea2bec693045115ee60884ed182515e6509861f0c421e7a2bbc7db0cce1844322456d8cae19022b5c8270375159e4fb8a088acb28ec10d8a3c8ac31cfc38c455990c616ca290c7b70a4108f611e87da8aaf06fc41481b88aab124c19245518ba217322a5cbf305022fd229bc72b0a6d0eee5a983bb16a9151e1a984ba8a8b0d4c25e454396562cf229fcb8d04fe2e3a29acc150a6914e642584be8a6f1a3428d42838506307a29ac283183914ce37585248a63179c3b7452f899612f2296c4cb097914ae24781b8850730641418c1a8a531cac3a085228a4f1cac28d45258c32185c11445238d2e1c42290c7bb0fd5147e30a86130451146e39f87108a331ed43dc87ea8a2b051c24481c0847708ec3ed4507887e20fc22044fb8dd608a227bc327107a0c8a279c6110fbd13c63ed8275048513be12187da89d712ec3ef44e385960b1411344d9828e12240da449185aa1242251c147087112863d8879e893f0ee41da8246893b0edc26c83a8892b1e843ef436f8e461c6c3f5436d86da0dbc1134491859e089a04bc4df012e081a240c105020e091a234c4e10136081a22ec8330c49115e36786d30451113e25b844d86d60da4113435986ba0d64113444b87ee111603f80e6887b0d841af8226886f0cb41998246886b30ec62542d785ae2a82219c2d7153d10c616b8a9c885f0b5c54d4289851226f2216c289137510ae14489b888530a244db4427851226d215bc2b7135d105615b89ac881b0adc4d54407856e26a21f8c2b7134d0ae615c899087db0ae44c743e9857226321efc2b913150f5e15c898887a7002c4c042c1858224c21e8c2c1125d0f36160892c87970b0449541b18362244215dc2bb12010e8e15d88fe857b0af447942b1857a23c2145c8e305160ac446a43a1851623421cbc7d70aa10e0638788830e250c5e37087390e190c461b38226861b121c178c2ab063d0bbe2e385c90fd502ae055822685c709542b186d90ab50b8655a82ad156d0b5e54a8001152d0afe484808b12150ae64c2825b130d0ade4d1814913490ace4c9882513290abe4df817d13810a264d8827d13650a1e4b8896f103e2522005c93500160ad4160896b050e2484498894100160b040d8896b050e25b44aa8957129224f449782d7123d0a1e4ae8917102a2462005c2e105c60b0449982b5124a0afc48a82bb120e0ae414482af05660adc143800b1892311c44b400b80162292143c28711650ade15b88bc85670acc46542af855e236a144c28911d50ae615c88f885c724d44a242e185820ad40d8895912b6252449a89411262248c16bc91112122034485428b851622fc12788c085170a2c46142c1924e09ac49442b583620afc48941b185820b5c15a82b10516239447388df11a6235446788c30362230216bc2bd11e90b0615d8902857f0afc15e82b911ed0afe15d8904857b23b400188ee857723ec12a88fc85730a2415a88e885130abc14488d8855f0acc15788c885670adc15988ba856f0adc15c8c47188a225215cc00b11450ade14388b0856b0a2415888d685130abc14488c6855f0acc15788b885670acc15a8c451886224a15ac00b11410ace14388ae85630a2414588c485130abc14488b6855f0abc1588c4318822242158c00b113d0abe14388ac85170a2445a828b055e30fc61e888c855f002c44d428b850e22a2144c2890516310461f888e8517002c44e428991560a1e3ea88a680171f4444c40098012217c00542858012217400542838012216c005428180122164005427f801221440054007801220dc0054005800a1fec003427d800a1fe4003426b800a1fdc0034003800a1fd4003400180021fcc001425b80021fc4001425580021fbc001424f80021fb400142498fae1f4c3f342478faa1f443f242298fa61f5c3f142278fa21f543f042018f8e002a0ffc7c50015078e3df800a83c31e2400541dd8e8e002a0edc671000507662bb800683af155c00341d18a72000a0d8c5350005066e00185290001066600185270001065e00185230001065600185210001063e001851f0001057e28d800882bb1464004415b8a2a00220acc4f30011055e277800882ab12840044153893e00220a8c49d0011053e20a8008829b0b04002414b857e0012095c2bd000904a615d8004824f0ae40024125856e0012089c2b5000904461598004821f0ac400240ff855e001207ec28b000103ee144800081f30a1c00040f7850a000207ac28300110386140800881bf09fc00440dd82ba001206dc15b000903560ac8004819f055c00240cd82aa0012065c153000902ce0a880048163053c00240af829a0012056c14b000902ae09580008153049c00040a7824a0002052c0b30009028e0588004814302bc002407b815a001203ac0ab000901ce054800480e3029c002406f814a0012036c0a3000901a6050800480cf01d4000406580e60002031c07100010186036800080bf01a4002405d80ce001202dc065000901660318004808f0184002402f80be0012016c05d000900ae02d8004805300bc0004027805a0002012c0290001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x30941604283982e0a0a2f8cc070be11b2660285f08ce3300c373466f98021b9a219cbdd086519a65ed843288632f5c218442f97aa10ba215cb7f085510a65be84288a7f2dec29f8669170d14fe29f8b9285c32ac41704407955e101a1efcaad07bd0b5e55482d6800f29d400343cb94e20f2a1d1ca6f07450e8653583a08cd728a4332ca150c73281c2aec9f5084f27841f8c2af139d0f5e4ba82b0855f152c157842707e2265c4b983d6855f0abc4e1454b92be10d649b894a830f233c0c343d1919a061a160c43505820f4461842c1858230e221ac4350a960f44617454b858230da219c43317e219945f344338a962fea218c43117de19945f244318a962fe2217c42f17da19945f1442f8a962fda215c42b0cd22e2a215c53f172d10a62148669171110a629f8b94881b10343348b84881b14fc5c842e1881a10a41708ac0885319bc567440d8cd62b72203c407081a0b8455f440d8cde2b32203c66b15b50f7e1ef840705c22af2203c66f15950f7e3358ad885af0b5c1ef82e115750f7e3378ac885af19ac56b400785ae001c3648a84800f001c54943cb88660f2c3648a828797001c54843a388620e8c3648a808747001c54743a1885e0e843648a7e8743001c54642bf857e10ac15e899b08190afe15789c685630ac4214840707be2662158c2af1389061e1e58639057e0e8c15883a10ce106160c2818701aa1682227c7df09ba113a096c25b02ee0504096455b84aa15742ad47a384aa01f403b46918fba13743484621800218823d0c63f0fb5177e10a81350bbe176a29ec24f0a79154612d85508f3f095404d80768f3b095403b45f78bee1f7a2cfc13b0b3d1e3612a807f06aa01da3c4c25b02ea050c09647878fb609341214635875620fc1d640c98192095404c83550c690b8e30282e28f0b01ec03483a88ecf01b405183a88ecb0ebc40983a8847f1f6c11e882f047d12fe0d18823034912ee3ef84bf109e12ea2bcc4bb0fbd09ae2bc87de816b09ac05a4677897e1f7a25bc4b70fbd10e621c87dc8a2f000433b4285850a145a322c6450fb5190632087da851b0004146475f84b604b220bc27f082d1d1e12a80768063093c01842c3800a0b0a3a2c43b0fb9110e22187dc888311043ee443f887e1f72035c00300d5173612d85cc8e870a143e447418f421f7a39ec79d0fbd1cbe3d187de8e471e7c3ef44b989721f7a120c2410fb5190e12187da8a3b09542ad43e98c861f6a1e6c63f0fb50026004851c857b0fa41e6897912f625c44b78287021a25744b0894d126a0af21e6c723079a24d415e894f126e0f2c31c82bf07460ac433883a1119a20044674723879a25244a6893505791c7e137824485bf0b6416f82268e0f1f7427387dd028e0ae2382c70d10fe1c4a37fc0090a12147228ac05f005e145237ec31f06460a7c37dc05d048d1ba63b788810ed519c633888e08be317c460746e78be230321e6c3cd12cd0afe15f890c8c7318e448d435d813a09e410340d381a60d72290c7750eee148219acb07066a2c221aec25506ba18d2318ca3b0c6228f2372cb530df62d52368c2f7024a0be2365c6ab05b61c3a364ca7b04e629e235aca47149228ec51e8a2f106a289a352c0e710320392348c2ab08851a2e0a384408d130bfc3ff82fa8d07139c04a82068d031dec30e40d181a21444122467d81de1ffc075467589ce081a235c48f02ce11aa336c5e30bd608a2139c66d04e61f6a339c7db04a208f229dc5750b510f4e09b825903410d062f685ef04510ae624985f8856f093c29d42b58db21b5411442b3876e0ecc3f44289960e0d0458441b18e22221c386400b856619cc14482b70576268415c800b126a06c449e83d3050e2542005c3d3050e0ad44aa89690016260a339c2af13950ace4ee89db0ce60acc4e646738576267420a842d07db0abc4e442bb87da19cc1e6896905760ad44ab467392fe0f344b2895d12fa25c4410896e879b0aec4a98935057b0a2c49c42bb851606c449f428b879a19cc33a82bb057a19c41454675857e243a339c639123919c646f805711b9001e5438007151119be5618005158919ae56886ab15a519a65c08413170519965ef847d17c117c660584cd18110f46615828518590b06619800918690ad60d88943058218e415a892083630f442f882bf036117c631c891e855f26fc15787db0be2270232fc4fb04521a74386465d827a070c0de463b838e012c0dc451f8fbe147c27d879c8c73245c04f89188c6b020403b463386a20a4c1c746258fbe1e843d186eb0a3d188e3ef87ad0c021e82310c2a505b20a3230ec76f110a1db229ec53d0a750d363a8887d0ea50d1e1a68347048d166e2cd861b812a091a1b1c13f0b3d0c461b18310897b12f43ef45fd874a04441d545f9855610e22f4c17d0bd21f6a266c7af099a1f7a2fbc7ab0f4517d623684710fd1177e40781f28bbb04d40e181a68bb7085409a81f48bb3010407845cf8902091c01e80f08b93133c10c81f08b8f11b41a282fe8b73085409881f48b6f1a7c3528228884b02fc061822688471094211822688df11bc23987e88b6b104c19441d98b5a07642d445a1886e0be22cfc2150419166e103820b0162166610b82468b2f0224073459583de20240f945938fb609d42c8c1630485163e39a873d0fd5160e27084c08aff1bb438644fb8dda)) (q (ReplayFast.packedGroup 6 0xf444ef89cd03960af44f389fa830f061c2f847d992161f62206cb9912161032217c187085d14fe485853e8dcf0f4437342d791960b5a1efc8cb07bd101e46584068f8f232c3e342bf87a20afa335c3d105790aee1e882ba808b0f44022866a886b0f440228434855f01141e882ae8a9701141e8854b14a90fc61e8804507e10f5e1e8804507ad0a1e1e88045050d109e1e88045084e28c2216c00b08591fc60c387f08867061c2194431830e10c23f1cb990fc51f865cc87e08853242c214442b92162dcc215495997322e724abcb99173d05160a2875e92ab1f6c137878692a71bb43864951844e0c4415483a4929f05d40bc8226929b0fbc470494b828e083240ec7db0482207427749478aca291a4a2c927082e1fa236ec25102e20682075c0ed0ffa03aa36dc6db0dba08a24a1c489028606d21e0c3ef006e039a1dec3bd07821fa24a0c333007a0bf249fc2cd05a6089a49ec7df0c221ef439e493b8fb6093411f493992e216fc4b7428b965a0eec1454937826e175c0fa49338a261c4a498c7db02f624be1368240925b2f345da8bb892572f0c1fd8bc492530be4493c32f06621fa2492c43705420ca2491c7210e1d2026074880901d92486041821703e9247e02083f70b2d2476136891b828e06f248cc607122f09b42774915850619bc29a89089227114c3ee4911880a0d3c1d2490f88261cfc18f490d8ef21dc2461c7ab0cf61d32005c3d10396002a1e8c993026e26520c3c8c30fb901161e88045030d242e5bb83f916e9242661482c0920f15bc28e475d8fba0aac3adc48708710ae615c87dc87f71d743ad824887e70fcc1fd87e8920b05ec0be876c8f0b0fe41f5870e8b271f6c05d85928aab0aac2aa40ef8f0a1d9c0774903813e15d41d4490188261cec1d74497892e12243b848ff85460ed43b2410d92e204344b748fd87d60f8a47dc6790e9923e6063870e91ef00d401841d78b5e075c2d448f58f7a13a41d748f38b7616f43f548f18066012401848ef80a6124c0a381790369170e153828c80f3023c03c45c18b8617043f544418872110415180db048d0cee19d824691db137c26048eb811a01e2464c7db04da2322158c9df0ab90a2e59a8b4716b10a1e1458287056123a6042882a91cf2c44472cae715f5011e07580e70ece011c12348e397861d745e248e181d6011c07341cb93e2072c4f943c396a60f0c5aa48df974e2ee246eca131435236e08d824691b31df43b648d7855210e246ac97112de234e08c88d1823e091a467c5cd045123365a58b5c80f301e43a348cb95460a5c55248c982f608ea463c05310a52316336876c91872fa424b8bea8b271f6c128859291831a1433c8516917f09dc3f448bd943628ba45dc4cb097122e62b8851c86bb139c0a3835c916f030406282268eeb1e043ba8770916b11d4459c04105ed22c61048827041522be06080c5106522b642d81bc91571b4441581a2830706040c183108243048c09087e891531f7c270852e90df0f344378644914f0d9c11380a903d9229612e824b0c89228e10a813b10c522860b68226913f027c04e85a8913b102405e83e2913709b412248998bca178411445418a820ada44bc0350b2d2256139809f0b51224e099889182861d7a428c0c110a10d9e1b380c11049223e09981610ebd223610b80950411221e33c8516910b193c441c5e70c8d2206063882883a707340e9849e90ff106443ec7ad0e4521d642d84d890bf12a442f486b84e609b43224867838e00fc25f4865901e0e32431c20d102e083a2b5c56b03712186265885f899a1c8a42ec5e70ef61dca2cbc2590b2d216e134827b0fd12166149828c90a700d40628165006114be29787de90a3096403e80e6909f09cc13683cc9097198c3248644907f070c0e3849e907b058c0b483cc84c709441318644906f05043af48338842107c113482f833e20b40d0482b8386071c12346b78d661adc3a6482984da09440b18244904b026c3cec07d0f39208612e824b0aed1a062f38680903f096409981a090331f7c3d58722902b00dc0bf803090271a1428b480d8d521c32400c0ef101603a23ffc119010a03aa3fdcba5176d10365cd8b7908191fe65ab8b668fef2cc45a447f596622d0a3f9cb0d16451f065718af687432b8c57e42d787420b5a399ca4114a91b265208a5a8cd7109c5154669942e28aa332ca1714610fc61f88a088c7327444f442af855e278a2aec9d113c5152e21a866b148510d621386651459109e21386391431109e1f8855d14150fc61f8842713f10fc615783f113c90abe1eb82af13a501de12a80bf00fe01da20ac7c10e650a2e145841485630a2c4b082b10a9625da1ebc28b07ae10d44b145f18cd217c2219c4330d911fc633486c88fdf2f045e847ed977e2f423f3cbc1179d1f965df8bce8fc72e845d847e197422eba3eccb7108551f5e5a78b628fab2d445b047d3969e2d823e8cb2b167d1f3e5818b188f9b2c1458c47cb96062c6a3e4cb0516351f1e1708aee800f298400347c594c6001a3e1ca3914951efe51b8a4a8f5f28e4526442d9422288a005c00b140510564b083d685171054145893a882b24dc4a742c198460b021f6cc23184d0aee15d89ec857f0aec4f5400b8576002c4f742bd857e275215dc7af07da10b420a82bd0576267a3d7c2bf13b11b9e15f89d68583) (q (ReplayFast.packedGroup 6 0xa1254ac03b10012a4e209890100e226fa031c063040d019e0318067074901c61d7807107492a461f3834f07c52a3e125889a89431f7c36b84a08dbb010436e4a8d8ca2191a04cc36b01321e8a46eca470d6a18c446e4a8b899a1eb40f648c988a2244c123481b8fb624c440d88c88e971594522433b88ee1d2a001c91300050a265838b0905120cea32cc64b0cb21faa544c3f90e4222d2001c45100052a1e039867c950b020c0784a8384de082c058820695031f743ad848714ff02cc221475b8eb61f724c8c7dd028e264210cc21904261fa253ec0ad0b2929ee34b87210e1d204610a813f102129e6304860b045129de2498055063d248e34b892294eb0d043ed824b047d29c653887dc94e7126c22a876e94e3124c5294a6f86ae1cf2536c26d02f61362533c8c50fbd2996533825d14c90aee15d89df13cd29ae58f83571639171626687ab071509262e285cb049129a626684a50e81298e20e814494c3022412c81ec93130fac4c44a5b84e6091252bc57503ad044607f8111071929560a681290719263e39083f9131e049c1c34445844e22dc222429d853a0a32529c7dd09be128a352c3f700821a9243dc74f10f61d4a526c1c9038a1fa2525c2470b32021c524c07300f601a405a4a438ee221c43b54a418a2605ec1224a3f939a18e40e589fa93570ad44d54a3989f61c3251bc6670b5d220e333888294630d043338646945b1f6c1268425047928ae04481ec8a7b065c29e454f8a9e1534191480f8fb60934063823c83e707cc40781f4918b1b5c46241d5839e075424f4a298dc21cec386453d8cda14f2511c38d101e0e3a500c4d1050909062098240918b1eac46548358cce0f323e1c77b11891ebe3e187af147628f45198835144d27fe3d6874c92af0d5c1a7870492531c8436b8718922f1aa43b648cb8fbe1c8c43c872e915b1f6c0bd89168fc717d449447e1876e0ecc41f88ac885710ac3f143df88561f821d1c3a307bd0afe15f89fe85770aec50047e392ae1f8a203c95717590b8620388cb05c22bc250cc40715d9285e2038aea88532dbc214444188821f7250ac19b0b6e0a5c28b49958a260934063817b1135262e266898a928713344ca48c182ee250a45cc695118116ee33185bb0b59220628888809097212c3ed48938c0a158c28e481582c2224a345c2d51029170e3ee84df0d150b6616c85c28173014405c430d883e0c32167c2cf08362592448c6e311711a4e3758692847708ec3ed486f883a224237fc48d04ee1bfa21dc86f0fb5043e3ee810f029610ea31cc6e70c71282e392871291ef17fc47b4a098d52281e35382289407106c20e822693f3181c39149f78fbe108c25c49f58f561f7a4f7c4190fb9170e20d85c293db2db4214417982f227ae029803093d311ec14249e58f561cba4f1c0c701e127862e985cc841f09b40a0820e93bb09340f848f78ac60d7a3ecc7d90fc102e605c816511ed276e23a8927107101a6034806f03e119f6041867c93b31aa435389ce92b32d6429fc95916d214fa4ebc75717892756053821080f701ec05281f080e701cc05081f093a7179c32b89cf0c8d27463338646939f183c3068228925b1bd437b874c9213008400f88d48fdf2e8c5d38bbd0fde1fc414189090a6a19bc496843093971a8439f870c93931f6c12e887787d221dc32048478cf6145a3fccb07108e2c22206c7f90819213635383408afb1a642be46778fbe12e44268676933705ec4cd49c78e7e16a24e2c73f0e4a1c624e1c1a91006069a4e0c9b504521a9c386416f8abe17fc1af416b82d605bc11349bf8256091a4deca2f148904364a4810c93771a9c28b4599842a16624dcc04104b203924dbc4cb0981225e1f580c5112d26d636f86e304510d7e37185730a390c361af8293058a170a120c2c9061908ee120881b047526ce370873b0e0920ee192883b064526c6267838a92471b5c49149af844e109401849ad8dae26ae392870e935304cc0d549a794a208e452749a584a2068a41cc2fb10720be202cc05900ba03924d1c0b70172089a4d0c29f0585267e5ae8bcb16da2eec214899d92ae2eaa4cdc48f03692666044898e932f0a5412349958f56262a4c9c839071526463ee84890871114622887dc912305dc448498f87f21c841c5412d896204cc096498d875620ec1d4480b871e202c1c4498b87ee02241c5498987f21c3a4c3c04f091e0c8c02f852a87f711d40d0400387f6000c12343818e260e042da486d8e9e21b43aa41a1808206822d0c2c90b4126160a18438902308344088208900b06ec40281bc930704cc12c81ec93031cac387497f87ee22d2349c693110d1a1e343843892fb1c3440686a70a49098613081ec92f700f417c4979807a091a47dc8fb045125de13c81b48cab193c32a81a292eb0e2c1c780810526089a4b9c04108f20bda4b6c0e700e603a247ec34f018e101447e4865882202741d2463386a20a4c432863292d7127c09e81bd03a6073c15949698342032c0d148698b5a21a42d849678e561c42066c1ed019a07c2085c29505fd0426084810b0fd125961a882a910b1258e0a6824692c31a842f8478d81361e32086c28707ae04344ae495f8a9a1502421c2f510860bf24adc38510920e1a485c4cb070d17c639f870c879f0fe420983cf0e2d0f4609e81c3037509f613e8248857b) (ReplayFast.packedGroup 6 0x2d5c3a54343868616625c4c34d170f04dc0f6467f8ef219fc3a64b858fb6092c40e4b838bbe132c5254b8189c2298a5bfc73b16111cce2b38664808b01142b2873296fb1c8434b871696f71a5c39d871892d71cec38947fd8e4a25aa0d3c47d14e506960d387fd03492c4e04f85ae857b0af442f4a3f947e217a459cb1311652de63338a6a96ef20ac0d24b5796ae29125bac3ef06012c661558b188ce7107c210816b0ce52dce05283a696e31a5c4864b6f826e1d4a5b6c3ff0fd12dae331864496d309d41224b678bf620d2449c56f11252d5e3188a2684932d5c16b4005800a09225b1c1a9026e1d3217dc03905f518fe350876a84af199c31f41c5838a095a5b0c40717752d5e338873296ab2b7c57983350fe52d4e26a84ea96a32734595c9df03962caa339c7db084a19ca5a7cafb16212d262b28a44968b129c0f64b438e421a5c3874b3f869e0acc1d74b3d807606a2121c26d0485297652e83ca96672f0c4648bc494d717ec328864490230104535436390220d8a4fdc9fb10bd2afe23e876e86230c4455f4b31865a042a597c4c50981151e2658546874b0dac1d245ff812a08422b1c5630bfd2c4658888b28ad301044d2455b8ad2156a1a1c34304312cae2ae8566965301bc052898c8bff17fc48349558fb602ec4aa48239282091a161c32d058507be0f7882303e12c9e2b38a1c964b025445845fd8bfa1662338c5670cd114d61a783c3893e186a13ecb5316aa0f0c13e442f885e19c429a470395d22bea13ec70304f92c8e58888b316692c8633f8abc963f092c0b189c2963b11ec3f44b1b853e0cb41934a59968e256230dc3af07560a7c30d43a394b20e8a4b1c3af00e2258a53cc7df14f2128258cc071086d239e47388b290070bfc40182fc961f2cdc5a383bb16b1095e12b81a2961b08a4585c54d056d236e08a88da8c431884113471f8176093438f4b098e421a5c38c4af584522b662b888928fe71f043f94a8b818e272a535c3ef05ed27e63ef87b113f1298e451859a913b0d941f7889c9107184444147158d421cfc38a48e795e62b7c19a88e6902716dc4094a258682283a409c67b1025284633d8812941f1de434787728b1f163c38c45f789da13842fb4a0d8432218a502c13314c525ae50489658e761c6249ac1330ebd22ee3ef835b1175245635089c48c431134310466f8cde14d23f7c25d049619022bdc57b0fdd1fce53587f28fa329ac3e8454394d6150a022c935140a011221ac935140a10d2157c935055d152e49a8a050a950fc649a8a0507e10a1e49a82868acf28142b34427940a24d4213442d940a10b2005ca050016284451242838af60a0a29ac57b0a6922ce5358b26912b2814507485f940a28323c4ca6b16511d3e1a086408ab315642d744338af610cc48a44e9899a02244ad4363827e08541b18895041108e602080e4846b04dc3a7415b81122a2a07ec0fd017e056c21284e312c908c63bd85e70ed908b623e81a282b704cc3c440fd818602fc116823510662b643ef8af5018602fc41987df01fa03dc0ad86ed0c321c8c40c84cd01120fdc1c3415b81ee03ec00080c3017e20cc56c8231047208d41a088b300821a5c07d80f70fbe0004354852516060fdc4a082f708fa29cc000852501ee03f4274800901120e1c0ad885f12d62baa459cae50eda11f41fb88b295eb109412d80a91612022454581a115ea1db20d0c47d0ef60682584c7df0d521a9c27d85250e4602245454b0591921d12581c7df0dae2062274c4e914d202244ad499189ce264257ec73f0d421c42364c6c907452be623e876c95ef1f7c3d689f895eb18f42f784fb0e452bc642082f495df104c39d83a695db091c21b828f05f92bae1ab86d707192b963bc876c95c70534570c0dd048d221633385fb11092b76051805d137d0026207800895b703540fa4ad9883a106c212413981b6033c0d4412f827204bc3af46b58ff22bca0eaca350d69074e0e981d50565251e5138a33128d2b5e152822695ab00fc1998838959f00fc2d046a3933a2eea34ec69d0d4608a2450c3f7159d05ce0b988a095a7177c40b4ad18e660b5a019c033107101de04d835500ed2b3e01e8300902f1664123808703e90eb61d68817075d2b3624f835307212b2e30387db018e058c1288918959302141fb80ea958f09644904ac58fb6144c40d43d7845226d428b410d926a0f5c086474b943a28bc3a5454589c21512561c2b50e1d2b0650b8afe8d2b1a5434d82288a5f13841a984cb09d6215c2974abf844e0e9604d83a4957b1de43aa49398c0618141144221886e088449343d792720f5a55dc13707f52ae614f840f06512ade0bd889a956b1f7441982ab13092ace41987888e0317b42e643bf826e1d3213ec3bf0e0209f254ac10715292ac615584e710c92abe1dc80930c690d1e583834716112ab604e884895570e8c5228a58955312cc11e4aa786a2089a552c0d5048d21261d28849074d090e3ed824b0485299624f88ff0756024c12343a394ca0e8a16bca6505ad0f2e53283ca8f8b29943e2400794ca001a551c7a711e52a86123849f052a0e3254fc72b0e312a76266872e9537139c04a83a884fb09f41234a9986a20a6e14d828c8c5b0fe4350851a8c5318a431685ae91d30e3c1c5829511d12a5e26184c7149902ce3ee82ab0d2202cc21c4285898e)))) (q (q (ReplayFast.packedGroup 6 0x2c9428784b3095613d4280850d077a1434355870c9577059c23a80410caa1d8e41f88e8877b059c3ed86070e1a1c1438983f908ea010417c876906622ee45cb81c5115602541de898c8d97143428786cb02ce0a5c3ed860714521da43b18bb9172e2aec4ff4b258e761b2c25984ab09ea1404287848f0592010423a841302ce1f6c39f8bc1164a2efc12e864f0caa25a40e2882b03920ef430d4bc1824e03fc4804b25891e059c3ed86070c8a15dc61c827317822a241238b2916492a260e18c3e8d971b2c1fc84b3094e2a24044838695130b2454446cb8a1e1b2c37587db0c0e1bb436b84b3094e13d4280880b03a60d0461e4c3f827606f261ec48f02ce1e8413981bd187204ec24f46cb8a1a1c3c365869712fd2b8e57188b08e6b1cd43884c3b84e6098a310c293002e004400a88570c41229621d88a50bb930e60b3848f182130de12c8599149204d42ca4c35852a2b32494c68d125121962708864986721041904121824204244344bc7978e2822618c3f712d930be043807b07212b0e5048ac28b231f6c128859097e7089c27189eb929e27aa4c9c16317e50e264c98388946b02944c98c2c94371b9c4ef89e717b9237650d8947146a23724b3c69712cd08e61288238985b029403a838898571504114476586a20aa43b24c298772024c08280b4961b16dc5864c27880a2d5e155807081c3015c0704427821a1b9c4f389fb143a109c5ab8566984b1f74154841b1321308e5e58433886210ca610c77b0ed902362cc808c8a97289c2a54845864221141934c1f8fbe13ec3914c1d8bf620f260dc6110e79306621b8838982f181c0f74b7b8e561b845bd4c1586ae0ed44054c13893e202a608c1c7009e15aa364c08904b21a922b3c10d0dce279c4fd855d0ace199450984350aca1b2254fc57d153d303e0a3867492cb1b344b24c0d82560caa605c27501a1038607081b4844b09cc1124c0980a6089a603c6670c22195a602c5250e452d2612c8b489807027c2d84c0181362f425f8c32d17e12fee2a187d297f311b4198868897c710141b28be297ef15f4387421f865a0ccc10f4bf58276091a046c08d11612fce52681bc867b166419e8218917f20ac0e0422384ce22fa10fc223043d2fc614f83288beb249c2fa82fe81c303840dd44a18fbe181c2504a498b32292412346578cae191a5f7c599023a08625f6c177044e014c26c41cf8252073a191c04f06452fae3bd874c97d3045c08e8246839f03fc3a241cd839e07343f449e593ca1f7a5f3c0cf03d52f961238437009e0caa5f1c8b707de0f8a57ac73b0e0905fe22b8af482ef05fc0bb4225829206d2111c2250446091a5f0c13b04212f7e2cc821097bb072c4fd40b38fba137405949d793ae2f0a5edc05710d1049607f8125064929260418a4897b3049c2cc4b9b8e4a039a5afc11d00d52c3e59b8ba3161e2d1c29f8b5f13da0f7c5cd4bd78fba13743ae4bd580ae20ea26dc4db001116a602b80550b512f4626f8147040d252e26f894a979f193c49c8640937b286c4de83a288d711d423542b18c720ac442f4bc78ba21d325e0c023178114ee333853a91071f7426e88829783049c30d4bbf809e0ccc41d417782ee089a5dec40507c52ee6303864f0c8129163288640879729141e546698cd204345a84b53821a158c4a444c5898a2d4a5dbc6d50db22ec61a0863e975f01041f780e8975b2c543c446318d1e2432269cad10c62134a5d5c47d0e992ea637886ef077d2e9e0e189c2969f09641fd489d85a2227217dc2cb05f50b065798335169d0a0e14182c0974b19443234ba18c0e12da5cfc56f0b512e761e582e096eb01045ba4b6781762d9a5c2c7db04da2e125adca1915fd10a65ad842896f3108c3104b69813e21220b6c16d126928160b68a048b07132c1a98582917725a412343a589c20e92296c8bb10aa14b225cc855097106260c4855696cf09440b18b68969b0a1c2ae4b39962a22524f4c365167114b61ad852c925f1f6c0b1892e87fb13241fe89e8969301041f780e69677132c04481f0951b17ec5464b3989ba12da55ac04d00d519965098a1b0cca2d220f4c25903d20fea559cb4d16b9134e50984350aca2b421a1c4d3098a12ea110c21906920d0a10fc221043e249a409c5ed10260d0204bc279012d297e3de87a48af70c342258226880f101c2bd48e987ee23a2441c013001e2ad23e8c01315651f1632b888285c31f141704007800e0b823e3c7c50f8d0fb600387c685070a0c1f647898f121f424fec789167522563c48b38857f0afc44a42bb857622521e5ca5f0795217e4fe885e95271cec54942d785ae1f7a54ccb670fb5176612e85d894d729ac3ed425784ae1f6a2a3c5470fbd284653587da8d9f1b3c508499193221f72297c52f0fbd15162a287de8a7b063c29e42418e7e09021d8c3b909ce0d3c202809505560ec2462c8c50fbd28560cc8a148ac72de43ed40b78db2158a04cc0b701310a461488a9894e711f453945078a0e1f721cbc057072d2b8e0528ae2973726742bd457996de051216bc4cb087a15e2022c04505ad2e662658a60853301f40f6400592e225bc00288d484c301f4130428d85320a325cbc25d04a219025cac161103d2a3e0b18a8e972705940b082268a97152c16b4b91826a067a5c7c08701692e36350876a9717081c037820c96af) (ReplayFast.packedGroup 6 0x2efc1c74af988b22be2492c43709260c8c4924c8b886e0a841924c898cce274a58fc023003e04d44158b1e8bbb11f43bd85dc990f071c58f4c8580f6021c36580b4990711f43bd886689570cb42554891912207d405880d5037d320623e804105ed1d0e04484cb17c11cb63bb865b0e5a1ea43a1428995e60a243e748898e222224387457d8e5615f263ec43718f931fe2f789c098fb0a544014c7b891a1f7a3a5c32d0666292a2b3c1cb0acd1996332874b118e289a29ac4050a6931061638c4098f313b45344c77954a218a07dc5e70cad009e07d8027044d31d624f8388930313ec4c048c180ae2302639c0a5070931c608c808501c931be0e98b809123032c05681be8373071c0dc455f8abe2242636c68d0a3531ae3508ace98d309cc13687a08a7f1aa415b440793da14fc21584068adb1f6c2f3856c94ff021453f49a5848e20ac01d89a498471a5c57248d791ae1f725a9cb5316a12eee5dd87e7184512ae14a82fc82ef1f740a38489184a02540bb84aa8afb15f43884c67907e06fa251c7dd0552128a632c24b105d1dfe3bf874c81af036406b8386900f030c01b89ea837f06f440381be98bf1f6c2fd8c5e98c7179c3b64c618d4e1dc23e5c9cb16862bcc3e54b4393962d0c5798adf158115d62ba873b0cce16ba62fc7db0bce095a4e8c61113a1317637586ed09f619b448b4a798d4e1aa453c43d784521a141eb4c5b82c615a262ccaa518af04f41234b4f82ce2d3a62ac08909b1313e1a98722987b127c2e2448d8f5a222a23fc47f091a1fa20c8c191071530ae23a80410da129de20882ab14ed30a60b4849b1821082604f85750411249649282468ea31d4409b815a983b01b44584c15869e2a025c7c7db049a13ba5acc53f07762d62367c095171d1a7e34f86ce89731f7c25c84bc97f3181c328886a92531cfc49440eb890203ac123491b8912246a4fcc4fb0fbd27ce478822693e31f7c36d89f8924309344904831803e00641ab849f13190afe15f89f1057619ac4e6883113e51cc61fb87308beb0b242fa437b86f630f25f1c84d189d29060638a409773199c60e4b6d8afa30aa586c2c717c51ff636687fc946318445184ad986822c324f5c01113d50fc636b8c1487470fc41d14a5f8dc2297a55fcbb90fb52a361648bf8898b13143ef4a45948a1f6a235c2c908d50ff612f83fc8a5b14b43ef49e993d21f7a463c66715190d0e1a187de8a7311d455f41458842051225bc7df0a7212da445c7df0e82222c391487390e61f6a43bc085185112ce37684b28fa321dc3ed42dd85ba231a369c6d315b1003e00787d093771bac4dd4b3f96da2cfa1d3c4e7074d314e3ed86070ca2190240fc041103d31460b1891c989f17bc1a085ed056a211a626c2730cce081a625c295076a288a4a8c09f12a1128e24d87dd09ce128a624c4cd0f5a02244c1405b809606fc02d81028bfb17f410840ab893e0eb2014c0fb005202aa623c329005e0c7a60dcc1b0fbd2f3e3ed85e7179d2a8e3d48aa2988b2c6415583289887126c3b74c41886e30fa602cc050fbd2a960de8b45154930fe1938807065130f614b8379170e1d3214dc28f053505ce23a804107ee1684164896912fe0a4c0b94c2d899602241c3838b019a049c5244c19811229841c38297077d2fd630387ad0e812f861498386906b1f6c1a08611106906e602781b88c7709d431d4a41849a290216cc29305b12dfe3668b7e908b21143ee4b818ad606f40278bf4968b06f401681b4959f1cfc0d8487387d221cc1e64225844a20b641681b69503021c53fc3b9071528d630385da9457124c02a8c3314ed281e23a8568878322dc1e082269333104c2028704932f0fdc01e8aa091b3175c3d68752914b1f744198845854229c2410c08703dd1fbe2f388d88c43133426587408c2b092c2ef45b5882616d440383268be329fc21c45cd849a132c51544d989960332259c615120d12ae26c81bd005a1102213c6e516590ef63ee82ab15010a76147829c8747109c1d14345813a22c217dc2950601088610a8be08067124401982268323238424f412d842a085c11083450696091a040c48f0101037e0438a3503dd020628787db0a1a037c23a83bd094e12ac42b85cd01be143c3ed80810c32185c504408188ea1aac2878ad5077a18840b387690f421fbc139812d17060cb414a85f105f6089c12a8081168a064425981bc8be300840118697183117362e6879b0e1e0fe4164810b0a02166460b80870166091a2e6c4750592059c0858c110b9a20845c145cd8b322e044588273012a2294123450188ea006400d8ace871f0fe424f8389071e021c4cb410b865a0a7c085873f0b69042e38883f9021512ce354813702921734503446f866e086206fc697094e0ef428680df1302096404480cd167612cc382870f1312104c4cc898f014a091c02c803b0be20394015884505561f7206fc3bd0966129c28787db0a021b5c37586ed0f3630fc14b825902ce022459d8c151016033461683b7076620fc123803b091e30f40278899037212fc06f846e92030ed414f8900987f1de43c983bd094e0efc5e0c259145520164158247027a2012592c02f048d2aee2eb89fe8e9f25842f685ef09f51b2e03a8a3489eb070c415848101d7021407543bd8a1e12cc25383bd0dae1bac37687db0c0e2aec3a743bd8d96)) (q (ReplayFast.packedGroup 6 0x88611089df057d0886049800b068a024c50989b1142226ac1f687c714a20ac4510845d044228ca22ec7df16361a021a2ca1f0f5e0fb43e38a51149e23741a282b10a7a1f7c3e2845c8a7b169422e82b10bce199c32b860d0c1e16dc29e89d3000209346058099129d16964ae8287143511764a4810d14350d1652882b1068a29441588a4f0d42317c50d8287021a146c4ae89490b1a16921a2c7df143604344a4873f180e17842f2865f09f612cc2c3871284df0a1c373422194360a1c303810d1292257413780bb0c9e093455b873f044224cc2c385d70f5a331c22e834498bf179c50d85cf821a231c4a442218dae0d5c1fb8089013a312c66382210b9e21de10b8876963705ec126850f1136325250eca21143928465098a1107da22145284a1d943a0752519c6a1046128464d8824d142621644428a110176335a508c95d050e286a29ec54d0a7926c650987db149e0fb442c89ab143604344a486671421024e0498a4f07da26c4005885913561ebc50f8a130fb6199c5088949021a317c51f49b193be0afa158ca270aca28ca049cb1b012632fc4ae8287056219ac15d8a2110b21f1c4a388dd1426075450e888516a10416082808501e11696333824d192218343078a090b4a085c59d45a5821a252412685a506a60fdc04489b109960a541c34cbf905a1f72597c667021a25242fd8ba50bda1f362f787cc9637024c33582bb14a20fb442c82b1050e257412680bb19ad024e0498b1b05922734355877b18c52c6e52883ed1636216459782510176335a597c95d050e286a58dc9df057d26ae513800b0aca1efa2d2c1b11356169429e4859801628843d7409390b2273404986e70576002c50d8a210f5e1f1c46e8947110a284a42cc0930dce0aec0058a5107da1ebc50d8a2086a30d4442c4a958e7627023a0c48101e1024e143895d0176094413a80550e6e0a1c4ae83f7011210440498b1b0b9d13d63338a1089ab13b43a044d3949a068a087c10f039e0bd221acc0110650b4e12e82510c8103ae16980ea859b13545974189886a134a075c3eb059a0104222404b81d613d413c8a9500960622112c273029208922a5c0890996260a269c4d30a9527fe3bc89fe982702244c14be181ba165255fc34f189521b62f38abe905b124c0a3886d04f2015441648bb86a6304a145cb4105151fe614a8475117517e626e85f885830b043fc8b108d9f085c1dc86ce91671f746128cbe86730ce419444eb89d6020420c84c08f832c4445986b50f8125de1fb8be090db0154249897685e3124c17846798fba0a9c538462784e6189c2cd4039844e00e45f943c98f5a12e21d4c5d110da19e4114408f811e0ea21e2c3c9078a29325ebc7db139e095a4dbc4190a1e26da501c1670046007c00d84891009176e12c85da93df27bc5eb480f8a26203a3aec7dd14061d72672c0890b91338e28988fc99c332541e64cdf893e091c14f83ae936f0d4c4db4cdd893612243b54bbb905a06d2541c73b12cd219657983350f9d082e4ce8bba833f02ec1378865013a1384208829f1506082c0268246830b06140cf410387ee1d0a026c107009a040a4f5c425044e0b7c01a89ea99b70ce423742f1880a0bc266cc107007603c2520c2751481335e0b184f0950b04145424cd586ae0ed41d64093850e024c4ae4cd3803a30d24d8c3f701120a1c4ae80bb18aa173a42bc8dd14b91cde0b1813a821302244f1848102120f244d845bd8b7a1cdc2d844eb897a215c2754cd1803200845254ccf977e127a65bc13b15ff138457f420b812a32dc1054aff86a60f0a4b1c3410ed5196e1648bbe8bab193432d87ea8b871754002444f802e00443ef841f089d0a164b1844282271f742e18a5302263162129c25309f211ec1424815884220523e6c0b70e4a2b0a3e4c7c90f9a1ad457f455d821a1572666c1471919024e0828093020525de0a38976999703fc09383ae9993279c4fd4b9f973e08a2405c2b310152a7604481f116762a723a3c07f0e8d331e3d68c9688832d1422081bc8587008c00e82c2998b0ebc1d48413113d330e13282710fd133061fb84e8997f28141134a478fb6199c32248838fba124c4414a339466291a65ecc4712c532ee44487130dc6282265cc6ab15a92bc63bc8af0996f01bc05283aa996b18ec4024327864e0c8424d8c9a89d31eac2744abd88060ecc1d64a6f86a629ba3a8c7511579108e211846a8d2b0d0434a8ae4913322646034cb3880a2fc2658c1c312c522d605f842509220a4c45a4caf8d561a8453b49d980ae1aac155840509261aec18f40fb8462276407d497b92f616622b3c9df139a159a656c6110e8132ae2668089070d32a602b8b6c906302544184a0187ea2802653c1b10e4a1aa415a8712994b0254415432b880a0caa298c77b0a61328e41581be94d3133453485330e5d0b0e24f82950585328620787e8993f11f40d08689015203dc1134c9d8b5a16c404f8c4c99371aac164876a936f13744db4c998936123c2984859854a216264bc4ed09c21d0209dc13b038606fa64ac0fd0fb92bc6020847d15e1070602781c7038131660a38b4512962f440378c58807f00fc0e381a2992708d4436875508fa20ba280c5df08ea140459882469923179c3234c8f8286323624981b49713047c0724af195e23202447c141111d0dde1bb8b88871f) (q (ReplayFast.packedGroup 6 0x28fe136886b10e618140e88a949467180c2f68ba4945f1f74139805714311a3e3478ae494572c442fc4a218dbe2ec250fc7ad14bd269e5ad89a68c732b9c31c417f8a9a05fa4d2cb271349287659387328b47168c4ae4a1b82d2058c3204a19828e124c5dd46398b9e18e250bca4f132910ce3f28432942301dc42b4a078cce2e2a4ffc16902c629124fec2ab082228aa478c0c511e127c65288c95149d274e3ee84dd1066110a4dec4ed0b3e166a4d8c45908fa18724d5c26f13be279a124ca270aca09224d3c3351671267e2b289bc8867267c21949a5945e26562b28aaa84172ed42f08b4b07761f545ae87d913da082a485c089121526061ed8b6492cf028460e49558bda1db21eac6ab08260f54386406b838e013c035485595d20e8221fc7dd0e8a215421f4947828624ce1aa8aa692471cec3338a56923b03745f343c9899a0f2243ec87d0fbd219e0b3847510cd22765e187591789225626e8b5690db2eb435a85e48c9b19345b5485f8556139c2088aac9043085c4104639967218e435ac6b515f521663ed826d017e1e1a42bc261044d20c6209853c8e2f104c202871686530cbc2018328901f2fc412348078e4e0fbc387402d82f624740168a6c8fdf00f412347c987d6165a3e3c77b11b10d264158b5f048d00be02f802f0692216c0db411194aa04443a2406180c22f423e2c0e701e216fc2ac4789893e0e2a3adc1cb13f51c7e1dc83b518dd0ce614f83388dcf058c5c246dd858e32ca237c3f718f9106e0e381c30a690fee20d82a70eb50cfe50380cb07f50cf619e833f0b310cf6237833c8d6f16944a346b38fe62c3a34ec7390dc61c32341c7dd028e141a332c6d716f90a1e143885f13be2d321f6c42d07d9195e3bc8c9e8c732c5c44a45f9962e27f22f2cb170f11178658a89fc8baf28643e445cf94322c022d3ca170f910afe15f8a1e80170afc00542bb8576287a2d2c2bb144115fe15d800a821b04343734287850e18e21bbc37506ed060e2898183177915f60b189a482ef026c0bb43a9875221ea1ebc69d07ad023600c808c89ab138426a456d8bf21f722b1c2db19c5151e40787da8a7b1b8466a450b99ae1f6a27fc01f19a112363bc8c8088bb1b8441843f597ea1f7a161c7ab19550986165880684a7193c13041e990da1f6a080c273013e04042d941e787ea094a0cfc29f058501360cf8c95009a247a0cfc04d1292043450d8a4f009a252408686e7057607a42fd85fd0c9e179c320404d81a21f7c0f3804d192a143c414409d936a2bd2026c1e701a2013444087de809b016c06881e715be1cac34b870f06ae22244b3841308ba09d405d87df033e2ee404e804d196d117602d80d103ce1f7c56f895d050e117406881e711021f7a22ec52915061cac34b870f06a61fbc37382bb147e21640b180410fbe13841368c9516a228745ce86650bda17bc15a83f700ee32dc2a3874317e602a464341e781a21f7c02d8adf03ce293c2b181e913be0afa0f4c8590919079e15e865114360a1c4ae845d03ce15b427f86030b4e15f438581e90fdd13fe2f383e888bb286c143895d0ada1814328845d0c06169c54f445d8bce0fa20f4c50d1139079e0c78199179d0426415856a81a3034408481e70bce1f6c0f480c708b907a608481e700b62b7c06885eb0bc61da43be84fb0e1e1acc55d41e783ce03443ed824d1262118c38341e7821221b4084888500b62b7c068810904da1df434b8773093605ec32786070c8e093464a8a5b08c61f744c881470d060a7c63b410981a2016c56f85fd08ea059c36e813703d2079c4ca89ff12460a5c1fb895a81270af44ef82bf012628742e78b5081a3034408484ff0212016c56f85e7068913fe2fe8c95123d120e34b857e8213277c15f80d11292043450d885900b62b7c3ed8a51000e297450e8b5102c62e1434b877d0f5a308c2eb85e30d6e317438740d193be0afc06886010c0e26ac3ed8a51000e29740498a1b050e25740b1810881a3034402d8c2315bd0426303895481a314f40b485e10bfa169402d8adf0bda17bc2f282790e3e2c7c05d87ad04b201041f780d10a1613fc542872313e20d5c08487dd157e120c65a45fd93be0afc15e8859149e001c52e809316a628722f2c6971301169629e81690bc217bc2f689df057e0af442c805b15be25742d2828716a228741708a5d149e22043d68c1e8bc3277c15f82bd10b229440038a5d143a2d44143895512b914f602d8adf0a7a17ac2f185e90bce1f6c2d280c704da1e1a2d2c6970e5613ec387453d80b62b7c34b805b15ca2b7a1f6c7af07d91236003809314b91176136817b0f0d0fb642b8006868b1df4110c6970ed9024e510894680b708844e6866b0576123411089cd0cd60aec1a287c70a7a024c110834507da1f1c02d845d149d14f65098a1f057a2372246c9ab0f8e251c4e6866b05760af4510445d939a19ac15d82bd16ce28744ae82871655016e5278a51134e016c22e848d0fbe1a8412889cd0cd60aec02082bd163e28745958b2f0a360fe41a98089099603c40838c74891b273433582bb057a2874595874f0b9d11764e6866b057625741438a3f1656287202dc237046617ec4e6866b057614443ef87ad091a188c39184ed0fba0d5c22e8409013a051c02d85fc88bb25741438a3f165628721a2c221139a19ac15d82bd10b1) (ReplayFast.packedGroup 6 0x67a0d1c09507722632076cc11093629cc3b586e91971013602680ed118e314c303865110d6286c3ee870709ce23bc21a8c2315ee11740d140ed836e075c1784093982229cc01f404d86161f7438382ab09ce01341f582dd12220b1c04d883315ee024c5c98293091a1c2c3b640938fba0134303830b109e0ec461181a2809b1f7442f895d1746139c1858949039606dc579860717a62d045b2804d18d2308c5968adf066a03443e78543012631a438387dd11060c3450882571432014c21a409397fa2bdc22e81a31772286c0b1864f149e26ac4e689fb13be2864049855d009e297426b8b33158203b20d1c6070f5a0b043ee81470926139c155874505a6070458287c7008204e402084e7028e124c50c81a3182220ac1e1831308dd0c2e0db81d705e305a42f386070fba124c155814709ce0c2c202841b07620bc461d81be86171eb438387dd055617bc2f6860709f6307c441830d08920c2c02983151066104c12a884d0e19075e2f785ed0db61f74383804d05ba075c57b42e3886e01ac12340ed91ce082a026c7dd0e0e051c1558493036e181c25086d71106107c25880ed10960c2c18a841303622034353831f036e1f7438384a11106107c15586d706160c542098493177e12d40a386070f6213543a2804d04e6213c44f82e315c6263218fcbbb00a610d41718bd6862b0aac249831f074a3022185c4e307aa0e920dbc7dd09ce051c15584930e0e0134303836505ba106c488809b036e0c54014856a836f06dc139826304e6026c44f883d0d721b140dd87710616195a0dbc7dd092606f40db816917260c2c4d8868f05261a221b2c74f18d226c43478bbb00820c5418588388347068c0de849b0a710c663338b9e85e31f740208c41027204f43a242e38bda17bc27d86070f5a1e943dd87b71126213456183410e360dbc33d85210eaa07843b842c186ae313a145c13504b2270a116c22d16c509ee5748afb0581013613d804c84ff0d3c2048a6484f7181c541421b87de0a4c222404d80ae181c3ee804d0dd61bb41a0884f14310136026870709622bda075ca3d043628ea026c27b02ce09ec04e804d02c205940b487df0c0e09fc169804107de1c2c3b680eb088a0a4c246404d813a08743ef827f04f6181c5fe8949021a2d9458186eb0dda0d046118adf009a2ee44ef8a2713ce2f7435b89df07762cb45a08bd30396058c52a8a4f03d2168c2ce8a5d139a25c42d383a3008a150c573863907421f4c5a587c116ba0a2c203427f813a2bda13dc09d0fbe181c57b86eb0dda0d0463487dd00ae3332134cc71105508763ef860718f507765e18bc513ae24ac3ac85c083a30d4c24f898c82ff0a7412340a5882630cc487409d813a02940ee80410a9a31ac35083f70f66015c34f86d302fe259449c834104b6174c37a8b9701d6214c0e8874c83bb31ac1ad854d0d420fdc02b86c70d860b741638bbd0182108c31f8bb70bda05a4423822905c6027c2708a5f063224420ebc833115e1e320e8c4450526123204ec0a5013a0d4c07684e10fba015c0a3849314320aac1398a5510e60f440dd81d10bda2a1441f82b507aa2a6c21b8554813b027405286d30e761f74076804107ee015c26f8147092628641398a5510e606ec0e885ed17c60d044e0868706b60b7416388af106612ac475882a81db325441440e1883211aa052c0ed0fba152404e805708921f74249804107ee1cec26f814701c220b450c892304e609ec13481d710e629542b882090bda15ac4e081c906b60b1c255882b12ce1b2c564821d014a131c1ec894482130d6c1fb881501121d0c45b8b4881db12dc3ee849307ee015c084847d0ef62bc402082950756137c0708a1904e62954439856b0bda20ac042896701da039412e8263079228fa084c7dd021209fc1b281dd03a2245a0eec27f013a1f74084873b00ae0bc435383971272154c20a81dc896f015c3ee844986a60aac2498a19157a09cc13d8a550ad62a5c3b143ff8d761b1c3b843c986b622bc5d043ab87ee17ec3338bb904c6068c41580850d4a039408c857486cb258435d86c70d3a28820eec73b105a2864139886b109e194c2f6884d197615c439881dd0b5d0bc63868955136909fe3ee810900ae09fc35d86c70ee109fe3ee82c705e1042620c846a813b02743ee40e1992a20a204ec0e102121a5c3bc814700ae25543b6849703a205a45dd83d10ad609ec04e81c715fe100c4cc8a9709f61512084c4190b0503860848b7f01c104261b280e109be0fac1ad81470ef2015c24982dd04fe1064457883300fe23ac34b876d02d20444084427f80ae0d6c47684c3098e137c25b8ba105ba124c1e487790d2e1b843d28683108a19e452982ad110e09fc12a834118d22a5213fc1471726089c2bc88bf0eae112442d886b04fe1924329851882ff1a7c0bf436581c214b42fd8a1e81c327643bc849700ae2a9c0a389d90ef2125c1b284dd00ae13ac0b380e1098e130c2b581b5039220fc13d8875167e0ffc1518ca507552a9e572816914bd2a7e02b849b17752a563bc8147092e2eea45fcb8b117d2a161558b1906412a0e328886b0fba28bc32880570c8a2e940be8ccc94db09b41288c9504891cce399899494bf138420d856a94af1f0459a475b93ce1d6a52ac16302d221ca4d2c1491775135e51389a4897b2a5c52684d70979))))) (q (q (q (ReplayFast.packedGroup 6 0x1344408061008a018a030c7dd0926013416e80630f6600b410e83ef00820b1c26f81470da6048c3668b7f02ee01840b485e70682213433d8847055a1a1c3a2842110660db447588c9046a1d5423e86d116ed01863ee809d009a00b410e8041058e2204416817700c62dfc0a384df07de21cc1398a1902260134016821d00822204439866704e6018c36987dd028e0fbc35386a9141224e412d82d300c1044e3ee84930ed61db423e86d105f2044c1838744824700b403186d3009a0b7410e816f0fba051c26f88810f66030445788b7114a2e4c0bb8a7104b6051409782ad026e091c09188730bde0d0422b867b108e1d843a6412384e6281a084c5430fa9018e016821d009a1f7408481ad05ba018c1f5835b03a205dc0b7873b0082051c26f83eb102a09640448599116e03c44a582090b7e048a0d6c04d005a17ec50f81ad09e907463ee814709be124c452807f022104263ee804d005a042410e416f8fba107c33c409d809a0274016850d0439048e13985ae813b11ac01687dd08320872026c04d005a2bd436f86e3013a1de434b83410ed9044e39d8a9f0a762e2c570820c81c30cb417d409d805a01344d987df0fba051c4f740978cce10ea031c05504f21f740318147012d018e45280628127008c23740638fba02740a384df0926058445f404d809a024c0b485ef005a17b410e87dd07ee010401689b5092620b439d89c10e1a18142b8855f0d5612ac62c827304c616a42d782690ad501863ee84df1432014c04e806300c2039a04ec7dd106619e4113409381261a9c354893905a60104026884f0d5600b410e83f709561f740a384df092628641868c5900a627fc0b08b9300c615ea049c7dd01c21dac016821d028e137c049865111121614416873b193a28bc54f826d07d1024e070876b09360134016821d11120fe4020876d18422bc414a809d04a2058c64a826d0e6e30c4049409d861a21cc1398c5918022e4a026c7dd005a05bc04e8169008217ec01681130d5621341af85730116124c1fb84ab024615d439d8667009a31c42d480e507a22342089c09d0bda00b42f789b50225048e352866704c5044e39d870c813b1f742fd809d0cce2e9204ec5fb005a087408988f70d921cec12b853b0362015c04e8a09092608cc4d289e08227044c02085fb005a087436485750e76095c026853b192a079c6188057013a200428282330246155c4158a97078a0d4c474411382c617ec12b40e1805a08743ee8489005a10640b380e103a2143c43982730cce044a0eec9490311074639d85ed0ed217bc4da870c82df1cec33388c702de28cc63f41ad858e1f7c2888163192a079c1f3835b07c61004205826d028e12f40df41778926013c6088a1904e62952022c6d304fa1ff201fc3f7154100b601f8045005a32542318a8e805b00b42358044805b00fc022850f04661f7c30387ad192e1f744c881770912051c1518211005a16620d2c63b04fd02de36b89c4807f00fc0f480b6807f02dc02281a5008211d40b387dd028e139c2448607007e051c24484190ad900fe0e8804108ea059c0a384890c0e09cc5fc827910d6098c32a803f12d206b412083f7021e091c0428c7101ca16bc4b3862f07e907465a2865d03a221fc1fb810f08ba091a0e8c041008a059c3ee814709ce122405b860702ee11046268c0f0422028403a8a6b04c60fdc07241a5816e01143ee81a5028e122420c856c834b2bdc1ab87ad02ce051c2738489055630440d18abd0e8a232443d81370ba613ec127875d0136263424e8849107e127c20781a5088e11cc0e841d7854614f20e8c16710b6293448d41c38bde17b460f41a793ae227417781dc81c7091c1518284816f14bc022400597862f144718453000901362fd866704c5011602687df016e038c442804481c7220c3ee870704da107c4778c01044d02de022877b0bce245c3b686a7179d011602687df0fba1c1c0a3841f008a29545dc8b9304e611a2022c04d0fbe01143ee84e10e0e124c608844900a620cc04d81c303a1011602687df016e011413687dd0e0e30044778832808b01343ef8353149e273433580b7057a1adc52e85fd13be289c02687df09c2072c5ff8bd316821f745da87071106124c155814715620bc45d1841f087e25742eb87b3008a1a5c3bc890d16420eac3b68c29112a2322022cadf066a2b9c2e7886d063e038c5b28c6b0fb22bcc473827b062a082c5a58bc503ae244c228804503462524123827d009e029465340e3880a0b741884093886e0104123882b05c62e04049849b034e038c64d82f88387070c14540ef8daa2b6205bc04d0fbe2ee405b8a6d01de12bc1b4836b111e215a077c0b7009a1f7c44083970cce17ec131826d192a2ee427087dd0e0e220c24982ab028e107c0e0843f0082215c1d180ef0136091c0a6898c816f01343ef8353016e17ec12b884d075617b4523825d06162ee402687df09c21f7424982ab028e304421f8cb107410eae209840503610e8e3ee813d027210fa1d0c0b70f6608a433d804104590e5e33388c714661f321b2c405058e2a4218fcb4107761f4a18ac5e10d6a17e2185c5ef15310bc60e589cd05e109ee5738afb168209ec2fc8b4b066a1aca0ebcba312e225bc484811f03ad0bc626b8b4d06ba257213ec6030bda29120ebc5cb166609f421941b788a2) (ReplayFast.packedGroup 6 0x3ee016878f0f3221e443881af008e17a44418401049a05fc07d823d094e21c4016824d09c6095414c866d026e230a0bfc7dd0926220c12683f305561e6427681e109620ae40598437048a2a2c2128bbf02fd091632181b313960c920f0c7dd0926220c126823d145a2a2c20f829d177e02cc12341af90c20fdc044824d12160dec1c540fb817e138a023c5e70fba011c35589b70461011e1f987dd0f7a0aac43c84ed008e143c25882310d0214c435386a909360d7c059843906b610dc0a484130cce0c942a8840c808f00b412687dd0f7a0aac27684070d0214c424d841509da1ef43cc83f30802101c3408c95005a09343ee82ab0f1e1eec3db88790826199c07d86470c961c4c1fb80470a62126c3bd8c950fba0a040f0804d035e20cc2548b6f04a506be5df87dd05560ca412684c1059a02cc21c84c903ae088c0d78244808f0dbc625808909b2011a20acc4506b6108420f84a9019a01f442b440d80ae2e7a203c9b70fb9100628882c711f90fce3de84ed005a09641a98b291675097e044825f09a207c2178c68d0e3a1cd216dc2f107cd0b4e5fd82d285ab05143a942798e060cd4591422b80821fe20e8c1d107e609e20c1c2db0305041e139822f045616b42c287fe80ff0b541fb8105092201fc078810712662a821e3c09b0ce908161b588248407041c01e8333156902d610282031319021604283c7022e02d21f3cb4107762962128c04104a20b3c1fb817b011205b420088b501e216fc43480570d16089c4998b8f07ce1e8a200c16d084a165a1fdc0891016133c13e431d865217d218dc31d06360eb21fac765044d0fce5d188de87cf09cc58943e388262da2005c2bf001505be1dd8b4111ca269c0b743d1943a26521e4c16919050e5e5a083bb066a0e5a1e1c8cd05de1b941e143ab84e62862169c8cd05a505be1a28b2302dd0b4e3ec89ed041905be4f68b47085625640b7421190aa295a106c6a3041a079c1d582d2830f2ed45968ba30776256446f8b41134e1fd41a2840d0852084435187ed04f2061a1e1cb2d16450e361dd838c87430a5c5e3426389260f0a0d6c0a50e19061e1d081870505024e50e809281f7199c07d416f96c21fb40d6828302de098c13c43c58d5606c21e1c04f014907060e087da876f09bc3ad4279979a09e21d5cbcb04f10e865e9842e835b2f4c0d641e797a6079a0c3cbd3030d082e2a1820a872f2eb43e9438d8bca1f521c2c7c1166d0da634c895e812f025c3ed408d804202321afc9fd0fb90d6e3ee85f118890d463ef87a70f6a1cba0a6c745029a0e12183c77b060d05b620e814302d90c561d983b703a60c521a2cb410776233219ec4cd10410cb63ee82ab09261d12178c959084e0bc218fc27709b50c4e2f7869b0ed90bc63fb8b5885df0eec55942c583de0e2c5ec83868513325455b426b80320084446882714c5092e1258c8715a508e613688a2846b0a7411341e98496058c0d4417782ee1f6a0ebcc8b048d0756273826d028e085c2ff41cf8efa0bbc1a241c18c22095a0bbc24b0a1504ee13885f4812715941e540759426072c338856515a100b616287df005a1f6c049813b00ea00b43ed826d04a2058c40e40758dae299c53c89e50e1e025427683f90e4a259c4588075047104ee01687db04da024c16287df0dae058c5818251123229e447c83f913ca13b453387dd028e124c155817718ee05140e78af10c3e0d32068c04113b5024e162802d0fb609b404987dd012a1f7c27382f108ba21f2049c02d0fb601dc3ee8707028e139c0498079063d024e1a88b65005a1f6c0b187dd028e09b424981c1067a139c15587451192217c4ae826f16662ed403b8b2d058a1f7c3d68ba304a2072c5288bd301262f4c1a88b65005a1f6c0b187dd028e09b424981c1067a139c15587451192217c4ae826f16662ed459682c50fbe1eb45d181cb14a21de45b8887b11b22a7c4ef813b057a323463389cd169a091c2d28b2703d2075452e82e1065a2bcc1448543046a269c39984d704d6188c31583571989024e02080d107ee324c14b8af111b2273409c8287048e169404984e3191e277c1968313169a2bcc14481d7164e150c46581d5046a135c52e89a6865b0b143ef832d063a075a1a8c02d0fb6058c3ee814704da124c0e0833d09ce1cdc29a433d858a1f7c3d6888b0c1618245658a0914510cb616287df005a1f6c128816310fa2a2c48c431f883a27aa18ac2230a550c4656e8802834b058c13a865d03490c3656e80f0846b2d041dd8234861702141dc838c860f19b430e42fb86662282178c601181d0bbe2f18c5c846b1f4c11a42d383a20a0a162c02d0fb6058c383804d04a209b432180bf10661f72145c2970459002624c8008850b202433e8978801309dc004427d85660fcc1c6427b817613c213ccbd3086109a63368b6c84c72e8c46f426194121f0a120c297121508d63ec88cd0fca27b40f386a305062f2c21881d084231fec5e4420d933a1f9a105cb4b0fad082621687be83d315fc3d7400b80161eba0f3cbfd0fe107465fe866e835b2ffc3f8416f97fe19ba076cc3901d9038e07187dc828b13b4582412f89da1294534412380d201cc64240a58e7e0292089ccdb0679027637387da80f30fec3ee40638c9a1f6a030c2c506a101360068260809702f4025404580f2089a016c02d043a)) (q (ReplayFast.packedGroup 6 0x124c20282ab09da0d3c47a8071020a13b43de834f0036008c0b680cf01ba00b412681f2820b0b1c069cc3f188e26fa064c06f16e5023e026849f00c224cc047885680db1bb437587c280c72d843f681e703a20a0a02ec13902fe018c064887902722184094806d00ba1dec30e85e30112058c12687bd0fba13b406383eb01a604140bb86ab0b6e1cfc12a8041123e0a4c4f189af0b7e2f6a0bbc4ed0f7a1f74031806d0ef6032402e80c7020a0d3c04480250272232c1f585c5076a21e443080d3052e30543dd8a430eea069401d8177048d06963e48aa30e7e1c6443485870d7e241c4dd87c282ff1a8439f870c82ef00b412680cc827301b402e877b0c3a178c62e41058d42125c0d240c9804a299a036c879004a299c050802500c6299c0b1824d00da02fc0618a8b06ae0fdc064847d017a1774099857d044e0a4c18540c980c61f740ea87dd0d42018c24b882b18a102861fb8295189613a4160406d80c62c7c03187dd020a13b443c87bd0fba0094031805d01921cfc01680890d421dd40b1824d0f761edc23e8777017a01042be8137038a0ee41fb891f01e223cc050811700da01cc314886904be133443084cf0a9a0b0437586ed02f2233c31a815d14e904160ea80630fba1a8424b882b18a103260b1824d019211f42ee804107ee04142be40c984ea03240bb86a102c6093430e849712aa070c2f78cb50cba13ec6248989027204120b8c66702fd05b63ee8c2718ae0cb20a5c03b038e07a206acbb5004200745d18b330419034e1f5895a80ff2c2c114405f91c22a1c123405d80821f74031817100ba052c0b6805f14821cfc3e48089049a0fac4f185bf14b60b3c16888690b5e015c04f80d3135d017e0b686a102960354031824d004a1f74533808900be05b429b891e80bf010448f83f701e2017c1fb804100fe30ac240405f8e7e254c28d870d0b1a017a0b6c14b00c61f741678424829705b43ee4139807600d424f83f4825300b4609405d80c61f74167805d02da109202ec3f700c613b406a846708be116c23185130082017409486a1049a1f7461881050e7e14dc28d89530e1a163402fc6eb1462094202ec0630082116c233851302e21f7404482cf07ee017441c805f0a6e247a02fc45b0fba2a2c212822f0dd61bb412d881f118209a202ec24d00be01744d4842501e104a63ee82470546110c0a5812907ee0c0206ac063005a04d40b8824d03e602c406a80dd027201040d5413988b2115428340af827206a40578744835f1f74244841d130903ae0758aaa81272d3404940bd84b208f2031c87900c61f6c333874f0f41018e0d782590f7a1f74276808907d60d3c03180bd0812336447f8aaf04fe280c09a8caf03c205a411e861c80c706bc43c87db0cce15dc3de87dd0f6e13b403181b2847b11f4020882e83c309643ee88050342125a031c0410fb620f43d08259107e06a425f8135026611d424f81e10d4217bc2f680630e5a16343ba84fb0b1d078601d83eb011209643e48897030a21441ec89510ab106ce04483eb069e21e43ed86670f4200942e281c2835f21e404b41ad975e25b437d418580762e220bfc24d0f4603ee03e80fa82f31fa45268479097d03ee04f87c481c7000418c40b382d22b92023c0c7159d00963ee8493004900a617c8437026a25a40c281f4804b1e6405983d509da1f743de82ab005a011c059802504b21e64071803b01f601f403386ab058e00a207dc88309c5038e05986ab04b20fcc3ee87bd05561e64276824701c612c4210841f096a12a466588bb161a138c020807d00ce1c3c4038b9a81c7038c1b5888309c500a638783f901e200ac0d6402584b21f742f8813501f612a42ca88330052035401281a881670fcc3de84ed02f206cc0f087dd09da0fcc0bf8179036600b412c82ab01f602cc0d741e183c20d4c07141e187e61ef427684b519bd06ce3ee82ab003600745f241798f3226640238179003610140bf83f30f1e10dc5df803b0c5a250417c8c87052e11f41df4179880a104c016817f0fba0aac3cc84ed02f206bc11e81b30d421c320d9c3f309da1f74155802d02fe05e40d78247008210dc0eb81e10b2224ec0d984b10ad908f620986970cca0f3c044835309961e220f0c0bf01860fdc4e9812905f906be12c87dd0be203ec258867282f310140bf804707e61e642768c951332199c4b083f70082104c3ee82ab11062c7c0bc8247086e075c22682fd0b52049c481417f8fba011c12c83f305561e643ed817f08261044202866703821d3c40680410e1a05a42f683a30d4e2efc20681d682ff1f74155817f003a006c1f98be482ff1f6c01682590fba0aac27680b306d623d424f80fb80fa17c425480cc816721e402384ed0cce20f412c87dd055602cc2f883a3006a20ca059c4ed0f7a0fcc3ee82ab048e02cc25a883311ea014c60640b386a6038a023c879012e0d4c07d81e1005a0fcc3ee82ab09da30843bd824101f607843c7817f080200b41f98c210ef6310c05984a9008e08f421b40b387e602cc21b81ae8483310c3488745008e12a421b80b114f908f60678be083c326dc3ee40478fba1e3c07d817f008e100412681af0962108420f8425047d06be3ee82ab0d561dec1f9878f0f3221e42768443087205242a88a090ab612cc1c080030de61d520bfc02d0b9a04dc1fb824117d5) (q (ReplayFast.packedGroup 6 0x6ee2e281270585056626781f102b20e2a0d9c127121506be3d387de834f1b843ef41a58fbe18440568a6f0b89062614f83370b690606126827a82ff100c65041778fbe1cbc0b6c4ed000a09aa022c42512660112075c02d142625741db88bd01d504e600a8a2c82570934144881a824300b45d485cc81a7022426583530ee2320c63a40c988fa0322028c05700a216ec2de87ea819f1f7c0028c1a815b02b43ef40cb8fbe1bb430c873c81630604058814108c624d2058c181049a226c64a881a815b0014656408f8dae29ea02ec24f017e10941498b790fbe24cc0bd805d14ce123c0bd82a505260b241fb8089144625dc1858c4b093e13445f2804f05f6103c236831480bb1094149802d000e093419f8089019a1344267806d00ba0a94047802d049a0224448408f891e0fdc164826704ee249c047848f032e063c0ca8a8d0bd632a40dd408f8fd2023c39f8328811f0acc3f48403082e153c0904071805a0934044813103ea01b4003817b0ebe033419f82c9032e063c0ca848f09a201740de81bb04ee015c10f80710bd62db2038c5eb0a7e1164021883880db02c405681f280bb032c56d4007800e1f6c0b180070fb600b4126808909b2001406684cd0e5e017430985dd18ba2c7a02ec4cd0929009623e823100822e42003c611005a022400286210c22199c0038215026a07aa003c25d049a1912002c4ed10f21f7401282ab00161f6c0168493011204ac0e0800500da13340e140059746034c3de800b0fb6009402e8a4f13be001c43c80970396273433381c10aee1eec27680050f16070a002cb65118a2bcc596802d14260afc3ee8a7712ba0edc46e8a5d169a0f444d3834513da0eec5a083ed10ca2fec3ec849305562ed43918201011e0b4c0318005034e0f9c038827900ae062448789490b1a1c4a047c7dd09260aac0d781390ed21c32036c91d026a1d1405881ea801702243ee87bd00da03f4003805d055621e427684930cce023c00583570f161b5c37586ed0682191c1fb8bbf014205b42ec84cf09a21d9c0d282470ef6098409e85d105a9002e044887909da2184067800700ba1f742498bbf004a21e4391804d09da127c533824d0fba262c4a3800b1265033e016824d0fba247409e832c811f034c3ee805d000e124c044804d0556009443c84ed035e033c499813902ee1b5c04741778e46218438986f7071d023e3ee805d000e01b407e804d09da0aac0d78089019e24cc2498089059e0fdc5df8045154101b6026806c80e321a41f185b280db023c0698a51005a284c00387dd0f7a01741558025176a21e42768a67165a01c41ab878b0dd61bb45d183f702fe05dc036877b0cda09845e38c430aa2174414b81490ea60c2c4a0814482ef21e43de802514ce13b43ee805d000e01c4050878b02ee0fdc26884cf06ae0696020824d0556124c58f8163177e0ca46228247081e0c2c526828a82ff0d5c1dd8b6505562bcc5a08697121a073c4ef849b139a0af453b82bf039623741f6895d14ba21945a68bfb07a21f644d3834505a627b45e18bc5000a018c2298cbd07ce14a40ee827882ef0fdc0b6c3570112256c1c58a7f005a0224126837b025311f43bc80c98ef601040144071805a034c0128a670112093400387dd0f7a0174155887909da1c8c43080a119820fdc14980cd019204a412680708253017c094802d049a0ee4091806912662bbc12d87131412161c2b7851c8253001c3ee805d048e10dc01e80f100561552064c02d0112093406681f119820a4c1fb87dd05560324126807081931c3420980c9048e10dc01e812909ed050e56f833500b61f3a047c7dd00ba121c00387bd055621e427681af0286118c1de816d177e0284047824682db0094533414389da1f7415581af02f60b3c51640cf849a033a004c00902ba1bfa09cc4130b6a243c0298c4712662a4a06ecb4d055e273444c8948819f00b43ee813d065a033c06e81f4800f0b24003412b84ba09342bb40718fba10940a1800b82b602a415c400790f2001c16083550fba13b42718cc102860b9417382b9172a02a404b824d02b5001e355805d000e1aac3ee805d13be00b4509809313fa2572003c00b000e2192005cba3005a009446283f700e20c0c583840f0d5621e4044800b15be308c17482eb070e3304511886109a2070c0e9806d18b61f6a005c0d3004a23143de805d07762d045968bfb16ca1f643ee8af3176a2b0459c834505a627b40e5800500c60f9c59188e50256034c2098c210bd6178c51c400793be00b450982bf0016001c1708a5111ba08c415e4093857e0edc46e8a5d14a208c44e681cb012504ae208895d139a0a1c509841301a6009443c89df0ace2d344a483d10e1a2944388878b0386199c2c6864680e313b43de87dd00ba0aac47a80d3004a23141dd8b2d0d562d945798b41176a21e42498089025601743ee849309da1ef415580711666013c420832082570b4c19a884107ee2ce41908ac1009e2b7c24f8c2305d20bb4175813d070e330419688610386033c0368c650fb504a601580f0820b0eec5a08af3134e0b4c599804f10820c82069c2c710f204143ed8667005a096427687bd069e017420287dd0556124c6238c3f11ea04ac0b6807101a600943d081c30112133448e40759682082c1a283df13da01d4031827907cd041602e87bd0fba) (ReplayFast.packedGroup 6 0x8f63dc87de845f1e443ef42258f2e1f7a108c6190fbd07de36b87de83c31ea43ef41a18c2e1f7a086c10d05620aec0168a12830f09cc5314049893605a401682590076206439184cd01120fac530816d02660d3c1b38c150376091c415856b0092089c0f084a282d7020c4b380f0823f1dc43b58169034103fe27c83fc81bf0a5c5d540d384da1642064c163030102063bd892d0e1d00ee016803b0f561b5c5cc81370cfe0fdc12c84cb09fe0204044898301a6292406f829706e60df41df80c90d56138c1638a29013613844c640df87ee250457886ab058e24b438740d387ee096426580810112007461a4081805a022426580cc80f725dc020822a807700b42658089130609641a9803b07ee052c4bb8041045e08aa035c08902d900ee1fb802d00d6093404484d909960d4c1c5814b00f6091c0698983007625dc21280f10056020401684cb011227740b181f681a700b426583530112052c035824d09b20e2c03d8247192a00f4078802b12ee260c040809b0f450206271816b135d01ae01683530112132c0358259130602043cd87950f0a13fc60c87790192138c1ea82c714520e9415587dc810300b43ed8259045e0d4c04484cb01be0fdc1c5814b00f6091c027811f005a132c1a9808907ee052c117806b04b20e2c03d824712160a5c5e0813701021e4c3a6823d058e0322040c7db010201ac16e802d09960d4c04480df07ee052c1178259071601ec123803b12160a5c4c1856101a61b0436389bb01fe17bc15b858b0435047e3a783cd07561f72069cb8d02d2034a06fc081005a132c035808904b208bc1a980df0dd61e14485838b02960a5c03d882b0fde145c12382ad023e1014620411f809e1f6c118870d023e05a425f847d18521dc206fca4f005a284c4ae826f05761f6c040806b0462273414388dd14ba072c4ef8b4d07a22cb457989a716b60fb42eb825906a602242658ba301fe06540c785ef0d2a1db40e08adf08fa010412483f701be23940148b5504220e3416387f705de2d9451483df030d047e3b5849b014903fe01684cb010201ac5e0813704b208bc1a98089044a0b14525811f07f21e141f880ff10621c42112c9770482013c24d8c2918220f345c9822504aa233a120c77107921daa11ec081121a30a4572406b845e0d4c016808909961aac34b86a107ee0e2412c8159029601ec0f681f1048e032421b803d009e0be403587db19322efa035c06b0692062c23d80f502f212645df422f805a02242ed422b93461d02106c3ef050907de3ed824d017e2aa432181f70f3906ce433822a829706cc1c540818256020206ec3b7149e1f6c55583d1117a03745134081859200b404484cb04b230e45c1814b010212b425a898f1202148a040c0810b05052e1fb82590295081605f820480f31f7403c8bec841711c45004201849e2f5a0f9c5250fbd078626682c301ee229a0e8c133116d05b612c8135146a2184530414b90421402096c0f10b7e039a095c2dd06ce22ca08fc3eb1859041e0168247149205b413584cd192e14cc39740b18032007c0108a4880ff09344e440718fbe3304056405d805a1b5c044824d06ae24840f981ed0426085426880b100ee00fc1fb8491132e002c096830108da0fea01fc5090255002e0bd8089092200fc149842513e5002608986a102260fdc37086ed0dd600b42e6808906ae00240ca800b0012096c08380bf01863094113400b83c201c4183800b0c4a052c61e400982c6044c36b810707ee02fc06186e10dda1bac0168089049a0d5c00481d10226041c05d873f0e2213ec2a688690b0a1b5c1fb86ed0dd60224126835700ba01fc02e86ed0dd619b45a7407f83c219b40a5804118e200fa004c26d03da1344038848f001202c4113871f0c6501c61368239060e052c3ee8a19093e0c6a02ec1d10226041c05d873f0e2213ec2a688690b0a1b5c1fb86ed0dd60224126835700fe010c0728c71023e080401f807100b9080604481e1007d041e04483570f3e074437686eb0dae0224126811306ae1a8405e890507ee041c3ee82d910de215a083c1e107fe18743b8830714ea0d04362814b09de06043888107007d074e044897710ad07460e985130dae02241ab86eb0dda1c2c0e881e10f86321c01f41d3818e0d92089c6e1022600b4126821503e5044e0898b4f03a507ae63a81e9891e196a0f3c2c91281044e0168089049a07d40f386ed03a61bac336848f02f60224126802d124201dc00481ed09a2044c0f4883b05be119441b41e98d52015c027853f0a82091c021829507ee210a0f3c0bd005a09340e9848f09f6096c2e881e7099a13445f58753052e248403b81f305be0024089883b009e127c12388c91341079e044824d005a07b2004c4e50011074e36b81e10dda00b4044835703a61aac34b8a0907ee312c05e81e701120ee424f8997086e321c5df88390bc629ca0f3c1dd0495074e37686eb03aa1bb4375802d0eda241433689df057a248437686eb068219b40a589cd16821b5c1dd8b2d14a200b450982bf07da237452e886503a62d942e68af3039606045d1895d16662d3450e8995134e2ed416941e1800e08e20eec6ed06ae250c1d08aea817b1dec05e41d58f8602f2031cbb500c5074e0b185630e1609340d0876d0dd61bb41a0809c83a300b449041c5817a1872081c43d0205)))) (q (q (ReplayFast.packedGroup 6 0xb423a83f7008201ac2d0400b8006002c01787dd03ee139c4fa86a107ee25840bb812b0d0202dc2b0802d04b201041b382c701120d3c48f86f50bbe26e41ec8033075e0a8c154882b172608b2019c37d0621002e02180890fba0fdc02082590256002c273848912c20d740a3803306ae044439f854d00962bf2019c7dd0016139c0218003005a2814095847504b20b3c04483f702ce12244b081470482092c1ab8111068207cc42785db020e0f1c28a803280970d8c19f8c9c8017010c23a825900821f74167808907ee001427980cf00e229bc0658621034a02841258a810682002c00284f301420fdc04481a50c4229bc03887dd00860b3c127804a80170c0c12d8167107e012c0d5800d040204d4005404b950211d412c80410112059c0d9883f135206ac113813500f605c4333843a80871a841fb86810086063c0cb824f0bde245c0ea847d026a04cc4998c4b009600142798621150215f40e0404b8d420fdc021824f0bde245c0c7819703aa04cc4998c4b026a065412c80890fba0d7427381470e7e153456c826b193a091c2c0818480871a0412c80410fba1a841fb804308fa11e423d876d12aa125c0b489f912c2051c55f834f0fc2262c5118177052e20ac5b1404380061a0412c80410fba0fdc41781370086092c4fc81f30e02052435087dd00060fdc021824104960d0466e83571896258c340804104b220bc09a80890e7e012c0208259105e04d402880050382188460a857c80a3139c42782c7040e2eec17c80951649012e57e833f0096022400281c10582188407e858d0321012e1ae84e7109e081c54f8c0280871a040208259172a033c2738961058e0d9c4088293172622dc0b588aa8007000c12c8089008604ac178804b000a13cc06780ad0196092c0d781e1068228943c087830fd6198432385d50d49012e001835d0fb9010e3bc804b06ba1f72001c6a100861de430e895506260a2c4fc80028097001430e80cf0196092c1a040438ef21cfc025812b066e31b435085270e1a0b5414582cd12ae0fdc044825900b2068427982b7045e2b643b987dd00861ac4273849b01ca0efc4b38167028e0cb402840598e7e04ac19b86a10a4e0b5414582cd12ae0fdc0448167141e126c3ee891f01fa0f34159827309ce051c48d820702223292028c111048d012e02586810d4221740958051034208440f982530d7a09a2028c68102560bc4350885d0f061e0402585e700b21ca402886590fd6198c32340598d0204ac6364051835e1c8c24a824103c60ea2025c5e706d100be02584f30d42091439c81a70e3200b40d0821100a20244163812b00820fe40d3802f0da211f430e8813157d00be35087dd028e010412c83f9034e01642c58ad90bbe33940cb80010d0a28544088803091a11ec24b802f186e091c569812f03a205aa02cc04104b2214406b85ef06820f5c00082970112177c40183c100b204cc40b40d7808204ac12c861d038a11f4246813502660be40d680c504350246350824502561a02028c1a7042206843508245117204ac34a404b8d421ce40d38719048a1f741a1821d0e46133404480510e560fe4350812b14c2225c611813306b2000c4c7804a80a31a8412281a70e46022439c871903fe133439e823d09da206449e8351043a0d0c3ee825907f204ac5308133028e035c2c285870b1a21ac103809f0a3a024409586a10eea13343ee87390bda17bc0b483d700a21d2424b4051808206d40de8057032601442d8810f06b201ea048c6410c3a02440b18c8281231f740a3804104b21dac30e8cdd109e2a7c23e8207021e027c123833f012216c206bc041123e225c4dc821b07b6035a1a1c1a7043a05b219fc8d30b0a0392073c07d0182039a19bc1970332066c1294097939e025a196c259038e2cf2192c0c10f450c7e12c8167008211d4269416d811205b43ef41038046334a00bc0bf0f450046008801702050c662828499063d04e60098138862f09340168c54862b1cac5fb42f58e4e1c8417a884105ed017e016805e805300b40144171817e05c20c3c667030d00be1a5802e819303243ed4307800a26f2181c0050a3d034e06987da837702240dd87de85af031c4d987de807700ec16b41db86ae076a0c0c1810fb5001e00387de86030f0c1a242fb805a2772177c02d13b90bb601685c885d30d4c01d88a885cf00b449042e5805a185215fc02d0b99037e41c80df05f9076e14b86ef144507661f688648093277c0168a13057d000e3ef85ef04b200ec3bc80cf025618c43ee849b028e01242928637110e076c15686bd0d7e0764273826b0e8a000c3a8406b80d61f7a06ec0dd0fbd07760ee87de801300243ef405d80ba1f7a089c1130fbd041e08387de811f023c3ef4005800a1f7a050c0a10fbd05be01d816e839f073c3ef41c183821f7a05bc0b70fbd0b7e01d852e85b328a43ef42d589061f7a168c03b089d0b3649487de858b11743ef412f825e1f7a161c03b09710b064e887de857331243ef42b7946a1f7a159c8350fbd0a7660b87de85332dec3ef428b8e9e1f7a144c03b09890a1601d89e8850700ec1a1415b82b61f7a140c5c50fbd09fe63c87de84f728a43ef4279807627da13bc03b0ced09d64be87de84d31a4c3ef426793661f7a129c65f0fbd094601d84ba84971bac3ef4245862e1f7a120c6ed0fbd) (q (ReplayFast.packedGroup 6 0x133426784d103ea084c01a84ed005213b400482590112000c0d38225039e337c0e181a9125e07240ae827c8053218431e809d00521c1416b841319bd00d626680090d2e02cc12c80030e5e073c0d4883f07ee288a018cc29048d007e01a800905ba1a5c059801f0fb6030c02982cb0061000e0058003001200a40b48c228053090c3ed4003805200241ab800313e22bcc3bc8981165a072c01680c7018602ec509895d0d2e2dc4110826704de277c0248b411992024c1dd893303b22e8c15c88cb02ee289c61480eb1666269c5da82d28053002c3ed400380062a2c3ed401197d2236c0bc40098022002c3ed83f700820024255802d002200e412c808900520a4c17b880312e6250423d8437065e016402d82ed0b32330c54e84ed0b3500a6016802900960fdc0208009095601443ed405b811200144658a9d099a31ca02cc3570615014642b826d026605045638ca28013012c014802d00222e8c12c8a1315be016c59686ab09c60b1c15c813316ca047c005849b0fb629444ef8181001225744658093076e289c2d388bd0aca09b40a08ac715562e3c0da8a8b04f60f541878bb50209012e1aa801100161f6c05f809b0e8d010e23c8b1c80730044172800b0fb500460168011026a2e62008c02d0a96004401482590072010c02540398fb6164c21284ef04e600b42658259008202241fb80110a9610940788073025a03fc21b8039009a0d843d1897502b2027c080814f0ab216bc02b8223082612141ca8320808700b4044825907ee132c1a9814b024605640148247105600b412c8b3b00820b8c08e80f5008611ec25f8ad50d5608c2021c0430fd2121460840438932057c0dc402982c61f6c0b2816102d200b400584cb087a2f040c5818d005a096404487db0016132c06683f702960044020822b0716010c0288b650fba00b412c80890fb6002c26583f70296048c1c58bb50fb600b400584dd07762b7c02d8a4f1426273433582bb12ba0a1c46e8a5d0b4e096404484cb019a091c1a381cb07ee010459682e3086e0aac014804f11a6098c64d80590d8e2bcc19389df15820e4c5a68b39143a285c084816e80b3051c64e405181120fdc1ee83e1061a20e2025c2e90015010e1a984cb05861f72019c025001600b42cc8259167500ae58487790db21b544aa83130451009600583f70112132c081400b8016007c0198043005a09641f787dd004a069c005801f008600cc025802d04b201041f782c70fba022402c894115aa0ccc149847d08f211ec01786a90d4e30140f984cd00a2298409988b701e200ac5f7840b09ed01660198043003e012c16383ef005a09640d3859900a200b42cc808900820a746728a9d15a6097c266813701be0cc4197885b060d009620282ab004a1aa4353870b180a13344fa8c1500d63102012c7dd09ce0aac02082310926016409f81350e8a02bc06d8169004a1db202cc40505560b1c62384e707de091c6228083012a0f6c1d380a301e10146044886103dd012e3ee802d0d2e308c2f685ef13f22434614806b0762091a021c00b0fba007c24986dc806704ac00f402f8eda30a43b8401f96ca00cc02181a10422282413a8413005a002c12c80410bbe0b64017891f003e012c19e817680971f7427382ab124a019c16482eb09c608c45ca401f805a010c0258ba316ca2cb400580330342084450484f304ea0b641dd8b41005e252408685651426289c104891f13e22974170886517f61f6412c85df066a2bcc56f801f15821f7459c84e70556098c466826b048e27b406a402f80162d9401980430342084450484f304ea104c38783f905b200b412c85df062a161400f87dd09ce124c15589fd04c609ac0528849048e015c04f82950b662bc431b876c803f007c017404b808209645b28033008606841088a090e1e09d44fa89e502ee1f743838493028e0aac131814519260a5c33d82f506822be2021c02d008609645b280330fba124c0a38b0309ce1c8c266808907ee05b402881691822012c5244051805a1334530813307ee1f740a382590082213c50c8207009e01443ee814702ce0b2423a891b00f20384046882a80a3308c52484ab03760194271404b8fba0a54150814c80872d940678033801600cc0fb835707ee312c044824104960d0402181e9091e059c4278a8903d6091c13f82c48087002c120824b068200cc4278043000e228a021c03303ee069c1ab83f718960104044824104960d045968af300860fdc0ca824f122e098423e8af1172a0a4c113807701360acc60787dc808727e412d8043000a0704310807703a5010e02182310ef61aac0ee8c43199d010e5d18049005a284c15e88dd139a23542b28c2302862b7c4ef8259066a072c5138107117a071c076804f0796080c0b18a191582257452780dd17662ce45a68074806700b40fb81a706ae0fdc6258ba300820964044824104960d0459683351426072c57981a109e608bc15b81f31412289c46a824f0aca00cc5728261122e2b7c0a189cd057a11f457889df0092237445e8b9505260f2c113822b158201dc5da895d1672293c06e8b4d00e900ce1fb8357005a02240ac8c4b03d207ac123849f102e134413586cf03b604dc272811717d60c7a00fc02d059225fc00f88611041007e10b8259010e007c00c8275053a2a74209837906e213b439d861a805f) (ReplayFast.packedGroup 6 0x2cc44bd40238046000a005c00309fa000c126820a80030004005404b8002018a021c00100b900ee0008112807300040dd40358002023a003c001000d0016000800480670004183403180022792015c0011605009e0008280804b000446540238002299a00fc00104f5007600088ca802f00044d687de802b0004397401380020902008c00103ed00364fa8001801a0b7c000400f8fe6003a006c00d0fb605ec28784cb009a04e41a98278801b132c3ed8089057e0c5c1fb80110152004c3558697003e003400887db049a000c00e823f00261aac00a84cb01120bbc27c8505043e013415f80a9087a16d407c82270136005a006c0110fb60934001801d047e004c265808905de13e4282821f057e02a4265808905de013421e801700de1a5c35583f702060afc09b83f7062e093400680890996017c1238a0b007a1bc406f401f90ae03dc4a08acc803b013415f80a9087a04dc1fb8317049a003401684cb017e009c21280f701f230bc5788437125a007437786f10e99007638a85b50e2500462658277099602243ed82ef09f2141410f83f700261aac34b801f00261a5c35580150fb6013401684cb01120bbc1fb8317049a00440be8175188610f400e83f70112132c0378103177e091a00ec017129e0a4c1468c2f104500463ed82bf00261a5c35584cb01120bbc27c8505043e01341fb8317049a0074504825b0076055c0208803107212ac149819d084a0044078401f88fa010417c401d809a00b4265825500c2304c11340138fb6058c00983f7049a000c01684cb08fa1dec5788569103e0a5414983731056215c0348016802b003400186a10e7e06c2009c7db057e04dc001800d125a0484387400f870a00c2006c8810fb604ac000c7dd000208c435486a7001e007c0008013001a0074011800b00ca025c026885710660a9c5df844d06320a6c16883290512091c119823709f204f40e681be801f002c00f80230002004c00e825b004a1a9c3548a090bce01fc001825b056a273c0328667012e3224483856f19c2003c0458131001216a400a88e103ad0096000877b0bce1db200fc0010ef61aac63140018026003400e802300ca00042f685ef00d6007c005802d0a95007e2718009005600ca000c00b000220543ee40018026003400e806509c6007c09a80bd00021aa43b64001801a096401c8b9300022c7c5eb8022803f10dc004801f004a1a5c41d805300a2089a012c00b003a003400984e3004a000c0d884e305ba2dd41b6822715f20a32019c065003a10dc009883a8057015c029805501c6089a012c28f1812049200fcbbf048d005600183ef0e4e1c4a004c4130012203a009c4930fb90036016806504aa01f401283ef058e0964094800d0936007c3b7400d80560094005807d0182096400a800d0026016400e802307de0104078809f058e019433380f3025a101451b85b30e12015c02586fc8057179c61080250046002c44085e70d4e1aa45eb40258016000c01286a70daa211c0d882ad08261cec1d24025804a002c12c804104aa000c0158a090362104c39d87dd09ba0aac033844a805709541a08023001606541028bd6804b008c012800b04aa000c392803306821f74155802b032a08145eb402b84aa000c392803306820034009800b089a008c3338a090452329c3b5802b0936015c05240338006066c02d402b8a7e16242c087d10b66027c00b40258132002a00ec04100160964011800318d6199c1a983ef003a030404c80fb0649007600587dd09ba1a0412c86a1003a04f4035803919ba009200ec00318d6002c3ee8815127e13741f783530046199c020801d0d42019412382a30066000c39f86a1005500ce368847d12aa00cc12780c50172214c15a8057122a271c404890315ba049c17e4033906608d2012cb93083e235a00ec7dd0046002c00180330d0200942f685ef056a245400e402591021f44440800304ae183c306801d122a1624077401d902a09641f784dd007a007400d80e7127e009414282510506140c1f0894d006a08340f2811b008620ba019cc6b0005009620f8833172623c2011c7dd00ca008c21b8033004a013c2498003055631ac13183c51075008e00d806b001600b410a802309c2061c11c83e904ba2cea035c5e704b205a401c4033858e1f740198333009e124c155832a804b0194012824680cb0064019405b832e2b0a02cc36d064a089a028c041003a008c1fb8aec8097096401c813502d202f43b64039826a2e9a01ac3e517d203a2018cb4705b500be51583008053289c4cf400986660c8a001c00300121de434b802e8007000c01684cb04b202242ed8a4b004a000c01682590a961f6c06980c3087a0fdc616401f98c20d02001c00300161f6a001c0410012000c00f802902661de434b8b71006200d409a804b0012000c014877916e2308c09a808907ee00e4614849e80971e14028869701662dc424d82d7054a266402540518b2e0a642cb872b16e2126c34b80b30e2e0a94025cc11015500e614081db077d00d634b80b31846089c12a834110b100c60998137093600b412c819b0332065c000824b11f6089c21284cd0f461f740348785037620ac6284029805209640ad80090d2e02cc6118779052e1d342f982f307a500a60168bc100121a5c5b88c2301660b94001825905ce00c400e802d0112))) (q (ReplayFast.packedGroup 5 0x30c499814102f6123c5a28019053e0e7c1ce8bde803300fc38f800515de07ec54e40138026009200ac0070002008c00687db018e007c05f80c3049a0d5c00a826d126205ec01f803b091e13f438f80b504da09340168ce5132604cc56b8abc802b0d5c0038001004600343ed80c7003e1f6c126826d126205ec01f848f09fa1c7c05a831b1335004e0bd826d049a00b46728089099a00e401380b105f60ecc10981f908fe2a92006c00100461f6c12688ac800f000400380110006004c504825b00171f6c03b824d1262215c2318060800f002c00386ab0d2e0fdc00180010fb600b4044824d001a0054001803107ee00043ed824d005a3394268838306fe0dd42468941188600640a8804110060b940b484ab06120c141978817075a330c09b881d125a25aa00cc3f700060e0c4a0802d09a209346728b310d12054c1978cc30065005606681ed0e9604dc02080de801700043ed824d005a339400386ab08be1a5c23084550476122c500826501a1001e35086ab00021f6c016824d0d2e02240058215019a01b42dc84cd000e1f6c016824d011207d409b825f00ee33941fb801504ca09c44938019006e089c1528293063900661fb883905fa11dc14b874c802b00744314007800e08e2005c0010fb609340168ce50d2e1aac00a84370032002c00086ab0d2e005400c87db049a01dc0b9803d086e00b41fb80890bee003400d824d00ee05cc21b802d19ca0fdc04486ab04260134236847102fe2fc4123804f03ce1dfc1c18b86803707c449b838306ea250417f8247033e2404464833b0dea1c4a005c00b0036084c026846d02fe2fc40f482468037093403b81730d5600b404483f703e224dc2668021009e006c3a64021805a093404481f5001633941fb824715420a7c5f882950956171c1cd8329073200dc66189d51265006621b80010fb600b404483f7049a000c0948019009a2efc21b83f7005a0224126849f048e0a7c55c8295033e0ca40aa88c904320ddc2688390803309341fb802d011204a400181f103ea0e0c09b8941069a06dc123401580021f6c126802d19ca0064010821710ee02c4367825f022a046400a802d049a02c4266801c802b00540018031005617dc1ba86270b36068c138873b0df2249c5ea85aa802b00043ed802d049a02c426683b907ee0144319804509da0052022c02d0d9e045410b8095010a097c17380210032093467283f7111a166c0538271008a00dc3f14051805a1b3c08a8217012a021412f824d0162008400c8ce507ee17dc1c1813b0b3500f63ed80c70a8e0fbc0c1401b807a006c00c86af08ee1682027c6ab052e1ab44a0404d87ee) (q (ReplayFast.packedGroup 3 0x9b4016824d0b32091c40b8a4b00661b3c09b84cd153a03640ed874c801300043ed800302f609b4209873f049a24c4233898708b6123c0028007158a08e4085800b0012166404a820e8007000c00880010fb600b42b28a13000a289c1048a5100920ac452e82e104da277c003824d03962e8c01880c902c613b44ae881d0f0e167c01a83b716ca011c00f87cb1686005c56f802915e62d041cb8949066a23943ec802f13da012c0078ad1049219a415785c30101003600380010fb6031c386400580021f6c00a800d000a093401681fd1539003600087db000e008c00680c7002a1c341368785005a093449884fd0026) (ReplayFast.packedGroup 2 0x1c00080030fb62b1412688ad04da24c427e850902f60014044848f0e3e002400681b10e220d5c02183f914460e2c0ef886302820a4c21240098002000c39f84130fb60934456848f1262142427e826d02f61c7c002823908c6119c4c380090ef2002c1488189067210940a08a0c8017))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008640800000000004000840000000000001000a0a00000a4a00020000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008640800000000004000840000000000001000a0a00000a4a00020000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008640800000000004000840000000000001000a0a00000a4a00020000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 45, 47, 50, 53, 55, 77, 79, 85, 87, 100, 154, 159, 174, 219, 226, 229, 230, 235, 250] 0x40008640800000000004000840000000000001000a0a00000a4a00020000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j19.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 23 ≠ false
    have hv : Q7.OrbitH7.ext p d 23 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 25 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j17.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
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
    exact (j5.mp hpred)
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j18.mp hpred)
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
