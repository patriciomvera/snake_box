import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1816fb2a8)) (leaf 0x1762bc5582b)) (.fork (leaf 0xde17c2784b) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xf21d439865) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xea1a432825) (leaf 0x12581a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1722644b889) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e22c456831)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1d6394718a3)) (.fork (leaf 0x19224444809) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b232463889)) (.fork (leaf 0x1d61ec3582b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2402803004003004)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17e2bc5588f)) (.fork (leaf 0xe214426811) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1021e42c839) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xe21a433865) (leaf 0x128820))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x13a26c4a81d) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x16e2cc53837)) (.fork (leaf 0x1021842f859) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x14224446889) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1c2344678cd)) (.fork (leaf 0x108a0f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x15a29416825)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 59 6 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 88 [86, 120, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 87 [85, 95, 71] (by decide))⟩,⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2b3)) (leaf 0x1da2b44682d)) (.fork (leaf 0xe21442784d) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1b235c4c859)) (.fork (leaf 0xea1942a835) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1822f45a89d)) (.fork (leaf 0xde1a433827) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e62dc59893)) (.fork (leaf 0xc21742a84d) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15a2744888d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d633c6588b)) (.fork (leaf 0xda1942682d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xb212422809) (leaf 0xde13c1780f)) (.fork (leaf 0x1422744c821) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1622bc568a9)) (.fork (leaf 0xaa14c22815) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021fc3b85f) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x19a324628c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x2023e460881)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1822e45b839)) (.fork (leaf 0x1c619431843) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1aa2d44c895) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ba3544a855)) (.fork (leaf 0x1e61dc39853) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1722d41c835)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(start h 1 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 42 [41, 34, 10] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 49 [50, 33, 113] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1568fc)) (leaf 0x17a2c4568a5)) (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1ea1d439865) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x13e2744d88b) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1762d459833)) (.fork (leaf 0xf21642a819) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ca38c52865)) (.fork (leaf 0x15626c45883) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1d6334658c3)) (.fork (leaf 0xfa1b43584d) (leaf 0x12d82a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x12222408809)) (.fork (leaf 0x14227c4e891) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1de2fc5782f)) (.fork (leaf 0xba1642a853) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1fa3746d89d)) (.fork (leaf 0xf61cc3583b) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023045f8b1)) (.fork (leaf 0xf21a433829) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xe619c32863) (leaf 0xcf597242))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1e61dc3a873) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1622a453889) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 87 [95, 119, 23] (by decide))⟩,⟨(up h 42 [41, 44, 46] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1622bc5388f)) (.fork (leaf 0xe214427811) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x2602c0380400620b816028) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xee1cc33837) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xee19c23827) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x10a13d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x17627c4d81b) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0x1ba1742681d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1da3ac7186b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ba3344684d)) (.fork (leaf 0xde1ac3384f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1622bc48831)) (.fork (leaf 0x1aa1642a845) (leaf 0x11b806))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1be35c6789f)) (.fork (leaf 0x12622c41803) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ca354668c5)) (.fork (leaf 0xf61bc3582b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x5602c)) (.fork (leaf 0x17e2844f897) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x17a2ec5983b)) (.fork (leaf 0xe61ac31823) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x2023c4778d1)) (.fork (leaf 0x16e27c4b893) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1e61cc29833) (leaf 0x10960b414))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xa213c2684b)) (.fork (leaf 0x1762b45588b) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 87 [88, 83, 71] (by decide))⟩,⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(low h 24 [23, 22, 20, 32, 56, 88] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 46 [38, 14, 110] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x184f022aa)) (leaf 0x1d62ec5588b)) (.fork (leaf 0xbe13c2380f) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x620bc15827) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xfa1d439855) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ca1b432825) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1e638c59873)) (.fork (leaf 0x1b22844c889) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xc21642a819) (leaf 0x11d80a))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1e63ac718c3)) (.fork (leaf 0x11e23445883) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b633c668cb)) (.fork (leaf 0xe21b43584d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x11620c05803)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x15e29c4782f)) (.fork (leaf 0xe615429813) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xfa1ec3583b) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1d21a433865) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1422744a88d) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1021842c851) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x12e25449883) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1a233448851)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xee19c1b827)) (.fork (leaf 0x16e2a4538a3) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 60 6 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 19] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 87 [83, 71, 23] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x2bb)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0xe214427849) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x10e1d9)) (.fork (leaf 0xf21dc39837) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xde19c31827) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1b627c4d893) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x16a2cc52835)) (.fork (leaf 0xba1542681d) (leaf 0x11f88e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1d239464869)) (.fork (leaf 0x19a2744680d) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x19a32c4684d)) (.fork (leaf 0xe21bc35867) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd216424809) (leaf 0xea1541a815)) (.fork (leaf 0x15629451883) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1622bc56831)) (.fork (leaf 0xba1642a845) (leaf 0xb5563234))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1be36c6b85f)) (.fork (leaf 0x2022043c871) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d61ec3686b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x85)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1f22e45b839)) (.fork (leaf 0xe619c31843) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ae2644b893) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61ec39853) (leaf 0x107607262))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xba15426845)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(start h 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 90 [89, 82, 26] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 42 [44, 46, 34] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1578fe)) (leaf 0x17a2b45282d)) (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1c23646b859)) (.fork (leaf 0xf21d42a835) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x17a2ec5683d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1762744d893) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1762dc59893)) (.fork (leaf 0x2b03603c0600b21582a018) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3b472865)) (.fork (leaf 0x15a2744688b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b633c658c3)) (.fork (leaf 0xe21b43282d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xa212423809) (leaf 0xba1340e80d)) (.fork (leaf 0x1822844f899) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0x1aa1642a853) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ba3544e85d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c631461883)) (.fork (leaf 0xf21a432829) (leaf 0x1298a2))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ba2f44e895) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1722dc5a899)) (.fork (leaf 0xd619431843) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16a2744a893) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ea3646a895)) (.fork (leaf 0xf61dc39853) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1d22a452889) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(low h 44 [43, 42, 48, 60, 12, 108] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 42 [41, 44, 106] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1de2fc588af)) (.fork (leaf 0xe214426849) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1021e43b859) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1422744d895) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea2d44a835)) (.fork (leaf 0xfe17c2781f) (leaf 0x120890))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1d638c658ab)) (.fork (leaf 0x15e27c4780f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1be33c6384f)) (.fork (leaf 0xfe1bc3384f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1422741081d)) (.fork (leaf 0x15a29451825) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1622b454831)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb956b236))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x2023846e8d1)) (.fork (leaf 0x18624c41803) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ae31c61847)) (.fork (leaf 0xf61ac3184b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x6b056)) (.fork (leaf 0x13e26c4b81f) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1ca19431825) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ee3646b897)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xea1cc2a853)) (.fork (leaf 0x1762bc558a3) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 87 [88, 95, 119] (by decide))⟩,⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 88 [86, 84, 24] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x15587a)) (leaf 0x1d62bc5582b)) (.fork (leaf 0xde13c2580f) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xf21d439835) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1ca1a432845) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1422644a889) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x16e2d4598a3)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1e6394718c3)) (.fork (leaf 0x19226444809) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b232462889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x15e2ac4782f)) (.fork (leaf 0x1a214426811) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfa1ec3986b) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xd219c32849) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x16e29c4b837)) (.fork (leaf 0x1021842e851) (leaf 0x121812))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16228448889) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1a233c66891)) (.fork (leaf 0x1021c437851) (leaf 0x130830))) (.fork (.fork (leaf 0xba14426845) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ca2b452825) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 60 0 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 89 [90, 91, 81] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 87 [85, 71, 23] (by decide))⟩,⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x2b7)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0x1a21442784d) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f23646a899)) (.fork (leaf 0x1ea1d432835) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x17a2d45689d)) (.fork (leaf 0xee1a433827) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1b62744d81b) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e62ec59893)) (.fork (leaf 0xc21742681d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1e23a472869)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d636c6588b)) (.fork (leaf 0xfa1b42682d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xb214424809) (leaf 0xba1540e815)) (.fork (leaf 0x1822844e821) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1622bc56891)) (.fork (leaf 0x1aa1d42a853) (leaf 0xb4561234))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x2022043f879) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ca324628c3)) (.fork (leaf 0x1d61b435863) (leaf 0x12a824))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x20238460881)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1722dc54839)) (.fork (leaf 0xd619c31843) (leaf 0x123896))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1aa2744a815) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1e61ec39863) (leaf 0x106605262))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1762bc568ab) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(start h 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x188f0a2ac)) (leaf 0x17a2c45682d)) (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21d432855) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x17a2ec5689d)) (.fork (leaf 0x390360680ca18822024) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b627c4e89b) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e62d459893)) (.fork (leaf 0x1b21642a819) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1d2394628a5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b63346588b)) (.fork (leaf 0xda1ac2682d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x15222414809)) (.fork (leaf 0x1c22844f89d) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0xea1642a853) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021f43d86d) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x240280300400420780e010) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1d21c434865) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x10ea1b)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1822e45b8b5)) (.fork (leaf 0xce19431823) (leaf 0x122894))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x16a2644a893) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1ba3646a855)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1622bc1882f)) (.fork (leaf 0x1d22a453889) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 61 7 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 8, 32, 48, 80] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1622bc5382f)) (.fork (leaf 0x1a214427811) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x107131) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfe1dc33837) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1822fc5b8af)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ea2f45a835)) (.fork (leaf 0x10315d) (leaf 0xc8589310))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1de3ac718cb)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfe1bc3584f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1822c4568a9)) (.fork (leaf 0x1aa1d42a845) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1be35c4f85f)) (.fork (leaf 0x18622c41803) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d61bc3584b) (leaf 0x12b826))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x5d03a)) (.fork (leaf 0x1be2fc5089f) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x17e2ec598ab)) (.fork (leaf 0xea1b432863) (leaf 0x124898))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1be3646b897)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xde1ac2784b)) (.fork (leaf 0x1762b45582b) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 87 [88, 83, 23] (by decide))⟩,⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 90 [94, 122, 26] (by decide))⟩,⟨(bitC h 45 0 1 (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x185703604)) (leaf 0x17a2c4568ab)) (.fork (leaf 0xde17c2780f) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xea1cc32855) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1ca19422825) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1762d459893)) (.fork (leaf 0xf21642a849) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1e63ac71863)) (.fork (leaf 0x19623445883) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x19e3346588b)) (.fork (leaf 0xda1ac3284d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xce12423843) (leaf 0x14620c11803)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1de2fc5788f)) (.fork (leaf 0x103153) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfe1ec3983b) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xe21a433829) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xce595242))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1e23b4758e5)) (.fork (leaf 0x16625c49883) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x10e1d1)) (.fork (leaf 0xee1d439853) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 60 7 (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩,⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 87 [95, 71, 119] (by decide))⟩,⟨(bitC h 40 0 1 (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x2bf)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0xc214427811) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1be3746d89b)) (.fork (leaf 0xfe1dc39867) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1fa2f45689d)) (.fork (leaf 0xce18c23827) (leaf 0x12789e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1ea2d459835)) (.fork (leaf 0xfa1742a81d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1de3b4758cb)) (.fork (leaf 0x15e27c4888f) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x19a3144684d)) (.fork (leaf 0xe21bc3384f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x13e25c0f817)) (.fork (leaf 0x1c629c51883) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1822c457831)) (.fork (leaf 0x1aa1742c855) (leaf 0xb6565234))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1be36c6789f)) (.fork (leaf 0x20220438861) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d61b43582b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xc611421803) (leaf 0x87)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1f22e45a839)) (.fork (leaf 0x1c61cc33863) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e61cc31853) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xea1942a845)) (.fork (leaf 0x1762b4558a3) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(start h 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 90 [89, 122, 26] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x18c7112ae)) (leaf 0x17a2b44682d)) (.fork (leaf 0xa213c26849) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1b235c64859)) (.fork (leaf 0xfa1d432835) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x17a2ec4e83d)) (.fork (leaf 0xde1a433863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1762744d88b) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1762dc59833)) (.fork (leaf 0x109159) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1da39462865)) (.fork (leaf 0x13a2344580d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d636c678cb)) (.fork (leaf 0x1da1c43684d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd212423809) (leaf 0xda1341680d)) (.fork (leaf 0x1822844f891) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x1aa1742a853) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1021fc3d86f) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1c632c61883)) (.fork (leaf 0x1d21a432849) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1722dc5a839)) (.fork (leaf 0xe619431843) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1aa2d44a893) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1ea3746a895)) (.fork (leaf 0xee1cc31853) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xee1cc1b833)) (.fork (leaf 0x1d22c454889) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 62 7 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 94 [93, 78, 30] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 89 [91, 93, 25] (by decide))⟩,⟨(bitC h 43 0 4 (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 42 [41, 46, 106] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1de2c45788f)) (.fork (leaf 0xc214426811) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021e434859) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1422744d81d) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x17e2dc59897)) (.fork (leaf 0x10aa13) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1d638c5586b)) (.fork (leaf 0x14224447889) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1be33c4784f)) (.fork (leaf 0x1de1bc3384f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x7a0d416825)) (.fork (leaf 0x16a2b4548a5) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1822c456831)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e63ac728e3)) (.fork (leaf 0x13224444809) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x10d1c7)) (.fork (leaf 0xf61ac2582b) (leaf 0xf15db256))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2102202402803004)) (.fork (leaf 0x17e27c4d81f) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xda1a432825) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x13225c4a889) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1be35c63897)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xd219c32863)) (.fork (leaf 0x1762bc5588b) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 87 [88, 71, 119] (by decide))⟩,⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 91 [89, 95, 75] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 88 [86, 96, 24] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x181efc2a8)) (leaf 0x1d62bc5588b)) (.fork (leaf 0x19e17c2784b) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xf21d439855) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xd219422825) (leaf 0x12589a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1b22644b889) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1d639471863)) (.fork (leaf 0x15226444809) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1d232463889)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12c828))) (.fork (.fork (leaf 0xca13424845) (leaf 0x640a813024043084)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1de2bc5588f)) (.fork (leaf 0x1a21c42884d) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1c23746d89d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x17e2ec5783f)) (.fork (leaf 0xf21a433865) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x13a26c4681d) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x16e2cc4b837)) (.fork (leaf 0x1021842e859) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16224446889) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e2344678cd)) (.fork (leaf 0x1021c43786d) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xea1941a825)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 59 7 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 89 [90, 91, 93] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 87 [85, 71, 119] (by decide))⟩,⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2b5)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0xa213c26811) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1c23646a899)) (.fork (leaf 0x1ea1d432855) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1822f45689d)) (.fork (leaf 0xee1a433847) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1762744d81b) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e62ec598a3)) (.fork (leaf 0xc21742a81d) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1e23a4728c9)) (.fork (leaf 0x19a2b44888d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1d636c658c3)) (.fork (leaf 0x1da1b43284d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x7a0d40e815)) (.fork (leaf 0x14227448821) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1822c4578ad)) (.fork (leaf 0x1aa15429845) (leaf 0x11a804))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1aa324628c3)) (.fork (leaf 0xda1ac3182b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x2023c460881)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xe61ac33863) (leaf 0x123816))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1da394668ad)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ea3544a855)) (.fork (leaf 0xf61cc31853) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1722dc1c837)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(start h 2 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1887092ac)) (leaf 0x1da2f4588ad)) (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23646b8d5)) (.fork (leaf 0xea1cc2a835) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x17627c4e89b) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1b21e42c855) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1962ac45883) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1d636c668cb)) (.fork (leaf 0xfa1b43582d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1322240c809)) (.fork (leaf 0x1822844f89d) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1de2bc4782f)) (.fork (leaf 0xb215429845) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x104a07) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x2023045f8a1)) (.fork (leaf 0xe21a432829) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17a2844e81d) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xce19431843) (leaf 0x122814))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x13a2644a893) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1ba3646a895)) (.fork (leaf 0xf61d439853) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1622b41882d)) (.fork (leaf 0x1722a453889) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 61 6 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1de2c4578a7)) (.fork (leaf 0x1a21c42884f) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x2602c02003105c0b014010) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1ee1dc39837) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1822fc5d8af)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ea2e45a895)) (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1da3ac6586b)) (.fork (leaf 0x15e27c4788b) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1da3344684d)) (.fork (leaf 0xde1ac3382f) (leaf 0x12f82e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e22c457831)) (.fork (leaf 0x1aa1d42c855) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x14622c41803) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ae324638c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x5b036)) (.fork (leaf 0x1be2844f88f) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xd219431825) (leaf 0x124818))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xda1ac2684b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 87 [88, 83, 119] (by decide))⟩,⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(low h 24 [23, 22, 20, 32, 8, 88] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 90 [92, 74, 122] (by decide))⟩,⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1857032aa)) (leaf 0x1d62ec5582b)) (.fork (leaf 0x19e17c27847) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xfa1d439835) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1ca1d432845) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b22e44c889) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1762d4598a3)) (.fork (leaf 0x1b21842c855) (leaf 0x11d88a))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1e63ac718a3)) (.fork (leaf 0x13623445883) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1d633c668cb)) (.fork (leaf 0xfa1b435865) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x12620c09803)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1de2bc5382f)) (.fork (leaf 0x2a43483905a0ac15029842) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfe1ec3986b) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x17e2dc5783f)) (.fork (leaf 0xe21a433849) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1ba2844e895) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x10218428821) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x104139) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x13625449883) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3a0380688ce19832048050)) (.fork (leaf 0xf61dc3a873) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x620bc1682b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 60 7 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 87] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 87 [83, 119, 23] (by decide))⟩,⟨(low h 41 [42, 43, 45, 33, 57, 105] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 104 [103, 102, 100, 112, 72, 40] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x2bd)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0x1a214427849) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1be3746d8cb)) (.fork (leaf 0xf21dc33837) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x17a2d44e83d)) (.fork (leaf 0xee19c31847) (leaf 0x12781e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x17627c4d88b) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x16a2cc4a835)) (.fork (leaf 0x1ba1742a84d) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1d239454869)) (.fork (leaf 0x15e2444788b) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1da3346284d)) (.fork (leaf 0xe21bc3584f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16629451883) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1622bc54831)) (.fork (leaf 0xba1642a815) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x2022043c861) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d61b43584b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xa611421803) (leaf 0x7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1822e45a839)) (.fork (leaf 0xe619c31823) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x16e27c4c897) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e61ec39833) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xda19426845)) (.fork (leaf 0x15e2b45582b) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(start h 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x18bf102ae)) (leaf 0x15a2944682d)) (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfa1d432855) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1b62744d893) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x108159) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1da394628a5)) (.fork (leaf 0x19a2744688b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d633c658c3)) (.fork (leaf 0xe21b42682d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x13a2340e80d)) (.fork (leaf 0x1c22844f899) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0xba15429815) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fa3746689d)) (.fork (leaf 0x1021fc3d877) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x19631c61883)) (.fork (leaf 0x1d21e434865) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2023fc778bf)) (.fork (leaf 0x17a2744a81d) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xd619431823) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1aa2744a893) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ea3646a855)) (.fork (leaf 0x1e61ec3b873) (leaf 0x131832))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1722c454889) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 62 6 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(bitC h 43 0 3 (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 42 [41, 46, 10] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17e2c45782f)) (.fork (leaf 0x1a214426849) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1021e43a839) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f23dc798b7)) (.fork (leaf 0x17a2844e89b) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1be17c2781f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1d638c6586b)) (.fork (leaf 0x12223c46889) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1de33c6384f)) (.fork (leaf 0xde19c2782f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x14227c1081f)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1822c456891)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x18628c41803) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0x1d61ec35863) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x79072)) (.fork (leaf 0x13e26c4781f) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1762cc4d83b)) (.fork (leaf 0xea1b434865) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x20238440861)) (.fork (leaf 0x1d62bc558a3) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 87 [88, 95, 23] (by decide))⟩,⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 88 [86, 96, 72] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1558fa)) (leaf 0x1d62ec558a3)) (.fork (leaf 0x19e1bc2784b) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xfa1d439865) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1ca1a432825) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1b22644a889) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x16e2d459893)) (.fork (leaf 0xc21642a849) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1e6394718a3)) (.fork (leaf 0x1922a444809) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x19e334658c3)) (.fork (leaf 0xe21b435865) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xca15426845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17e2bc5382f)) (.fork (leaf 0xe615429843) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfa1ec3983b) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x17e2dc5789f)) (.fork (leaf 0xd219c32829) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17a2744d81d) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1021842e821) (leaf 0x121892))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1a22c448889) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1a233464851)) (.fork (leaf 0x1021c434851) (leaf 0x1308b0))) (.fork (.fork (leaf 0xda14426845) (leaf 0xde19c17827)) (.fork (leaf 0x15e2a4538a3) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 60 1 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 87 [83, 95, 23] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x2b9)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0xc214427849) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x820c416811) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0xf21dc39867) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xd219c23827) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17627c4d893) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x17a2d459835)) (.fork (leaf 0xfa1742a84d) (leaf 0x11f80e))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1f23a472869)) (.fork (leaf 0x15a2744680d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1d636c6584b)) (.fork (leaf 0x1da1b42682d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd214424809) (leaf 0x13a2540e815)) (.fork (leaf 0x1c22844e821) (leaf 0x1646c1298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e22c4578ad)) (.fork (leaf 0x1aa15429815) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1be36c6b89f)) (.fork (leaf 0x2022043e879) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1aa334628c3)) (.fork (leaf 0xf61b43582b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x10210418821) (leaf 0x5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1722dc4c839)) (.fork (leaf 0xd619c31823) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1e23bc758cf)) (.fork (leaf 0x16e2644b893) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf61cc29833) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x20230440841)) (.fork (leaf 0x15e2b45588b) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(start h 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 90 [89, 94, 26] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x15787e)) (leaf 0x1da2c45688d)) (.fork (leaf 0x3383705009e1282300e) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1b235c6a859)) (.fork (leaf 0xf21d432835) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12681c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x13e2744d81b) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1762dc598a3)) (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x19a2444688b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1d63346588b)) (.fork (leaf 0xe21b43284d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x19222424809)) (.fork (leaf 0x14227c4e821) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0xb215429815) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021f43d83d) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x19631461883)) (.fork (leaf 0xf21a432849) (leaf 0x129822))) (.fork (.fork (leaf 0x10a13f) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1ba2744a88d) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xe61ac32863) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1aa2644a893) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1e61d439853) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x720dc1a833)) (.fork (leaf 0x1622a452889) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 42 [41, 44, 10] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x17e2c45788f)) (.fork (leaf 0xc214426849) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1ee1dc33837) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1822fc5789f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ea3545a875)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ea2d452835)) (.fork (leaf 0xc217c2781f) (leaf 0x120810))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1de3ac6586b)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x19e32c6384f)) (.fork (leaf 0xde1ac2782f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1e22c4568a9)) (.fork (leaf 0x1aa15422815) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2023846f8dd)) (.fork (leaf 0x14624c41803) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d61bc3582b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x6a054)) (.fork (leaf 0x13e26c4b88f) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x17e2ec5989b)) (.fork (leaf 0xda19431825) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1d62b45588b) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 87 [88, 95, 71] (by decide))⟩,⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x15687c)) (leaf 0x17a2b45582d)) (.fork (leaf 0x19e1bc2780f) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c23646b8d5)) (.fork (leaf 0xea1cc32835) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1822f45d89d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13e2744d893) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1b21642a849) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1da39471865)) (.fork (leaf 0x19623c45883) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1b6334658c3)) (.fork (leaf 0xda1ac3282d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x18620c21803)) (.fork (leaf 0x14227c4e899) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17e2bc4782f)) (.fork (leaf 0x108153) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfe1ec3583b) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xf21a433849) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1422744681d) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xd619c32863) (leaf 0xced96242))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x16626c49883) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xee1d439833) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x16e2bc53827) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 87 [95, 71, 23] (by decide))⟩,⟨(bitC h 40 0 3 (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x63e)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0x1a21842884f) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1be36c6589b)) (.fork (leaf 0xfe1dc39837) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x17a2b44e83d)) (.fork (leaf 0xee1bc33827) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xfa1742681d) (leaf 0xc758723e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1da3ac718cb)) (.fork (leaf 0x19e27c4888f) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1da3746684d)) (.fork (leaf 0xe21bc3382f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x4207c0e81b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1e22c457891)) (.fork (leaf 0xb215422815) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x20220430841) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ca354648c5)) (.fork (leaf 0x1d61bc35863) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x4f01e)) (.fork (leaf 0x14227c4d897) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x17e2f45d83b)) (.fork (leaf 0xe61ac31843) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61cc31833) (leaf 0x10960b264))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xde19c27847)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(finish h)⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x18ff1862e)) (leaf 0x1da2f45682d)) (.fork (leaf 0xc21442784d) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f23646b859)) (.fork (leaf 0xfa1d42a835) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1822f45a8ad)) (.fork (leaf 0xee1bc34867) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1b62744d88b) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1e62dc598a3)) (.fork (leaf 0x10c159) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea39452865)) (.fork (leaf 0x19a2b44688b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b633c6588b)) (.fork (leaf 0xfa1b43284d) (leaf 0x12e82c))) (.fork (.fork (leaf 0xa212422809) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1c22844f891) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0xea15429845) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1021fc3d85f) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d21a432829) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x2023fc60881)) (.fork (leaf 0x1ba2744681d) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1822e45b8a9)) (.fork (leaf 0xe619431823) (leaf 0xd259d338))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1aa2744c895) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ea3746a855)) (.fork (leaf 0xee1cc29833) (leaf 0x105603262))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xf61cc1d833)) (.fork (leaf 0x1d22e454889) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 63 7 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(bitC h 43 0 5 (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 42 [41, 34, 58] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1de2c45782f)) (.fork (leaf 0x1a21842884d) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1021e434839) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f23dc6b877)) (.fork (leaf 0x1ba2744d895) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x17e2dc59837)) (.fork (leaf 0x1021842f85d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1d632c5586b)) (.fork (leaf 0x1a224447889) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1de1bc3382f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xda19416825)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1622b448831)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1d6394718c3)) (.fork (leaf 0x15224444809) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x19231c62889)) (.fork (leaf 0x1d61ec3584b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xca15422843) (leaf 0x610a212422843084)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1ca1b434865) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1422644b889) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x133836))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xda1ac32863)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 87 [88, 119, 23] (by decide))⟩,⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 123 [124, 107, 59] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 88 [86, 72, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xad61da82b4833f28040cf8a0685bf2dcc5a188c685bb073c44987b50f5d0b560c6853285a72dec44982cf964e2c32166c4e30c6217ca165ca5d14ca2e1a164c63316922dca15bca11056d0b1e5238a3f170d06860d089e9056f28540dd42b5876606d2159cb730c62029c14a42b1826604d40dc428f97c222ea146cb73053e2f2414d428b814e2dcc5a18b7883432ddc4f281a113d10a26224844703690a1625d8a368503107421181b884ff407c8174203840639e213ec2031ced09be1018e7484db080c7394265840639c20f0c1e11b1d098e0f08d8c84c307846c5425f83c2362212ec1e11b0d078e0f18d8084a7078c6bf424783c635f211ac1e31af508ce0f18d7883cf079c6b1423183ce3582117c1e71abd08b60f38d5c8457079c6ad42298016354a113c1f719f908960fb8cfa844707dc67c421983ee33da10bc1e919b507be0f78cca842b07bc66441f183e232f20fdc1f11975079665681fb03ca327a109c1fb193502b65b580ac842328cc6278a36841f298c518420b90be305c42e420990c21ef44154207838e1b74368420582522dba101ce6d000239ba100cb6f024a00e409541ff95122a2c0db41f996e220b441589b30d4e0f7a024c3e100920fa20f9cb711056303c41441ed99a6335404dc6e501362dda0f5c6f916f1079e6ab81cf1ab1078e6ba8d77031f1f3c0c78b7283c3360c0e98d8483bb350c6a08bb91a2d041e69581071a59002e0058d3d1a5634b40ef800b03ea07dc69e81dd19da33f4687800b03ee07a469e81dd1a7e348c6928d171a1633ec0ff8cea83bf34045db8d0283bb34b46958ce3175a3392005c20103c207dc67f81f519e207cc67081ef19a207b40ef81e303ce07ac0ee800b205a40ac630400b801631ba0eec1dd18f907ae0f58c8683cf079c64a41e383c632920efc1df196907b60f68cc283c307dc0fa81e903de07c46898d151a02340c67e8ced19de338c6728cdd199632f40fc81e503c2327464f8c99191a05ac64541f9995a329c654810f03f108060fb81f503d2349c6948d1703fa343c67e8cef03ff336c6698ba719a907f668b8d011766340a0fdc1fb191206f464541fb83c232320fcc77716dd07de67981d119e907d60f481f319bd07a60fa81f703d207940f08caf196232a464e8c9f193232340b28c8a83ef07c465f41f583de33320f9c1f303e207b466041f383de333a0f8ccb7000632e20f7ccc5038e331a0f6c1df03d232ca0efc1e303be328a0f1c1e703c6324a0f3c1eb03ce32120f5c1eb03da40ac8148c5e83db002c63641eb83ba31ea0f4c1df03ca32820efc1e303be32420f1c1e703c6320a0f3c1e703d240a48138c5c83d3002c63541e783ba31e20f2c1df03c2323a0efc1e303be32020f1c1e303ca409c8128c5a83cb002c63441e383ba31da0f0c1df18fe07840f190232042315a0f1c00b18c907860ee8c7283bf077c0f09025204631620f0c00b18cd077e63a81dd96d631c2005cb6718c500260048c0d0015076e0048c0b001507660048c090015075e0048c07001507560048bfb0015001e0048be7001500160028b97000d074e0028b95000d07460028b93000d000e0028b91000d00060008b8f0005073e0008b8d0005071e0008b8b000506f60008b89000506ee5b68b69170506e65b58b67170106de5b48b6d16fd06d65b38b6b16f906ce0058b65001106c60058b63001106be0058b61001106b60058b5f001106ae5ad800a834f2d3c00541a595e6002a0d1ca77001506864c28006833f2604003419d92b2000a0cdc951001506663eb8006832f1c2c00341958e12001a0c9c705000d0646380800682f71bfc00341778d9a000a0b9c6c3000d05c635e800682db1a3c001416b8d16000a0b2c6890005058600386870009057e00386850009057600386830009056e003868100090566003867f0009055e003867d00090556001867b0001054e00186790001054600186770001053e0018675000105360018673000105260018671000104fe004866f001504f632f80088277196c00441318caa002208ec6410011046e31f80088233170c004411589960022089c4c10011042e1d4800482130e9c0024105874a001207bc3a3000903ce1d0800481e30e7c00240ef873a0012075c39b000903861cc800481bf0e5c00240dd86ea000206dc373000103561b78000818b0dac00040c386ce0022060c365001102fe1b18008817b0d7400440bb834e001205cc1a5000902de0d08004816b067c00240b3833a0012057c19b000902ae0cc800481470654002409f82be000204ec15b000102160ac800081030314002407f8186001203ec0c1000901ee05f800480f302f4002407781760012039c0b9000901c605b800480df02d4002406d81660012035c07f000101a603e800080cf01ec000406580f20002031c07300090186038800480a301bc002404980da0012022c06b0009010e0348004807f019c002403d80ca001201cc063000900ce0308004806300cc000402f80620002016c02f000100ae0168000805300ac0004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x3474682821909f207b410a81fb0aa6084c64b8b9b1931077e68b8d1b03be07c2067cd01019e340a308c2370c130d0418346019c86120472045f99e5e0f6c79845ef91fe30dc48145df922a10a22e8ca490e4208421dcc3b7077206d22e7ca31189628da2e6cdc510d2371a26dc4db0369172e004864f0cc504ae0958b6e8b8f01840dc45538aa632aa111c2231a690d161a28ff28b8b0d147f845c3844634da0f6c1ed19ad13e627c8ce68b833f342de8fce8b6b09dc5e1827a8b5b16e42d68b848b5705d405d82788b533b742128ede8b4f385446e8e168b4b3cbc50b8f308b431dfc093459d814e166e5bc8a6716dd100e5278403146626540db40f187c203c41f14599800a06e22cace53128639422c9ce231c4a385470b8e0917c638022c7c8c716e5161e5a283910a7915ee49f88fc8af31cbc47e4573831a14ea2b7c3e917320f922b5c38708f5158e1c38b768abf2dcc14e82950a7601c4235455d8316156e49c8b728ab32c8458d8b868aaf2c9c5958b77070e14422aac3870c421442247ca13141e2e1a16fc3830a8a1452114c3870c1a1442112cb7305460a7210bcb730dee0b7a0fec7ef0fee06da0fbc25b04b206d20fac6f70f0107a60bc843e83cf123c50b8b7683c7201c40481b683c3135c2c68510820f06f434a410390061fec0db400b8aaa155c0f081e303de35cc0f38225042e002c0f481f503ee354c6a08d551a0207f40818d031a861ce466a410399b633bc0838d031a02350c6a08ce319ca040c3b78b6e820f33f46758cfb1a22348c0838d38842f085c685822903ba347a112c22903ba08946918d3b001635522abc5211b3915566d78d9e846314846cd41ef846215541118d3b03de089469245559aa2088c69a8d2b1a5a353c6a18bbb1a81088e0f78d211a3e07f40f8c1e51a0d07be0f282171a19079611185550aae07bc0f8855303c9155e0f68cd88aab13e467445538aa62dbc65486b9194d154e653805f1951154672f80071cc1153e74c80051d35153675389a71d510fce7b083f31ebd152e7e185a31f890d161a28fef0c223fb21a2c34516f514a680781db2021089e80b80092031089610b8d11044e13e40fa8cec842f089429481ed042d14a627c8cea8a4336444058d928a3f3a341ca8e8a8a3b0a9c13b851b812a29245bb4295852a2dca281c1b7133228c227dc4cf05c113e667180a919c913de6a08d430f461e840dd44f58d4220b2279cadb158513be5638c511585139e7d185551f49138638886990d29132e36d86d0888b063c05488c5052910ee222843b037113265b98185089d131e5858b7a853f0a7c5b944c580da01c413a44c3810201ec13a44c1958630e456444bf8bf22dea25ecb6f0e5e24fc3c044b5850206e4259c0530615128e53f8a81036d12764138b7089370164208449796de1e140bd84938f2206ea248c239047606d2245c3e9009214642888109016e06e2240c91916e111de2c48591170911d648a8b7088e70ac40dc8041020111c60c5829488df08ec041446d89a6144c235c5450a8e06e2234c0d101a606d2233c4f109de06d2232c41708362e7c1b68b6e8237001408e811b075511865bb89e9188e27aa0bdcb6f0f0a05ec3c0445f85020f8a22ac9e516ed114e30684d70bfd113e152829c889b0a5414d80ab08970a9c0dc444395aa2644561443f84ea2e8c13c443596e617c42f08294885b1e943d38b8688571b6c3b244298fda228c47f437186e22452213c6510e4224543f28943120110264c781b68807263c51943d3922a0f4a1fec71514790fde38d8a32868b3fb47f7834516522dda1fac8e311be2e1a1f9ca6916f10fb648a88fe87b7288450e81ba87ab26445448ac287a71f94389893f12010f3e310847a879b28145bc43c99b9637821e1ce150556385a096c12d16dd0efe4f68b768633135c18c43bd8da60c5a1d9c55b17090ea65b78347025d0e9e3db87ae874b2dc441e8843104d0e8e7eb81d71fb10e865b78341025d0e7e4c48a38873b0d3c097439b825e2dba0f5c94712960812094cb6f175604a2054c0a903d62dba1ccceff1e290e5e7b581d51ed90dbe7fc836e87272dbc1a38128871b2fe42fd437991a22dca1bac4d70be90dce2db841486e3194438987e5061d0cf619e900286df0cf4800436d94ea2de21b5c4d106bd0da61b4878686cb1cfc3a5836506d330543c4419996e2209c0cc882486cf1fcc56343658e7e1d2c3c343638b62105a1b0c70f0da10d7e5bd863106310d763908a3686b72bbc562435796e221843d8882c86ab1f94499886310b90d464318867170d0d367d185491f490d265b888371082209a1a2cfed0c463fba19ecffd03b23ffa19cc8a5114606da19acb6f0e8a1d443c3433196f2219c430831d033e06ea197c8a1113e06da196c7e9122a24fc3898900864f1fcc56343258e361d92191c8551862215a0cac19503750c7e5b888251862208a18ecb3916822e1a18ccb7b047a0c6217dc91505f506860d08b768633183c2fd431791421c6c368431594c628ea187c93f12010c3656e87e915de262c562430b88322fbc20a430593262b12181c89b16f50c060ec8642815302a45b986fb16f10bfe5b889150fe60bb217ec5f716f50bee52787210ec902b65b98b790df602b2176cb710d4a2b7441242e387620eb40da42e18a22146405b85450371) (ReplayFast.packedGroup 6 0x7145b887f507d91cfe4a1833f12051cf630986230c31136e3f98ad71595136626c84da8e772dec309824b097d1ce65bb8613011e11ea399c8ff12120944398c93b16e51c5e12b825503691c3e1bf865e8e1b13ac27481b48e17025c23d47098c1a17fa383cb7b164629f430c4705807607242e447038e4e170a380ca85150e06da37fca8512ee196237ec9a514611bee52584ab16ed1be63f2891112091bae0c585328dcf3e147cc426d9ef63d5c13646939e663d12348cf091e491a3e7848f1e8d1b3b8c77b468b9d723b322a8ceb91da515362a8854c8d13386c71846879c3638da342c3611c091a0e6f78e048d0337bc705425d84ba37822cacda51b79153e6d28db68a9714a43498f348a53147c3488f208a3f147c3478f0a8a3f09943468ef884cb08d42ca8ee4846b08542a78ece842b147c10a823504ca3a0a28fc51f1d75085629082150d163922290c3bd0d1238ca1dec3a30d0e38721d1c3610d0a381a1b0c3610d0637c2198c86310ca0cc21b0c25d0d02378a12ec22b0a423732115c22b04ba36e2115c2330456369a01ac00f001a06f402c82e300690d6636c81c7112a1bcc1b04263838e1b9c1de40b186b202c20f2c1e504c507ee0f28d3103f6152c6a4423383ca08cc2948d32868b0e8c1a2469b87461a6a34ac6950d351b967d08fb28dc33e7c7d946d79f423ec236acf9f1f611b467c08f908d9f3e047c746cd9e9e09f2365cf2d1e811b267958f408d8f3cb479f46c59e563cfa361ceff1e2d1b0676c8eee8d7f3b6c77746bd9db63bc235dc2611d89080e71e82028d5f38fc10146ab9c26389a354ce111c4d1a8e7098e288d3f37a46fd400b80163762131cd310465079613181e51a11098e6828d1c844f401c1134253a00a089a118d0072015084e802900a819f033c6e0400b819e002c6e141ef842636a2067c69f0462098c12980cf03de35c234fc2131b591a761098daa844f4024113433d9ff60cf21a2cfeb06891a6e7f483448b8b3f9c2e246979fca17121d1cfc107451a567df83a28aa73ef42a944f99f76154a1f9cfb709f109f67ae827c84df3d6c13743979eb20e5c1f98f64872f0e5c7b846939e3a1a46783868f9dea1a3677085959d96153e28f8eb684c33a24130425f9d0e097a123ce85048d153674082348a3f09942a6854f1cfe147c747454f8a9e3a722a6c54d1d55080e7278202845b393411642199c9608622a8ce470429099634582650aa239142ca8e548aa31544731468b9c5e1a2670c86879c061a166f686839bbe1a066e485219b6a09761158da28467351c0fd422b8a96148412e82331ad2351411545218a4236522a5cd2f0a53341468c41ed993207b213fcc9703d9089e13f82270a524052113c227203909fe13f854b0a52404a2a5c22720350e8e1d18fd50a963f2a1d1c3a31fbd154e2a98fd30a963f222a9c3a31fb913e627c8fd10a963f1a27cc3a31fb509f613e83f31ed109f61cb8f7484df09bc1f98f6684df0e5c7b9426d84da0fcc7b1426d872e3dba130c26104da147c74b426d8a9e3a92130c54d1d65097e12f82610a3e3a52130c54f1d45097e2a68eb0848f091c12f851f1d25097e2a78ea0848f15347574235846a091c28f8e90848f153c74f42358a9a3ab2101c203046a165472e42358aa239aa116c27d045a165472d422d8aa239a210cc26f0432165472c42198aa2399a10ac26d042a165472b42158aa23992109c21304c2033c6b68246842714846cc41fb83f6097c11a822d1ad507ee2908d9683db086427c81ed042a07ec109855289773d547a984bb1ea612ac7aa44bb94962dda1b6c36d09762dba237c60f0c4a2c3a226c44d16e5061e0e380a708dd058e0e781c1030e058a258c4a916ee12c44f44083838e022c041467f927e15e22b1cb2516562c9c2b185188cfb16f456344f596e2219427a467b838e032405380828aaf2dc456b87c51055138659285568997071c265444f837a13821d3c1cf074d06065b98181089d0dde000837d09a60dda33cc1cf037e06240b1400980122d72215c719085519de0e383608bfb2d0c5a282d516e50c5e0e3831686cb0d945b7420984122dc2166c2cd16f5081e39a888d040d04be5b78051007a04ba2fbcb7b0bfa2f7c2fb4129825204b20cfc19f16f1031e0e880c68bf717ec5bd45f38be62dea33ac5fd16f519ce4678b728ce3232c5b9466f919a2dca336c8c916e5001e00389548cd720b45b8447b88f62dda32cc00112bd07660ec8b5283b7076c32c466983a21c32333c9eb16ed19965048b788cc7282c5bc466193ce2dda32fc00106ed19764f48b76899b073c0b1447988f22dda23ec47d16ed11fe23f8b768907120c5bb41d583aa133232dc1c7010517260de8034875700141d541a983a606a20ebc1d70b9101d600180748caf073c3d7429985322dca14dc29b16e50a5e14b8b72853b0a745b9465590522dc2329c82316e1193e4158b708c8720945b8464183b62d6231fca0716f118f65008b788c7700245ae463996162dea319cb1316f5187e5878b7a8c332c345bd4127824e2dba092c12516dd17d62fa8b7a8c2b1e1c5b745c3838e1b42117c78b16dd088e3c08b6e83e31e145b741df8012198a067c22f019e352c0ee8d411a8635343cb8d2d1a62346c0f88d010e46340a067c5c3044634b469581df044634ac2e180cf03e2))) (q (ReplayFast.packedGroup 6 0x1aec36083990d8a12ec2e68dd31bce37dc7068e231c7208b412f8ec11daa3bac77e8f111e4e3cec7a5826f11a21b4436a81fb079237943418df50d1238242a68e1f0d1638d434682190d1e091c3498ebd04da15447738efb1e1a1a4479b8f47072e23547c68f891f363e5c7d68fa909f20fcc1a285c5067a21724abc89b16e61604465495596e224542f7495380a604a24a8c9110ee223fa4a6ca370422119248ec4cd1196157448e445f875e117a4a5c16f04e5122e1c3848a8a07083c531899f0a051d56542875491af235c482889b05332dcc14e8bab0531251602e8b6e927b1c8449bca4f146524c60b785109217242c1f14755931e1d52495c9790a6524a625488ea924328c437e89a30671247e4a1834f123b229c3ba49198fca0c3a485c0410371241e3978b6e85f71a9417d48f3968623ca47dc9390df123ce4658b7291df08140378124906318dc30f478f8d3a033c6ea8dd310621652249c78f092523ae1c3858d07c123a65278a34816b09cc05a827691cf0e041f448e3826e04e45c2416782ce05fe0bf84cc91c3042c0dc48df96e21f0c56b864291bb24fc3bc437596f618341ba48db8b1a155239dcf930daa1a5419e8f9b1f5a13e434b836f108d19d65bd867509e21cec233467596f6184c2fd867504920a2239dc2890e752366307881c91af250c49c829c90930f7c5f983e69087184c23d46618df60db451d430f8e5e0c3a1dfcb77077e19823e7c7210bdd1e7e13f88428b8317043e746cd8b821e7a25dc4bb0d9909b642484bb04d90fce2e083f2872f12ec1cb469d84fe1a722a6c7ad0a99085613f87ad03da085476942478f5a091a1dec27f03da0ef471b425f8f5a097a35dc7ad0d7507be13f81ee819f09fc067451f83da1eb413f851f1e3d08d613f87ad03da08d2342c27f03da1a121d1c27f03da0e8a294c1ed0f5a09fc294426583da09fc3d682651ded148613f81ed0a41097613f81ed04b908ae13f81ed045508ce13f81ed0465077613f81ed03b90d8613f81ed06c2382a34fc00b0d3d1a562e08694868b17041a2469b8b821a6a2a9c5c10aa513e62e084f88da3212436846cf90921b3a137c4bb04dd09f625d8f5104f923564248f7c91a321247bf48cf8e321c740db48cd8e321c740ff48cb83161332394c7291461232648988ba918f06e423583850a2506fe0df81c3036923160dc846b0706144a461c18d05391c463888803020d23060e581cd036922de1e18e22892f2dbc0ad86ad092d13d65b884f50d42219445b45838b063ed245fc059036922f643a81d5170922ee49f87ff121122e65b8866b116f30b424e48b580761d62459ce15058a385a331c3950cc522be211804107cd22b65bb80970c4211e2455cb7b11362d0c31c48a791362dca440cd430f2e350243fcb710d3221f6492864290f707b413f822b0b9a0f2243cca490e3e28ca43bc3e310eb107c2108b8490e7298c51e4871854e0a9425a845585020e3c20d4099812e026422a486f948a28ca436c5a91dd521ae42484bb1f063b2475f8ed11dda3bf47888f271e763d2c1378f7f1f161b947c38f7d072e3d1c79b8f231e1a3bec2d48ee68dcb17047ce88190dca1a6c27c885f867a1a5c42ec36f108d215e3078245087d212e3368c3b0b1d002e13f8d9f1086002a424cf7709da3de213fcd6502f2359a0f6cb7103da1a9c13f4847a01a089a421c1ef019d21062d88584906317346d0482b8b6214ca027c04f006e17222dfc5bf0b662b12414c1b70206209e39686b3020d2096394872d036d1e5653e8b1482d71ed4321416582d6059411141718c2a05c4111479396f62d0c30f46f18f261e545c343bf98320efa026c037009a172233bc6f10ced208e2d18b7103fa2b121bfc37f0cbf0e4432f44ab895629645bb4821821612540dc420b90c21f2c105481f8c562e1240ec6310bfd1ef65b888610f7a0824609866a903721840dd4819869a3eb240bc9630cb120567cb8fa8902738544728e1683f717346e741e58b3e186c0ed41dd83ca07740fd48119dce203e75e8ed0901b1eac24e480b8f3a1462404c6370c62187a402c53717de14ea3fecb710f7a21e432747ef9f0e3e5a3f5c8e703751f8656e8b708fbf084c12947dd9bd637ca3edc1fd0f611f5e54487d68fb338544738e168faf259c32c424f866e0d2c3ce424d849a093c0da47d58482090c0da47d3814a031a3e8cf051e191f3e7c9834d0daa3e6c7d6879e8f131e245bc479d8a861e723d8c7b10cad1f1632b81b68f831f045b7421f843e075a3e0c34702491ee67938f3a8f6727d432e47af9e763d2a3d6ce7b071239f23c4c789056e18fa3c4cb79183e1bbc3c441738c8605cc32747ab95a22b6c5c347a99f363eb23d0c1e703711e7e34a84f9067a1a5c109836f04a51e762a08b848f371f8c3f381b68f3337cc70447918dba170a0cacb7916de1bdc31f819f032a18523c5c5410b5e14ea3c3cb6f14e21e1a3c4cb79056e06ec4ba86628f0f2dbc37b86b704451e1636c85c28ddb2dbc3c786ed0c291e0e5bd82450f03184c2fa477f8de6170a3bec9150eed1dee14c8bc505351de648887778fca24223bac8fd1866240a3b9c33f060d1dc63f887ed036d1dbe26a84d3036913b654684ed16f51d765778ac08eb30f8c5f583e68eab25a432c474b92221d263f989088c47188c306861e8e8b) (q (ReplayFast.packedGroup 6 0x28dc51989a51346179c2e9827700e2166c5b989e50c8e37fc15d82c313263b244d38d0301ca10bc2528b991e863cbc2d48eb50bce376c4598ef30986367c1b6816f0bb23fd4328864d1f6a21d45c283b30b2e0f94062846916f2299c5b78d2d025a077402e8f1913b5039628d82111d9228cc4c985a91d6a179c6ed8deb0d3e22cc51b859b1bfe1aa430082030d761b04779839916e6174c13b82bb058601c44d189a51e5e0db42618d9f03de340c49b85d91fea3d0c2f48fe30dca264c2d48eb513462694797836d134e1e7c68186011bd63bcc2ec8ff50bce376c7a188470ca2191c3268fb510ea22f43ac84e701ca2de478c8a6716de34b409681dd00ba36cc2a785508dcb345c42382330ca2191c326878f0b2a07ec7da88bd1bce37942cb8df71be6275470685931c12143471c8e1f1f0608b471a825f04323b041238ed51d7a21b47688efd1dce3c4477d86c71e1a12ec79486cf1e763d2c13788d11f161b947c388d5072e3d1c79b8f191e4527a649d890893cf264c7818f05070e11744ea8597117927964e789390ee9276e6d9854f1bfe1e7c3008deb0aa1275e2e68dd2885f146c1088ec91466264c2d48eb50bce376c6f5869f11661aa430082030d761b047798399134626947978a371b3e07bc68189370bb23fd47a185e91fc6345c42382330ca219343c7859503f63ed46f38de51bee37cc70685931c1238e470f822d1c6a097c10c8ec1048e3b5475e886d1da23bf47738f111df61b1c78684bb1e523cec7a5826f11a21b445bc8ec90c0222cc6f581ef126e08cc2ca81fb1bca37cc7048e1f1c6a08641238ebd1da23bcc5338d2d10f61a0c344854d1e3210ba2a8cf930aa1211e3f989cf07d9146e2f385d30a36275c3f4851b1b3e17642e985e705b638ac240806f138a2dcc700859b108d275e13b808113a527564d3887507d1274e37d8a4916ee0e1c23c459b8042006422580c7014a166a4e7c899112e06da423c84714922dda423ca310a361bec2ec85d30bce211c7da8651157e12041c38a4908f1211e28d86fb0c02174c2f388471a2e29244e7831104ee02041c38478939f174c28d8601108e292437d89cf1a2e1d842ec85e7010201cc3f98994939f0e1c23c4481810201cc240406f80fa01bc240c277090226523e9c021003e00643e94847926e27344238a491e091f4e22587d2939b3cbc24a8f30926f350c6a0814111022dba423cf190b9e3ad40f78d03116637ac77985e71bb63d0c119878f0b2a07ec6f38de51bee37cc70685931c1238e470f822d1c6a097c10c8ec1048e3af476b89371462211c4ce8ec8908f3d0c2e785e7098617642f48fe30b523ad44598deb1bb607bc68182330b2a07ec6f28df31c12387c71a8219048e3af47688f191de61e3c6f38df71c1a164c71c822d04be3b0434f86a904061aec76b86bd07321b1425d86d11fea3b9c77d8f0d1e463cdc7a3839711aa3e343728f871f06141c7d186d70d2a0cf4423836f0d2e13e47d68f931f35272e5188a6716f113162e78a6316f1130e3908b710ba6179c262802100321764261844b04f224bc16d87f31329130e5b887f316e6130c1b687210bce174c26289cb00ee01e413c89c505ae0b440958a6716f1272e2f38b7309860db439085d3098a09cc13a807d138a0b5c168812b14ce2de24e4cb310c81271624089c689871c842f385d3098628dc28d85d3138a28da4e3c901188223fa4e2c6fb14922ddc1c384788f5f3c9c3d7826e937f26744a74693894625ac32c44339dba2fdc76f442f9d921a2c7748efb1e1a3c8c79b8f47072e23547c689bf04da1a4c347868d1dba3b7c21784331709270e349826c93831f9449c8904937f3e243724995920223fc4a18c41053510264ca8408937b292451e467191fa308c482466f8cde30bc33849bb8a8e061440249b7836e268c51849b396de0d0409548878e361b644438986935b04140dc49ab84e601e413c49a996e637fc2d389a19c12387a43ecb710d4a21f249bc8d104de3d2c79d8f271e2221b477e47258e4a24da18ac20f184a0c524a7ca3b184a28c2004c94f00111f4e15887d288970a9422541d590ea07524cdc64b0c8a21d24c6c53301de14ea4c5c9a31465261e37a85c2930b111c4c1c37b075a197a4bdc1cd001a0ed401d897a930300ec1f044fb8c420e1427d45939c4a164c6ff8e0886d30da45b7497f86da173a4bec0d90b9125ee0da84690b911ad635a87e78fce204e34c81068fb3204c3ec81ba92f3293c352876692ef292451948498df6293c424444f8fce113a4bac2f91c550cae1958311061d0ece7d18fa509ce0eca1f1c3e517d20f8a4b8c58d08bd15ae37d8a490ad62dda4b3c0c9019606d24b1c4a51709258637d8a3692bf23447c5495b81fe03ec13941d58b1211dc47184a5096e07524abcbe908fd25560c5880492a31b7c0dd492b8b6614ea48ec7370e6a06da46bc125175e049a2bec0a90c7915c639b8950813f1c8404f442796862c5204fc9570ca217942ed85eb02de2dc448a891916de247404f857d0ae21fd44aa88d711362c1c19c842716e60a545bc80a91256256c31e495d8db625ac0db495b94c621724acc77107d9255e0a781490ca225642f285eb02de255a4accb710ee2245447f4951829e05244a8487180ba0dca42ec36d14ce21c45b7455183de165434f86a90406) (ReplayFast.packedGroup 6 0x28540ff486b8e3e07fa236c46d0e4116ae257896288db111c5bb8b79142a111c5bb8b7910d62dbc53485d716462bfc59380010bd217c45808a750bc2031406a80db01ba29245198a37050a26940db8a7702f2144428985a30b3e29ac23684650822253401f841d135616ac0dc486b96f2299c37b8a3713a221aa53bc7cd0cad21be4c9886e929b0c245248285129a107c3ce824f03bd29d65bc8a15020529be3968a2c94d716f42b08ac688db0db406280d501b61194208803f0f9a24e432b890502f222444d5846c94d3267410742d58b760b52468ce4311223902067c8d1019e1f146dd40cf819e374a3e2cdc51b8e2f546d947018e021f12530c7ff0ce1237e5b8891111bd0b5631882d48f032dec144878086330c645bd4a5f8db6170a29bc013001e1c34318818b0a6d296e0dc844b012a29662738507085e031a529cac9186a2b023b9c2370ee51d2649d87130e91293638989088d732dc443087bf0c9d017e35c805f16dd290604b8272945f25bc1df427b84f22ea413d4a2d94ce28c2514c9a3134a0cba355c08f0ad51a8e35586a31c2a385c7068e0117c637fa513ca45147928964d28ac294471d9c0c987648e570c4412283068e4f1c9c39581fe90ef1c8c47f485d82de19e2368c47710ed1b3e531885c84fb09f4368424784fa1b3a10cc219048d23460678dd48da32344368426191a23e3212fc25f0f5a09847634a2184be3b0a4ebc25f1d8109be7a6826e905b1a9c416492f96f22d2431b8b72912324bc5b8473391221fcc4888732930b128c4eb465f802a197a349c1530d25232638988c890471634411470b96ee1884385400995da0022418c6311061247e1a3891e8faf2d0c5b986371185125e0ac849686ff134c1bf470593221f5a381c88d0dba1c0a359c3b50e0915ce318857289d313a44c2444f8d66113a0f2c4a703c9287644587b50fda195a2cac69d0b29285636d83178dea0c5a506ca490e2a28da095cb6f014a04aa4b5c96b13dd25d62d1897493ab264c50289d48f8f1f1c5b9484b90962dca505c63116e528264d289a3036d04b65b7812d176a049a503c9a503fd28162cf85971709280e593861e94032d0c30f49fd911e18624fdc0d70cb527de390860093eb2dec32885f493db2c8c5bd49eb8e4227a649c889b0ef9279e7a5826e85a72dec54582d293cb016c2e449db86260c245c249d7836e040c3e688850f7527365bd89a503fe18e232fc70d0cbd25d62a08518917b22f45bd470f8e1e06d246aca7d164618ca45ecb2711121e4a435cb79168618fa42dc6a50d4e0f82423cb710d32237a3ddc7bb0cad1c4635987109037219442d47c786820a323d8cb330c811da60ff87688f3f1f1c3d8478f8a2614640bc85a30c851dee122876a8ed32c9c3b4476b862209da3b4c889084d137626e84df03691b965a48b430bee13445bd4601949228da2f3c0d701b206d22e9c4a3098112ee25d86ce80cf019c5b8459b88960a622a8c939134a1ffc072451b939a2de42d28b7689873c145248b7914ce28da240ca49146d11a65b7812b173e0e6a217c06d00e209da1cbc9a51346273a1c9cf37060323547a3839685af008400c890111fe250c620844d014a2dca135c915138d03964e788fc80df008400c8b73089602943bd406781ca130c033826b0a3628dc2ec85d30bce01bc03382da80df1fcc03789c50b362dca168c1410f2e2dba0fdcb6f00ba0e4a072c067098609ac28d8a3706da17642e985e700fe01cc07282d705a204ac5338b7881cb1fcc24040678ba6179c28385e70ba6139c26185d90bce0394133806d085e3d0c79780e5012a3c0c779851b04223b2451989930b523ad430088b30bce376c6f5869f0986367c3cf89d71bce37dc35581ef1a0624dc0488d17046616540fd8de51be6383c2c986af0d761b041cc85d9146e0db44d289a300da11a471c822d04be3b0476a8eeb1dfa3c4436384bb013605e40e88ff50bd23f8c3288fb500ce146c51b8a6716f1019e5b7833700ce250c3f48deb1b3e07bc119859503f637946f98f0316ee18047798b6f1a5a049c43d805d0d0236cc5bc8f191c3e17347938e3507463cec10c86891e96091c2a6826f11a21b444358ad708c20c040f9442f8fe610ba283c07b010209da273c07700fa09da217c91513290cde010801916e60d0422643238ed2303c3b5430194220b9e432881a80cf19447da85e70bb2146c51b836d146626944d180e500da024423484c3126e0254781826700ce08444c988b31e8617a47f185e30646146c51b82e714ce2de2173c2e70c8e179c2ec851b146e0db451989a5134611a42e98b6f13660cdc6ff842f0a860c02191cf2f1de63b242d48eb50c02376c6f5869f1b3e1e7c4eb8de71bee1aac0f78d031a2e08cc2ca81fb1bca37cc70785930d5e1aec36083991c7208b412f8ec11daa3bac77e8f110d8e12ec1b6816f1fea0c8c5338b7886472dbc696812b024e21ec06c805f00ba1a040da8db31c3e3c6406a85cd1c6a3c9c1d182191e761a241238f4b0a9a0d3413789db11a20a84368818f10d60c8c28385bd0a790ece3f98915076511a601080191c5625d43f982eb122a04ac226893b0767273c48440e58a3628cc4d189a5146e0db42e985e704ee166c03882c305762dcc4f286470c9a279c07289750fe6273c175812b122a27a2072c51b0422)))) (q (q (ReplayFast.packedGroup 6 0x38d410c4b9183720a041d54b8f879237d47044087810e196a42fcf9b1f5a13e442f4b8d96f6224c16747a98ff62d62290c5210a991b3636a895f0f521b325c5c91d14d12e2643087bf0ca91ace02b80cb0d652e0e01d803497032474519460b865212bc3054611819a0c4430849318c1e24c2381ca45132628f2346c1b70de61c0a2bdc93f0af630f448046058c0a17ea345c68b0d19235e46b8b6e93fb2dec59389fc8ccb0db43324b7f82f205ca5bec89b13812dd63f9888f11fd19de197867696db02940dc480d96e20d444064b6b82de13325b4ca0912ed2d9e19c88ba96cb08dc5b9474991361d225b1c24511fd2d8644f8b5f8f9a195a5aecb710d4a2b740cc4b5b96e21fa456b86b8969b2e1c499826495932b945644a0d91322832585c93912112b9e3f988fe926b24d44a487aa92a325442304a39953222e2517cb7110ca1a8424e4811839e28223fdcec91d6a16a440847bb8ff61f343dd4a0d8dea297a468c2b70dbe118245bc55310bd1a5e1a285c50d2d1ab65178a82892f38541608e16845f124c24b86ad183a08ba3efca0914ce28f20d4c18503511eb601b8b4c8d2f0cf41b787de8a971a5c1b7427f94921c545338a3884db299c50641ed9de62b9c45b88d104da1eb40f6827f0a963d1239dcb0b0e7521ee45b8ae710f5170658585c08d9b2c2c366468d9de61a3210ac8b715ce234410a43bd95ce22dc1de46c39de61b0a1cccef30731147e7798ae7116e234428f468595ce22dc34243a395ce22dc1d145299de622dc57388d10a51148657388b70a41097657388b704b908ae573822a83bb2b9c0ee43c9916e0f221b0c8b715ce0d8234fc8b70d3d002e45b800b1bd237f219ecb0b06790dbe585836e96b33bcc77d4b57916e379a5aac8b71bc92d4e7798efc96a318943078618969f0fa40248109089521ce4ce8872969b012c2e44b4b847e09442f74b4994921c845194127814a049a0bec17d099921ce524872110e509963908908846b22dc7798ae7046a1a34586826490bf2c2c34d885e968b0f0c6ff473185de08f439888fc967f00141734b3b9c4237ac3414b3795ae1fcc5614a3594da267451a44fd89fa0f7a343c68704312cce4518a8b0c712cc65bd8b2513f92cae0b78a8e96532b5453e8ac29627042c05d81b8962324ec441874a935b01fc03089ac961f0a043ac4b0d88663b22585cff5125e3fda2c9ce0f0b250b0616282c103712c165bb8a490cb922de6ed823f1bb922765b98e011c1a22da11fc89d047e2dca28ac51917861452581c95f1f35267e4cc899f036d2c0635383e0930312a44c04af389522bca57ec6890a9925c60dc804112e12bee1b68a3695f300dc1f14af7870e2bda353c6a716e12bde306851895eb0e1c1f44af380820faa35ac71f133e1ad2287c3870a1d2b663908ad88cb319640db416382de058a578cae716de34ac440822a95d7112c14f423384662b9e6808d030e452a8e6fa8e091545265e4eb8ed4932326444cb81b695cb222c44681b695c70a0415d887495bf05d413a4233846607744408d2c95b324544804773838a1dca4aecb77077e257423046798e1a19e2567c04300c20f92019c03f00660f9216fc38305be2f0c28c438583720e141704ac9922617ba21dcedd08763b7a55ec2191c3e38d255bcab70c7127be52489ee80f711ec03d848293df1b8c4f7421991a208622a6c8d10a9908b6468822c8d5f2344357420391a2080a11ac8d1046909964688264957318342688518956f30fc31948598ffe24fc42c4ab189522dda26cc4d90b1a1612435ca4f07ee21ac519453f831a14fa555c6a516e10b3e1678b7a8f832dbc02e87c095531c4c48989088f772a043dd4aa782ea151c28b4aa58b4a3c6a3eece230b26169c3ee4a8f8c4209ca40dc5a3151e13b428846b18d62206a551c3c31c3d1e1e3c3894716dd182e30581da931329144c48a3a91f7220c47d4aa196322c7c1654a9f8cd6304c3274a9d82f214421cfca45073d245e4868917170d2a6e358886510b107a606d81e895072a0c5bb4a9990c6219c1654a97911e237254ac09102012a4e057853c83c307842c68a8695230a9413c4a87816e1462541c95103411f4e04887d2945f2ddc5088a2e94f705340a887e30f6e1f34380446d80fa0a6a1d3ca87074d0cde0528336873f298c1cf40db85520a8c5c240c596f203144ce831481ab029423440c5888e2ddc54880dd01aa11b45b985e10bae17c45bc844716ee031406d800114f21ffc53d841d0502108c0528337089a250c3908671150625da53dcb7305aa1ffc5bb8a750b7a29ec00c8021014a0a9c22683370532250c0c786710e42215419c816d12ed29ee53a87ff16ee292453c8a7b0b461c841ae8977050a29744d284b5067200741708b23159a2b4c3ca831d1266243c4844a7b8b6216f45bb8a4914ee2b1453e8a8b134a2a4c0db85450e3629ea549cb770a32144c29e85a302f229ac5b881f315fe07fc43088650db60682548cb6f16f2299c5064a6f934a29ba546c7ab14ed2a0e4d2833894f70a1425a4a7996e60a940c2829894ef16c433e4a7588362e7c20b49d181521f1a4a6cacf15d22b2a449c893112a06da236c44716ee2de42368b43129a26945148b15142a07fa4a6c44716ee25344bb49638b760174208494d8e3e00045bc8b4308da111c5bb832f162a) (q (ReplayFast.packedGroup 6 0x14d260cc8990ee90afe48887c30c9d0ae615f82b894b30e542324a4d945e0ada500c16712570e3c0dc4125875e0492167cb7b111e0b3a148c44b14b206e2093cb6f024e3062143c287052209e20b1c23902c5233e48a88ce91ab1e7429c4505922a2932092c7f302490efe5bd889b14010496267838706fa2fac1c18915188204945bd8b79071214141df826d16f10efe1df88a3114a1c845b443bf877e2dbc1a7805d0c4a2a9c39088ff0d76179c534860106da23bc25a43bf877e187c4f987210c011416282818d125624bc46a48cf919e23fa626c943067e30f2624c2a51891312e02a841498930a9c4b84c4786da0d72501cb7b111e280a46ac8d516f531165c280db064209da138c0b704e131060928b7916e631045a44c43928611a2620cabb115530f648a8713120130ae1a68fa8855b0ab443a4c2990d2083240aca670e5e173a1e3cf93069a2052161c1c9185104961d78c3d16de0174092864b0ca2191448a8a490e42174414283730842107c3f9890111fe250c11f8c4116e6036c46142bf85860afc0dc41258c1e135c61e8b6f00ba0f1c2db8beb0b0a1fcc0e481c51856092c2fa806b00d224545248721050a04944804c3f88ce1612302c4e30c092b8e5b9834f18710fbe5b783ef15c60a0261ec26d16f130ee5048a3c94b3024452c422380be01741114c3996e618c461bc18d052914fe318853e91872dcc31888c29863244457288fe934337cc4d08b928c1716443054c2d8b2a17345dd4afb927607d21e3c4d7185a2dbc1e387f318610f1e32885d114921c840e285b7075e16141e38afb10e1309632880cd184930c63908c30986b0e5431e40d596de04cc06a4c31922a177c47f88a516d1060e0c185471009309e1528c26985b09b45bc4c2b86fa1364614c1c10369309e0ba843e984b07141a3872a9847223c48888ff184e241243bc2f910ed30864898c1f8e4223fa60ece1f0459306e2768ac09817275c6054c19828e06e2541c23315052f2e28381b8968f3bac3614a838b2a2eea40dc81b15811a263448bb892db1bdc31f47d98fb22a0a36fcec90b522f2a334c6df0cd1252649c87ff0e0518ee5328b47129218ea3ecc96d077d08c63ec8003092d089e1188226982f264c5624c158c7e31241e64703922609920adc72f0e0505660ac815a84df3cdc1374c1394423b5233dcf3904dd095e12b867a86f3307c1bc4c118f9619ca216cd43085a3502166c2570599094e5318a3c8427084c1294c0f911e244c3e746098bce1822601cc030be930360ee854e98173b54604ceeb16ad301e1368d2c9803184c04b82768c0b189c3024225866608925e3c7ad036926265318988813302641394b8980a601d2340cdeb1be61a045e34b539e523cea1b7cfa906dd2b2612b8ac89677220c59d4ae3814a235a21eca670e5e28da21bc0db087a10da15ccae3057221d2226c021014a1132564cb73069e0aca506c721134a268c56447198e32283253dcb430f2925ee51484268e63179c1368b6e8cd306ec15b86688cf31c8c11f87308cef054c0a4867684b3096400986788d27053c3494749922a1d2242ec155113e29ea35dc4d504822172357c011001e25ea12fc6af04bd080e101825e867b1abc35d4231867a08c2109c33d04251b0e5a986c297072d4c7894b5796a63c42067c0cf16ad08b671d822c96ab37445aa41d58b220752599cc0116f520a65048828952f2e245b84a6b96662dea4a2ca6306da299c4a28414910b1cbc54b45519346154232fc0110cbd13ee010801d09f51eee44287ba8fc7032c5c1479f8fc61e7a4d4c5a314d520b60bc882c8b4f169c4d44b1381022c4a551caa31351300630982890bed254e5b7813512a504964a1812497ff092c5fdc08b04e52fde02981470409295e30785f493933cec78c8f26830f023c0c340878142021a1dec3bd06010b4652b89c8824f2dbc168812697eb24e4441890880e30a54038829c97db387c34345a78b4e2a8a019c033159e04a221bc43708950ef679b822f9e323c8a0adcb6f02b608ba10cc3bd04312fa65338a3697cf1c6c38f81b6937f298c4df470394ce1c0a202c401080a04925f2c3c90d012916522899314750ff64c98a6707f91a5e27c83f30d2d1f7e52487150fbd2f8e17582f105292f864a1890497bb1c4c2bd4bdb927219c25ecc4ed09a227f25cec73514112c2e3ff8b0a8b4f169c70f47fb8ff62e722e2cd43028e35021b7c34507e60cf42e2823106de089a4c2c2810add1a264d289a31309169e2d38e008a9b1a242a64bd7869e04925eac99d17712f4e49d857897a309847cd4bcd8d4e1d92344cba70d111a2e75a8ec90b521a2a5e5ced116b1185e30b85430a252f1e4d483c31c3d2f16522899314652f0e2d18514978338e41164bbf9106244c48141e383c6128c5634bbd95ca23225ddcdcf16a92ee65628c531581118636d846091cf10744734b599dce2d625dbc0910501101e391886e87f70fec203856e886f10dc06d4bb58a9e0f22124c249049606d25d9c71b12ed2ec620e83aa975b2f5c14b4bab913619c25d4c3c91be9206e40d8ac4974f0f243414ba58b8a0dba5d1cebf1da12e7e7738b9d96b23c325cdc497000a1f624d4cdf513512e6611f823d048a2dcc59dc93914c1217e4af8fe310bd26a66ff89a91c122cea5cbcf2307252e565918b149727) (ReplayFast.packedGroup 6 0xda2237c60f08de2dea46cc3af16011f662f38c208f2f033c0f78d9e89332ddc5bc8a17093118de31b8b7a824f1e5c09343f196ee29543ec43ef87e20fba3e4c23d11b10d860a887c884bb09741b049578022255a0c2cb73030a0a6405d880488ef097423b4bfd911e232214bc155052d2bee63d8b6e9403092c50049498e2631a2302c60516f519ce57d8b6e859b0b345bd45f391062522275c4eb04aa232a1c6cb7b071a17ca337c66f16e5095e224825686ef0eb41bb437996e60de433949b986da26e2483c92d18b1096600782588f431e84797450f985a2dc2270c625164e13845bb8bfd0a1d1cfe1a789070e7d2cc62ac861e8da729f459844318da610c2657c58d009132b62d28f050d1d32ae48a86b895c32b8458e8c9e9937326c5bb46818d022dea618c7f3186132a62118758994f074c2fc4ca58f7e07ca651c5bd158d18de31b883118aa18e262ecc5d16f5328620c8ba10835327e4968640916f2ddc1c383ce8fb73ea47f088b68a7314f45e48538852f2dc40fe8add0fb502060408073052d1e86798851b0f411c2e5bb83870e153276283847299370dec23d47db8f6a21f23e4c7c90fb5326611e80db04f10a8604080730541325e3978a6d14610efe1df8b7a98eb16ec02e8c7512c5325653e8b3699272dc448a87e509e91ae65b887e50d712bae5758b7299232dec1dfc3bf18aa22aa647c31d16f1095e046825695eb163457a4c8d81520a321bbc39106ed322e1c782d499133ca436584bb0daa1a54113854b09f23eb47cd895f13ce08bc79e4c8786da253a453c943068e0d3c453867099072b542604bb5977617345b84a939b662dc46cf85cd176914ce549853299031fcc5b84a418622184c1228a4098fb091430980b494b318fc52c83cc932b286450f8b8692ab18c44aa409f932a228c4528721013e2da45bb41d794f2075a615cb730df2007c14849958ca22dc43f28c1e91eb16c41c8841083db147c4e181ed0b4a3c1205cc0b903711be65b9844b037210fc05182988dcf06e41c182e08afb223c37c447786c22e4a21bcba50dce30ac1f9427786420af413b42fb8136025c17d44038afa0e6a1c5cf390601027e04f8b6f06e22dc215aca75082a014c02c81b9071606d20ebc3af1901027e328872116e22454643865118fa176c2f586450c96027c5bc872116e2177c48a88f505ae0ad44ca8721114a140c20183af1136250c15a829516e610dc15282a318a2320c37d85b114ea31dc1c78527096a12dc06d86d108ee01140eb4c878fe6240263fca7918fd0ad639088a511362dcc58380a9014e2de428182b509d229e42d881b5050229d402c8395082a32161b6863c99071c845048a32990316c463fc4b5003a31da63ec65116e21fcc60f4c7b869e03520f0c38703c1288e51182e695f30ad457c81b498f31c842ef8c1f114a100a21cca79096910de15282a7086e10e422081b898ef29e4639c1b905020e3c53a407980f231ca092c12516f531d65f8841293cb06d41718957837e279223ecb7712ae11f2639cb770102255c63947dd9be6227470787dc91d3264c474407780da04b403f807708f901b6036807308f931ce040807908f92fa638a8be88b4f0e1c24241a988d606e422581a886c308cc34e8dbb177637d41b085a704311ef65b887e50f7931c644685c298db2b5c5614bd796f6183c26885f4968b02a431f46e996de029c5eb44318dd2170a0ebc43103ad28060068289011e196a4b6cb7914ce25b24e0c5cd16e10a765b981b50922062c14e4681913618e21feca4f07f90f265b7805d17c204a445343a3847a2dcc11f824513810866119869d1b762eec2a783c90d0237ac1d18219168a1a1a308c23f048a1dd2164cb6f16f20b243188b730dee05c20b1c8c10c2102ce1d780b2824b18c417e40b988d60e3c29e40b3899e1c845bc80b3133a083a059cc7116f206340b180b316f631b45b78721123e017409285b7122a29241ae8c47128a02e420883910b1a1b3c21187f314021454291846b014a23bc14b8731138d31c60598b7b16e6226c3908b79168625dc50a89cc98df05d42a3851298db09b45bc4c6b984e0a42634c93f0ef9315e352849c90e305143ce40b398d22dbc48a80b3047e135c2db8a490e4216343f98c6b0b6e1fcc3908a4918d22dbc02e8915038a271c4808943042228dc1b688710172108c62b4c6b8b0a192c32886451202271c4a18211146e0db443882b9118531a61368b7898cf05bc21f474582de06d2059c9150e421d143f984d70b6e23fc328858d0b0902be05785130166028c1064a87950e1442070cc67036902e60708870815f02e4057820c98cf09244b3808697c32dbc02e81fb17c20812632c41501c3038420847d78fae2de260fc915183d1d16390874493730e544dc8410976f05d45db42c985922de2631c18d16e52c463978b1098c3299c0b84a0196f62c8c1df8b73031a0e442258c61150a318c11f8339053e06f405380a5036a0b0c2768a0098c70efc5b98b7b0c3e1f5c11b85ee98c32dec30c8633047e1f5a62fc28b0529317619c861898b70e643624c5995c20b42191c6db0645315e5b9823d0896230a5b1c23f16c51086210856e8c1719143054c5196e608f43148c5098a70db45184c5185520a6a15cc41d08460ae260cc93b183105c60b88194989f19444804c41871e))) (q (q (ReplayFast.packedGroup 6 0x24541c3843502d206d45bc8f1913060e443928fb510c20bd417c8287086a0b6439182ef07f22ddc3048b6f004a2dc406b80d902d206d45bc87251f6a0e444c18b7b1e3216a40f28eb5070e24543f98ec91fc23d0c69681dd1e0a0ba437d8a4314a202bc00087f3111e228c452889b12420ce45048b7306da1a64083851d00be23d41858c9514ae0a02057c90902fe10c4334894112662dcc39d8a7d1f0607645b989630b7601740c684b7022212e420b80af0a720a7c14082af0f3907662e08511091614641f0885b014a14742a4882d101a1f1c1738a1b16362ce40ec417f8fe624544848b7b16f205fc4d289cd03fe2d0459c8933063a1eac5748a7709b22b1a0bfcb7b000224543f98c871462299449988ed0002017c41b884d11ea208c0bf881a91db1f9c0db81ff14d6057c59c84d90f562b0a430cc47146628dc63a8cc714ba299448486691266218453e8ae10e7521860ee8eb516e616a47648f830b82144428c80b70a8a12d400c80a514b609a43e341d991da07622e0ce010d3a033c00585a31b3e143c6fc86a3145e227419e86c107322a4c551822d13ae3b547758b571e4e1b2c25d85c112be279c79d8f2f0bf2115c1048861151e20760bc81f28e771cec59c8811863a1d963d58ae906cd1c962c6884082ff20b41f04169804a2dec5b889150fe60bd4177872302fe0b6439182ef05ea0fe43048b6f004a2dec1438b7116ee0e1c21a89150fe61bec0b4872516d602142ae89ab111e2422392c7f305020f9c1f48af50d4e168c62c8643134626940bc8339099a1574484417f9466331c484855d16d505a60b4817e886b264c3924287933a0c545bc4025804a267418a8b78804b00944c98724804b18245b780cd01ae03641fc8b7705f20bd417782e90e460b6414382d905f20fe45bb83870c122dbc06b80d905ea0bbc39186fb0ffe00944d284350c122dbc17782f507f22ddc39184e90bce2d7c5b989e916e110d61c685f5051210d43b2893914151d9638188830c622dca21ac24916d605bc13c80ab05020fa457a85a318b10a1e14387ff0be62dcc3b2828908b622343c28703102202a42ae8434902318c41c647658be620745b9455b937e2de222dc289102228ca143c7ff0ab60a1c4d28a32850f2ddc22d85f51466268c19c8b77070e17fc5bc8765039e2cac1438cc514111d9632f81b48ab728cc2ad8b77070e0a24595824916d605bc5b8809b04f224540558cc10ec9156e2fa89a513460ce45bb838708f601ec04d8b71122a2ed448487650ab61a9c587445b8512116c5954cc58136261c5b94cc185021a9c1f3455b82fa156a012c6fb16ee0e1c3918b71122a2ed40128b771982223c441838d0c622dca660c915121215745b5402584922dac0b7827901560a041f48af50b4631644d18cc106720092660c55d121132662d1858d158d31661408a31158a0db42de841b071e12d25dacb77036a0a241bf4b01925e23cc2fd460985b20bbc17a82f907f22ddc3048b79087a20543918a671462268c4d2802512922dc2012c1e5070e1bec5bd860d071a2b944e78b730c5e14741438781004a0f843ac8597083e0a040ba8c98850f2dac0b782868eff1dfc0ff4a8d8b1a16dc2c2476787d212ac1f286a70ade1d9a509cfe118b11cee27486388c131c8c30488a5114628245168b788c132dc448a872311750fe61fc8b730e462dc448a8b790e322d24504889716150fe617c83f906bd10ae5098b0487f30fe417782f505f22de45af8731018a1f22208c92f168617ea1fccb710e460bd417c8b7b198a2dbc17782d913d22dcc3048b7b19821c8c6628b6f0ba229241ae836d16f224544bb8cc70fe6099420389e91c0224cc3838f83134a297453285a51e323b247a18d1704661a7406782ef06ee0df41c88c751b6636ec5da8df9113a104454685b11f6a16a468b82330d3a033c0058db31b762ed46fc86a31d6a0cf4360834d16f629247f083f916022a8c11689d71daa3bac36186c509761cec4af89e71e763c9c5ab8f0308ba0fa41f389a90d4e10aa546c30b084610745468b730152112c3e34a8d94be27340ff8b39151910465b9836d0822043c36787c68c132d7c304442b885607fa663c8a511462822662c26d16f133060668b6f14923302661c60f1295330621e8b788abf2dcc0c6855e992f267464b417d82d205f22bcc943067e0d3c2bc8b6e96bf05bc46543ed8fe60fb2594c99316511e6e3cd8b5e997f1fcc6114c3387020f9a329cc330ca532f611f87ff0cfd32ee328872f0ee932e63918a30849305bc00b82490c1e26aa072c93901c932de0108023075e0a041c785b114e932d60bc831e92af13443ce851683af0b5c0eb40d381a600ec4ab461596de1bdc533893b0e5e18525c6c09b0b850c6e4d189a51719076e18d81da89b7128c26d40a194fa028260acc1516f132ce2fc80030f4132c64978b430719196e04b8c7c86eb2dec0fb837481432c9430c40898112028432d4c7b96f61834268812498d318c426889ba88ab11540dc4bad975a0a5262ccf0d1911059637b8164972b2d0c5ca4c0396f6300c25f4b9594fa2e523b8cb710ee2190a616c34f00ba083231bc6310c6d013602681b4960308cc549487b90f62dc252bcaa717d631ba334c89b1615057e2de85b114a5057652b8b7a82af057c0ab815d0cd129565b7871514ce) (ReplayFast.packedGroup 6 0x3ad44c9893c90370b4c544891c8ec31ffc32046a983ba1a72304cb731c020f0c304450f9b3e07bc06786a91b3e07bc067800b0be637ac6fb86a3067a1f7428781dd1a5a1d840ee8d2d103622ec44b889914122cc2354cb731c021aa41e1833d1c4638346fb8df91bd6143c0ee881b1a5a2324446888b14122de45338a33136e200e3af880296d70e0c2b74b319462299c5bc46a99c022dcc00583c30d512c3e39082ee95c3299c4db491783fe245a558c8a316d1194e3298b709557133c39c4aa994122b2a551ca4f0e4228ca54fc91116e92a6e54f8b709403004c5004a9595561e3a51dc93917550f2e14083cb150d01be03781f8926308f461340079266001a201c20506da100a3bac4df12610b1e16382cb1475166649b85c50b3213da21fc0bb087d10de7c18f87103213e41a28437044d012e5b781b90562012c094433f92860cfc3ba409180420064188844b012208dc2da4a9396de03341a080d486372aec18d478396f60a243c14a9196de03344a94a8f808e190a505ca0b16f51b7e37b8a670c79188e3118b7288671b7c2198b5880c3025c547403f807e01840944a8d96f6183c268823d0249245e0db87b50f3517fe30984bf897e027c27185fe8b7319440b141df897216e40ef416982d22dda385cb7709521c2a3fccab1193519c611e8b73047e091449c87ff0ce119563fc8aa8860300dc0da421796e6251c3e6821683eb0e4416a41b396de299c0fa41af8fe609aa0d6ca5d0601001e0d981b1035e06b44318917000d0f3e5bb808f079d194e329865494e30f6c5bc4a6d939e2f4a535c3af038a2a32135c72104d51416451893f0a090cbe5a1832f0c711ac654d8c2f0d61061e06b818694b70a0453a4a43870e16342678a8705c20a045794a238e46000447e48e595162a2455d8b80855723941558b728b970d042d884b90c6a172a50dcb7115ae07ca505c4e3053d265676485a90d811e361c181b888e32dcc318847082d312a40b446b78d6e251c3c640838faa020a4c1c92f1686317a413c1331529200e40189a5104d1d865bc850f0466345c3b08be8930336cc2e6882292cb1f745e04963925e176c31c491b9446127225fc4bf180a0bf2394ca6d0e51243e00c802114b523d6572877891e7243c48d8b8691db329c3d0487f96e21a6445c406b80d63cba436c7f316e11ce61c785450a711afe5bb84490e711af635e86bf161a3b522a7c2330a9d1e3637b8a710f1921861c4866690971c845df48378ffe19fa417c2511205208e6dd8bba8647292438d83229037077438a8d2c8fa31884613477792721dda1a1c3b513010cce199834317091e2616f844a8e772bbc4ce8ac48e4b28240e784e903691b2e1d7872482cb053c5b789471052299c0b2468792e6259432c468594a228ca320caef17a9188e4a386f7109518267068e228b832b7462b455d8b8a2e6a2a4c993146514c64c98c828a5f298c3c4452196f6094414f41f596de251c0fa439f8e460e7a1cbcdeb07861482017cb37072e00ba292c6fb146d14765248a36864f2b5c193436795ae0d9a1f9ca49146d0c065218a3680cb3b245108ed50d7a21b41cc8b571e4e1b2c25d86d51e76279c4af8f9b1f5a13e41a28213174a0fcc7d48f971f0e0c0479b80651e4514067f08f9319110c7618e8b170f290cde19b8b7289b30e444b142d192360b421fcc91507f113365b7893b0dee3182218c6f714ce067a1fcc7f304c90bd60bc864285df292438c8a0914650ba65048a3085b316943e8429f96f618c41c64287939e2c2a13cccab16e107e614085bb189611520ecc281071e105a0d5c93b076506965b88ad70d321dc2063cb770a0e025403c80c683371074619416996ee025c3098c9a82bb2b4c48d8a51163a1902083cae9159a2b1a032cebd00c902be3e1882e81571a141e18686814302845bd40658dbe3c32000c00100ca13445bd406b932a3cc2032cb790e4602ac035806501ae2dbc533826d146e1bec45b40ab800202ac5bc872314ce24844a48b7081572dbc06c876e810b05d4548402f8fe61412000c0af16de035c00089a705ea0bbc391802f01562ddc083860d16f6223c5bc860d16f6188c171892f11e614040428804820f05a439182ef05ea0be400089a7015e2dbc01780ab16ee035c0cd8b7102ba041a0cdcb71075e2dec5bb8387134e3254288817916f6223c39187f312262de45bd89a7146628c45f886fb14a207e454c817f96362ce430f41698e460bbc17c8001134e00bc0558b7712262fcc5b885a30fe62b0c562817f02f221fc32781a502d2041c44788390e9505a65bd888f03fe1d2c1fb81ab0336290c528816882ff1c8c17c8001005e0bbc4d380ab16ee244c0bf8723000202bc5b7802f16e2223c3a580d705ea0bbc0ec80d70aba0b8a0ecc4cd05c505fe5bd838d0c622dcc4418b0a82d3323c5984107871a18c45b9888312721d2a055ca49146500be16c872305de0bd417c8001005e02bc5b789a7020e2ddc05580d702bb0b8c5af8b7113d22dca055c621070e269c5bd815d071a1e041248b7914622dac0b78b2b14c60db413c845701562fc4292852f0a62104c0298b90820f292451940af8e4600044d38a3114ce2de2012c1ff158100061fc8b770c4218245b78f4301ae036469683f91e0a2ddc17c82f505de1c8c16c802516f63f841438b710fe6)) (q (ReplayFast.packedGroup 6 0x1c843bb481b93fa206c54f49f1910624ec65d42ad855a0a022bdc7ff0af5110e53f8442934328844f88b828f47350c3d18d4086b71ffc1ad48079116201c61048538c1e214c373498f8ffe2fd2471c60f14ad214e3078aa6908b385c1558e14905f008c010843a8e07006400d843a81432dec44780a08d9b279c7f186cc8807238c201416d8be61c0c0b68b788e072ddc489884f0e422dcc417898f0e0613b427189a1111a2824429884515811c0e427829f111e211438149a1909e211438149038cd6168c54e42539c02094c5b9482f847e20ba3c8cba9177d05b6427898f0e42244c524826d0a3a28cc4c5836d02da28245728791120602a400087c0931f222c403870292f32d645c143b78fe62b74562437f876e0dfa4b5c723000223fa47bc99315450c564ce831491d7060c05c486d964a29ea03dc3870c1a01ea23dcb770952023423d47d798260c3a3aac5a30c85187675e861c8e0b2ea44e042539752094a37fcba917c91b466f98bb48cb32dc43e182fe8c3b2e4c5ab447b96ee0e1c306847a8aef0004715446d80021c8c573444d89ba14621e5cb7308961f5a028cb730032113201ec03d00a204a207cc58d0b4621b456140f1964625aa025c5bd0b622db2018cb73069e30da016c0f901fa16d2014c46b0c5d009e23686590c3a012c2c684d7005a00a4013803107961d640788721127e250c307848106da108c4778aa703710f2e32c893f1286012c26b861d0c1e00b401480310aee1c842e8848106da105447783ca8cb307345b8880115b118760e68b71100209ac5bb81cd006211b4013872111d61bec5b88801146618742ef8b551411187602584d716e616041af454d96e638041e1854c88db264c55143e58c1e31aa1e2cc0d127e34b219dc89d0fba23ec6f5430f8b52302217dc3c31341094e70481d787862af20d4cb6f16e6029423641158c5a189c5c2404b96e20734400804b183d030e1b68952809720040e68b7115b22dec0188029037a0ce402585b1150a228c45288f7134606a44008b7b199207340de8339009600c401380c30712268c47b8a330df604520d4c659137228c208ac56d07c1030e1878011001e00344c78755022a263c0614115872a2dbc2d88c870675030e37f8b78809707345b88cc9100206f40168029004e00c4008800f001a012c5bd833905f61c141f28b7b06722df45b9830f05f6163411f8b6f0252133c2d88b790e422b64129894303ae0c2c19d88ef0c56148c31a803f022a0a043178175154e0f140d4861d01861b42382ca49188d0bee5bb88eb0df61c844d18a3280971c846648b7b10020734480894316e22df4447830f16e606f419c823f005a00a4018897f025223bc38282fb0c422b7c0a3804a8e0b263c5bd8b77144e16c44dc8704828f16c4555404b96de012c0dc814712f1332648a8b70998f2a9c1c2457b8e5e15ea421c097108533164a18939053533064d3836d14612db63ff8ac094b3269c37d8a32933300040fd49699d7a296242acb7115ba28ba3dec05f10a911b6236846884e32dc448887bc84b7096c460425393322924390825280af015c38b4243817609c2043c0d70486021a37fc9690dfd2bae5b98b6d15d532ae5a389f10d85329e11989811b4115560da876f02de155264fc5cd181a2e9a22bcf2f0f42115c56fc2a515bd2e966d98ba496af30245ab89f1961a3b42349c9f10d25277e78189df1e090e765b780a700ba0ac4064839c99371cbc5164c8f81a606d25e6c58d15ea0f8c37d8bcc87cb16341f24bbb96b22fb44074b6b883a2daa1f2c41d07060f922cdc067151914b61c7852d0a56166a5aac15102a622944674789854e11ac3c447c592860d04480462f899e1452119c23317762d543e2854e8c5318a4317887499130a04641c0410eb131865f28abd1486317e1e18c049057367c0ee44e589ca0e444154c5983ba0f4c6964c5796e61c5c571485580ba2152625c25508e10afe15f8b7089372de415b83cc877321ec44e433b8772126c0da42af86760abc052829a98672dec3288520985f18c411e85fe982b153c5d34a5f8e36297a602cdff174d2fce1c18bb08a27145c5f5851297ab1c8444d88fc91c32bdc54388e0977f2dcc70083c3176b382460e4bab8ffe23f20eec1dd17762d543e28c0c974b1aa46dd8b55130236846064a8396e2367c2e68a8292cb1a7c4b242038d0621ec351889d04052d5e7768b5697073bb45c146c39dda1b0a510ceeb17051af651086bc9727288476b49d793ae1af252cc9d71dad08b6710822c948738845c947978f2e37da48bc7971bf1002e3cb800a819f033c6fb487b819e37e2341c0cf0015165643d8682846708cc2ca469d84661a720eec1dd0b291fb644989168d0f0ebc52144cd8d0e06da0d2c149034909762668b788157097405543cb878a0f2a32ac88b0ca914163f68504865f0cbc5bd490d982a2962484c7e5126624344844a3b8ffe28ea36fc6df16f1243e00f890e886310c45bc4b5f84722d7a1b3ca7d06cd034e1d880d286c305541b047c989a21f22369c6d316f52ade55b8b7a8f5b03641da81cd0f5928f656d8a51193d09260078248852f054414b49b194ce28f24d7c9b1135e190a5cdc50f0e423ad4527899314652026312880892cb1a8c4b242039782080a4b2c96504052e063f48b7595ba264c5614b318a1e) (ReplayFast.packedGroup 6 0x17f62118af28b4f29f463645719f0e3eb41e3869b0aa6152c11344098d8e2d6425d84088ac72dec5a18ab688131b54786869516a6102229cc71b137900265a08008895b2b744c884c0891f0adc331446d96f22d0c339440b904a28b2204c22713ce1b5a201c54b044d076e30381da86df2c0c7d684f90d8e0e4c25d8f8704c23e5c1b741c5869a3e0c7c982211e3616943638b5303890fbe7da84f883133ad430e818887ab1c54474439d8e5a1bf21cdcb79170e123c59e896c86a729bc0ff434f948e249c3d8434596de0d1c0fd846906da2d1216ac6a3048d0b3e3f4864081eb03d41a9894e8383121c2468b84811b3e0c1a2405780ae2de41368b6f011a01740e08afb152602941a7872311ae314c4d189a518622dc2126c7af0305071625d89e70305070602b8b7112222dbc046813316e6220c23687f317c20db4390860083073e0c7c9834d11d5034e30685a6811b2dbc5bc8057011a2dec45e82cf14060b4c5448b7309da24bc0c6878b0e66060c2dd8805026a17f42a18b8b01a60db4548881b16e106263d4839a811b2dc44888b6f16f2015c5ec85bb011a0b546348c8b031a18c42b981b905621e2c2a1818914c626742058cb912a50626069836d12a611b4445888d14122d22046c057011a2f645b78b710fe624445b9888312d606241b68be1026a04dc09c82cd0c4e18b450288528313015c390860081a72dbc1a7805d148a0fbc0208075043a034c25c84b707fe2e14257875881a7254c0fc89a71971015e5b88057110a2dbc0e2834700ae223c5bc839d031a062427684d10c72034c1264189873a1fcc5b781c5068e00045bb81c1070e12a402b888f122203541ea85bb0e72006c0c443d5859a11ac41885630b2e167c06a85bb16de0174166846b125e18ac31a84030a710e7602b8b73111e24443bb421b89da134445541c580ae223c3f98c2083130e740c441c196de0f542db8057111e133c4888b770cd21cfc0c687e512d610240e284ad0b9630b410d8953043a04bc1b684b701521e740e0440980ae244444785ef0e6a1f94482883b15361ed4204885115ba15c210dc0d50e722dbc02e82cd08d606e4497862b0a72086c201c395080515c62b88aca8cd3015c5b989110e4219a22dfc695111115c64478571153e1cd40ff43d580ae223c3f98add16ea305c1ea8a8b123a21443a543458fe2206427c85a1068a089a150c2a108f10f7e2d0822687373c34110c6a31e4612ec364885e80af015c3978b7914ce28c44d289a315ca2372087c04108460f7a065cb9d130e282202bcb6f0fe62ddc5bd860d12221c2c22388d5031a18c41a788f709520e1c08780930266029423c80cb0736015c150410f811a2ddc1c384a916f6111c5b7860d16f2240c5d7896b0196222c4468111021e28242df8cb90036010453181f917e20f7c03a85a3044222a4327490396ee0e1c2548b7b0c6213442dd8c6905aa02e445783ff12a516fe268846b05c215cc2d185be8197032c3918001138e315a46ac91116e6220c3bb418996de01742dd8423008222bc09a807507be0b8c5f0821d0b3e062425c84b707fe235247ac1dd1b3d217e36a89e710bd1b3636287b909761b3236bcb030dad23ae41f885e868b0d141a6883e9113089c36bcfad0dad21b63dc82138976279c36a8b030d2a3eb410986d789f2152a130c2610dad210e1308f9c907f257c36b47f192be3e72364cf291e791a8e79386c88d071a0c351400b80161a8a34fc69f0d451a567f086948d373f8434d454b9fc2152a3cdcfe30d29170e7f1869a8b433f8c2a541a39462068c519454786da250c2d0452d8136170a051c5470a26028c40241a58a5a2dca0a7c14f0349031e21784e7018d01ee03d8b768e0b077438246cb911221b232ac71b0f0905964218b76829b24fc32a4149829205340b2415582a205543cd4649899e1b2a270cb2509c112b632484ac8e3b1c743f84835975a2dca157c2af16e514ee6258b7289ab13545af40d3801a034a0e0c1c10a7517062e08b70902708dc1e5473394062f6449782cc8b67000c37388c50b462dfa2c7c0030dcd159e045847286a70db410242cd8b7623aa161c24517ad0ab6481849c83ef211465941f587321b1a0e4c5a916b107064978c350a71023647b808c817718b41a981de811b023405d416d96e6063456440bb8ffe2dc456b82bf107e20ec5638bb914fe2a044d28b9d11e9023605080bb02da2dcc0e0808d0ca20722046c05d16e6220c5b889110b661ffc56b82bf011a062449c8905068e30a2046c4e30ffe2dc456b82bf01662ddc2748b7311061acc5bc81b5051202340e481f713f632c40548939106a163a0e4c8fb16e107060b68b7316e2071447d416d96e2244427180bb0d6616cc0c680b303ea1f945bb8257058606d461684eb10d2155a05dc0a109c62dbc5bc85b316e205b45b9857319161ccc5b98631031a02cc5bb84e9095224441d7872f03921fd40e281c105861c5c6118289059a12fc32586450ace2404301894300e2230c15680bb12151cce3b78b7316e22444399865112311cce5b880b316ee244439787331416223c65f857912d61caa0b6cb7916de299c30d89f102d91dbe3978a67157e28c2339c6f50c79186e5b7872f0ce50936269876f049a260a1a1c3870685162e04481b4895b162c30d84ad03b51fc63f888128eef))))) (q (q (q (ReplayFast.packedGroup 6 0x1f743418eb5067a064c7158bc113ae009404f8d2d16de36cc5bb8f050c42098c1cc8aa716e2367c5b98e010f1617341e18477046a3af430e82151e1e1a4436483c316e22d545b7858d099e1884553878b1b3e0d347158d2d0b523ad47c18d171e861c844f385df0a063b24294838b1f0e210c7c98f971e320b54331430f8b1a0ebc1c1841d07d1098e4f58b708327009447b8b790e420bc417582db075e027c5b78315032632dc5bb8a4912ee0a141f8898b134a22ac19c8963066e10e20c9c721000216341d78b6f0c422dc41c387e5122a27ac5b9890f010a0a0457a83e3179a1d9c255809b0326311c139812b167e20b201fcb6f007e12ca10acdeb0866295c3c58214844b16fc3dc421780b20c2a0a0cdeb1a2e1a7406786730fba37cc5f2822d1d92265c782868304be26541cc8c6108a20c3c509402996de014c01f8414804b00940a084fb099e2dc40148225075e19241c3858d11b6072c0e6862f02f21e0c10b823707ba2de210bcb7916e61c543f48a6f14ce2fa451686f7042e06b44db8a511566098c19881f287bb1c542c683870c42299c51689611566122c42d8b4f012a0f72112c029149e2fa45bc4029804a050427d8b71099e16c45b78697075e19241c3858d03960734317878316f226fc34d85cb13d600a46578423094e128453a874b0a46149c112469b804a050427d8649039607345b884cf0f062dcc4f54697804a05045b884cf15ba1a9448a8cb511b515c67c98f8313ce2c0c2b88393195a0e2a28fcd1707260e2c2df851e8b8317345f28bed174e145e4f58e00825704ac5fb81b885b3268416c44fb8a2e00943ff814109f62dcc44d8bda8a2f0dac5b9873316e113ee26787ff0b621c8431083af0b1a295c51d8b7109f60f4c5aa8c1f15b2177c5b78a09047e250c6438b791462083c36786d709690b6635182130d360b643dc414182820dac5b98b7116ee2de4177c9150e422c2c44b82ee878f0a040e882e682832ddc0a0826d16f105065b88025078e27ac5bb8a4916f205045b78b73047a18c419b8a790c1e133c1d7858d0dce00744df8439188d05060a08b768a23255c28b814508d50f1e5b889eb16ee00941e383f195762ecc43c81fe80532dcc1a0858d046e20643c6851100510f1e5b885c116ee1fa45228993122a25341e38b7916ba215455083f08b832ddc7a18d170d3a37ac06786730fba1a0c6f98bbf04be38047048b7307860d347818f831d6a275c1cc806517da18745bc8f190b4a26fc36287b90f5212ec4f38f0d107e3c8c1c98f87108615c20a0c7e50e42177c5aa8b6882572dbc0a0812a88a33af42284511814e0df446044519d923b4440d442d94ba299439082cb11e624cc48043dd84ea16d44488cb4804b23dc0124149862621d2012c3dd12722de40a48d170d3a37ac06786730fba1a0c75a833d0b520f7449c802516f23ed47c18df31b663d0c390855b1d921b047c9834d06d63c645b88d9f1bfe17341fc854f1c12226444b822d14120bbc4cb89cb1e0a2d1c6048d2d03121b342df821882932dbc389814916e2272c4d183b28857302c36643dd804a2dcc1b5c36b16f5085e44f821687af2c642154025804a2dc44f543c78fd2248c43185c0872f1b9c4d4845483330f5c1ee8510804b345c6f58e0116e60f0c3398df31c1200945f680659b661ec2012cb71004a2e044c9886a804b2dcc3fd860f16e21fa42e68deb1a2e19cc6f9869d019e1f745df868304be1af47008b791f6a3e0c6d98eb51d7a2e4c3ed802516ee3c141c3861d069a13443e48a570ab63d0c6cf8f190f521a8c78684bb1e461b244f3883f1f2601945818f2f1e62146c6598fad08a2287c1408697078e3e1c1c5868f0d16245439086b51b3e38045b98db31a2e2ba4576819913961a14696842d072d1ad635a8b0912922dbc69685bf072d06664d38aad07ce1a9c0cc46b5958232644d3848a804b37ac68b86731be61a7406787dd177e1a0c12f87fb16e22de47da802516e608f431886b50c1e134452b87c9069a29242d28eb51f061f7c5b78c47066e3d0c5a489a7096a0e3c2a28383176211647818f191f26019235ac7e9183e2d5439088a316d114e619c8c1e804b1fa4577899d14c61ad429c80248ff723dc6f58d170ce637cc34e80cf0fba2efc341825f0d7a20947828399069a2de47da8f831d6a18747c98f43062a1fec34d482591ee2de42d28deb1a2e19cc6f9869d019e1f745df868304be1af41a68fb51f063ad475e8b930fb621cc7c987a913421b1c7a182131e321ee23efc505129222943ef481b8b522d6240ccb73068208dc00f8021066e2f24575480b8a9a1a2a3f8cc0910d91f6e2d48b468f7f23440dd422d983a317c11647b58fca2b623d8cb711b3e173460a47af8e421df23d1cbbb1e1908965b9823704491e362c68b73099e1e2414646b785ce1ada2aec7a30ab91e2e2c689370b8a1e340144777926e171442943f1856e0fc22b8cf83069a15c23a5c6210b1a202a39fc1ff065d1cce3f2826a8cc73eb433146b78f7e286a249c6b70416124a2dfc5c50f4623b2130c2610b7d1cb656b87e9158d13de27b8594886f217421b46d7814a0a3221bc263036d07b61308f8307163e1c4218437138617e447688450b8a07b234dcf190d463c8c36482128ce71a746534669922e2272331c83f0fb5181e5bd8b43156d) (q (ReplayFast.packedGroup 6 0x2ddc31080bb16f6134452b80250b7611ac46281b902de0e3c191853f16f2017c02e81b316e502ee036871316ee2dc43108025017602543a487f316e6313415381c5051a2de403989d317d102ee3898b710c4216ec23587490fe62dcc626818d038a02ec27684d116f2299c4908639125e31041e540bb8b76295c39c81b880ff07640dc4077968625b2036cb77004a01b45b88915070e2dec5b786210e42247c05d801f0042069404a8b7116de1c8448f8b790c42000403b8819188e2d0c4e9849500fe0d120d2cae7035e08fc5b9818d15d502ee5b78b7b0e42247c48a80bb16f62dbc5bc85bb00ee0db4660892118e6008c52b84ed043618e44098b7281772b9c0d7823f12420db463a838f034a31bc0dc407780022dbc5bc8c7505de295c10d8b65034901b6012831316ee02ec5bb8b71122a1fcc3908b6316de13443108a57070e01742dd806d042e06bc5b98ae30c6202946608c7680db2dbc02e8c75071e06e4033806d00ee06bc57140bb96e224543f9872116c613443108a5709d22dbc05d835f17ae2dcc2248221037e1aec1a3800113ca0bbc353836d096e253c4b08306842f2ddc31085bb0d760b6c10b832389a22ddc3108a57070e214c14081b9071e105c17183bb0d7d0c4e5b7802516e21fcc453831316de2ddc5b887f3114e2454268862114ae13a41c386bb00020bbc390836d0972321c25b89610d7e06fc4f286a7060e176c2f4807b05990c4e3f98b55122a134439081af183e05045b18b7311862c2407c8788860f09141c384d103ca0c1c18489d50f3a185c55c81790ea90bbe5b7805d18ea23bc49542d9963e28f216aca291399098e6f58d9f046637cc115826283cb0c4c0f242639bd631844e0424794ce0f520e4c1c905b1088648a87f3138d086602787f3138d07b66f58d2d03ba37cc7048b6f1a2e07b455e8a43000a125c2e28594842f019c063404f8ca2013a0f6c1dd1be6345c7048abd1486211427b41c5847e08dc1f641939a2e1a746f580cf0c1208545e0825f132a3b245b983c31c0234b40ee8df31c122af460987db1d6a3af43d489a10d462dbc7868f230d92091c36a8695044e152c27c8fad160609bc33d85bf0d1e08ac405414b928a31942e3406b890228dc3558b76809f135c53540258ab623dc2d48eb51a2e1a746f58215019e19cc3ee833d1be6052c5df89d71d92265c5a3806b16e6380470483c3004a2dc40328bed0f522884027871509863c340c9404f96f22dbc47b85a91bd6345c3398df30d3a033c3ee814b177e3ad4764899716e60f0c7008e0900ca2fb43d48a2116e217346cf8215067a275c5a3806b16f6183c268823d024a3d0c3188a57004a36cc3908067050207b45bd860f09a22dc45b7891516e608f40928f430c62194400082f71f6a13540e28b7b0c1e134452b844916660b8c01a804f0d4e231c16a8cc6838b2ddc7818f0d038907b67158afd0d163c3c0f683af196e10e41b68481146e2ddc2558af483db3ed478c81ec83ef28cc14289a70871064e5bd83711f6a3d0c1a68f831e323e4c110414b829626fc5bc414b96e2052c38a8949112e2264504844f15c22de20a5cb71004a01ac5bd8b990c1e134452b8b6f1272052c6ff81250c621c8439983f900ce0bdc44b8899050213545048b4914622ddc1b6844903ee2cca0a5cb7911ee16a47648eb51bd6345c34e80cf0ce61f745b885cd1b66367c2a78df317ca08b44cb8ba70296085419e86c1168e00940358b7b03263c647da834d1f063d0c1778f051f2606220fbc2e3042d07b66968b6f1f061a8c79184bb0d92279c0468f87072607dc28f41938ca21ccc5b8414b9a5a2dbc68b8bed0aba0862035cb7900d61c545338b7112422522035c06b16f1050648a872108522822035c31500d62dc2042c60116a211bc11a89ff099501ae0c9802500d624543ff8b6f16921c8452482ef134e26944d181ad0c020a145b983390a7229943e2890910ee0bc401f80851032176c2f285d514f20e5c13181fe810b021427681ff0646132c054828d13661e2415182a90d9e052c09885ac810b186431c8b1f16322042035c8f70b523c147648eb51bd6345c34e80cf0ce61f742e68d2d1b662ddc6cf8c0d1be62f9411689971812085419e86c10732188448a8025069a064c7da8b6f1f063d0c4f58b73078617043d48f0d00d638ac2bb82db05e20bdc48780850a02135431085e50bd213a40c381b505c6016402785c910a6231c35382d480d73c1447b8deb1a2e19cc6f98d2d1b66367c60689eb16e60f0c2e087a91e1a1c847a185a91d923ad434e80cf0fba17345f2822d132e302410a833d0d820e6448a81930ffe0d347da8f830a9a1a2c34886c913ce050403589eb16e600945bb862105e20b6c042890f078638047a188f70b523c1475a8deb1a2e1a7406786730fba17346968db31b3e30346f98be5045a265c6048215067a1b041cc891503261ffc1a68fb516de3e0c2f285b31e321a8c347851f097607b2035cb55183e2b642148a09161224cc4a084c109e62b447c9806a82833ed47c9814085ab168c65a406b80d60dba131cb730682071c27685db0bd617a42ea8b0901460ddc265833701520a0423888bf061508d654581ff0e3e2da210ac0cf0d05064e5bc8b710326085439087ff16aa177c5b4421591ee163426787ff1a2e1a746f580cf0ce6) (ReplayFast.packedGroup 6 0x2294558422390ca1a8405742218fee211a0a5c9250d4a293c0a5421f8946133210dcd1716de34ac4408594842f2dec10b863884272dec53e863883933c643518b791a2e072410982250155085e62a861e841b2dec0ff85628393265c75e81c883fb302420441c99da207220ecc44f036d070e3018627097d06ae05d89e6832724e4425414b8db20c920a4c99310d505065278993028228ca0a1c39317a21b843cd82270b4213e41a68fac82831c6c2e940bb845e1b22046cf190d450216000877280ef0aac3f5404d96de299c376404980ee2de2012c025137e2de2021c6c51f060d342d487f0804b0124012826d16f100960268b7b09a20094024804316de183c52b8b710fe624545248721169206bc5b18285134e2dcc57180a503f1010e024802516de29240268b7b0c1e134452b8043050a1c82021cb6f068e1aec5bc8b7b09a2183c2dd8c7507221cc43e081fb05de010c0a28143084604444f28069058617dc323811480db006400d81f8809b2dc4024806d16f20094024826d16de017452485bb0d760d1c02684d30bce2d24623821b134e31d44778b7318ca14ac11b843880db24543908ae7085222945b4404f86120522026c025009209b45b7834700ba29245b885bb009a15dc48a872116920d7462387f30792262c4d389a511de052c19c808514ad013602680250d7601241368b6f1e3234b42d28a491e86345c34e8deb019e367c11987dd16e216a41a68ec91f0625945e086c1009e006c4e085c500da098c1158eb51d7a304c3d48cab13421b143dc84bb13ce20fc0468285190e1c7c38d89a303fe0cbc2a6868b1e1e3c8c2b8404f804a1aec024826d1e320d347c1804f003e270452b86250c423c0c7c982cd125e18cc1f882351f6a1c6c50a886f032502361368b6f0b76017421182190bce2dc400d806d003216947a18d170f8207e41d782e305160502027c26d16de0d1c2dd808d0e3e1c8c38d82ef190e269c4d18c730e7e2062026c025009209b45b7834700ba292430784d114ae01342bb8b49188e23bc4d381f8809b00940248b7104da183c2688a5700da3ad402786bb16de01746968d170d3a37ac0678d9f04661f742dd834d1d923e0c5e0899701761714211826304323af43d485e713420134211800316e209b40368b6f00ba16947a185bb1a2e071c0b68235168605041b68c87134e2824514841706c2123a05dc02500922dc4136860f09a2295c5b783470d7616ec046871f0e461c6c0ff82ef096e12e464389a71346282463981fd103202ec0bc8b60809b06fc026414196de3c643dc89e70b8a000c2d48ec90d3a033c6cf823312ca1b043ee8bc11d6a265c5a38fb500ba34b463a87c10dd20e540548dff093616544228afd0d163c3c7918f9306dd02ee12284d10c1e144c4d585410a86276a046c26d16de0d1c5248977050a269c17784d90e6101b65b78347080e291405d836d05dd01ae5b981b7139e1f341bc40498092345c34e8deb019e367c11987dd1be62dc4036870313823c147648f831e8601ac3fa808d00d600940248b7b09a22ddc35d81c30f060bda046ce2b12ca2f040d78ad90d822dcc70083991e320f0c1b58e0911ee160455e87a91f6a1f5c78686a31e4612ec36489e7011a3e1c1c5868f0d162bf42a68af10b8a24fc6968594822315042cb821e80d701245bd80250b7601b402a842304322ddc5b8801b003201ac012804916f616ec0368055084608645bb8b71070e1aec48a80010e4204443908b7b0b7601542118219034a05b435f84ab131628cc4d2828682232dbc02686bf089212ac546898b14662dcc4d281aa80d724543f9872116c609ac56c8b7312862a3426a8c39089224fc171804d16de04440fc404d85c60132024cb71041a1fd40248b55028201ac64d8b7880d73b247828d170d3a37ac0678d9f04661f740248e2b178237cc012806d16e208340d78e011c122dcc1e18abd0fae1c0c4b286c107321fd45aa8141183e2b647a189c1003600641a68f8316de34b42e28c8704563c640fc893d0a9a1a8c1d785830f521a2c25d8f0d0d221a3c364867b07163e1c421885104c22c245294049804a2ddc0368b71041a16ec02a842304320e1c35d81c3179e06fc3ea821716f21c545bb808f038e16ec02a842304320e1c00d80190c42299c0ec8a2d07fa2fa45378961009201a40354049934e268c4e9804903f21cfc08985970b3e2dcc146818d01b618d441a421796de179c5bc80bb0e42085c03487c107520db4660804312c20f9a106c02516ee2dc40368423070e01542dd8221004a01b45b8820d0a0a25244528a0919362de2106c0010e421aec2dd8055084608645bb838716de0d1c0d28b79042e01a4097820d13d6318a110c1af122a1fcc3908b7312022d540c68943028208340228851109e1c7451981ff1092294a10cc391075a105a10bcb770c4201ac1e78a59128902ee2118055132602ec64383af06e5076638a83fd17d228b425589a70d7e0c043ac41a585c62f1a05dc99310d62e02036c0bb16f6345c34e8deb019e367c11987dd1be616a40368f051d92009410a8715034a146c45988f71d6a0cf4360839903b2166c1b541d996e224545bd87150fe62d8c5bc88f71d6a299c78c8f430b523c141a68ec91f062dcc6ff82190dee24ec1108e091f6a088c7c98c1d042e10aa0d2c06d0e2a))) (q (ReplayFast.packedGroup 6 0x2e6478284ab023e01945068b710ffe2b64610888d15ae1ffc11082bf1072136a08fc4d118d228c478c836d1b3e2a0c08f8fb5196e15fc32586450ad22bd425a8af7083e0abc3ce411f9f063b242d48d170d3a080c36083991d6a21ec44e8bc1132e302404684bb069a2de47c981890306094c4f38225045501be25d85a50499019600380251732082410b81ed0ca22dcc3188a7916e23c642d48d170d3a37ac0678609042a2a0c6f98bbf04be26547648b790fd2098475a8997168e38047048ad71b3e3d0c7da83c31f260bdc6498279122a17e42cc86c503423c1460487b913ce09f40a18f231e1a1ea45f680650b2a05b457185bb031a30b4696811f10d201bc2ab825905c506865b889150e42001c5b9863114f20cdc1408033149206840fb8285134e0014185891b00b21a9c10f845d033507b60038b99042e2dcc3188a791a2e1a746f580cf0c123804019820909d216a47648b79042a00947c98e2b0ffe2f0412f89951e8623dc3908eb5132e2d1c5b88ad70b9a0cb448a8d2d05ae0a046cf8c9304f207b42fc85990f5208ac510854d011a1a2c78780bb13ce09f41438f191e450a1e0a18fb509c632dc2bf85690b0230bc0dc83e308922be435382f51195085e00382170ca22dc4012826b8fd22b5c49c8721122a09ac1fc8bb91132174c13dc699074a1f9a135c9a3134a24e439083b282832b540a04261888614c41198a8117cd08ce5278548843f184c09281870e19085e0d78b70841326fc5bc41918892061a019c0330be600cc5bc802516ee2dc44838a4916ee2dc456b87e90e3224e43908c9307f2245413c8197112e06445968a0918762a6443f821e83fb23dc75a41c996ee292453e8b23142a29ec4bd889f129e21e40db869312b906c644b8b0e83432ecc43c85d2832f2dc448a84f50d721ab20c8c7bf16ed04462d7805188820442019c03316f100fe00384d104c21dda019cb710fca2ddc5248721122a001c5b986310f8a2d2c13686010ba20a145198a5d14ca269c0198a0d000206a401f805109a231a4235860f0a261b9c0bc85a30c9e06841a78b2f06a101465b88b7715ae2cd40d0403396ee1744524872116e22454012805119262d6c0fb82b7000a2542018c4d116e618c45fe85d7035200cc1704007800e2dbc0188b790e42001c5b78b7b14ce2482018c94916e1001e018802516f629f45bc80070c32189410b8b410e0e2ddc6488b730c6e07244df815d11ee1c840d687ff014206c4566810715d229dc1d78acb16e224543be81c506a225ac406894314f2014463b855714361a9c14080530f6e0f8c10c8a090aca15a42b681c716020692050c7ff11e62d32003c031004a2dec53e8b79137e22944518a0900961c84519892114ca0db41178b77047e07240ae81ad19222dcc3ff80a1085a0b2c47982cd16e2324c5ad835118da155c45c887f075e32dc2e5874d099a1b3c21c8007037609ec497862b0322065c027890c83932dec58b8b390c6501be53c806e81432b345748aa8808714d4085847880632de45bd803116ee1b8c5938a030e4218044f98b04806317cc5b98b7b0086244c4478b7901422ff43ff8b6f10ee0e1c47b87210f9e09940bf81ad0f8a0bc44a0893300fa2dc43d5823309da2a2c1438b7b16f20c542d48ec911ee3ad468b869d150621ec34185f307720cf4360888f008602845fe8b6f1a5a244c3ff8265128205fc39081ad126608cc27681c9132e2d1c5458b710f56082451785f90f9e0bc45b987c51e860d3443b8f831f2615a409885971f6a0c1c1458a091e0a1e140fe80a91da211a41468ebd018209ac6d987c1006212e425b881e850f0a1c39081ad11ee1ffc55d88e50d0a12ac1804287860e28243c28515015211ac23489a7159d08ce5b887ab0ffe2dec4478619164215641a88ae903e63264119407d96de2dcc052846900fa0a320e4cd170d3a2a0c1dc8b710b9a367c1c38791039208aa135cb710b9a367c1c38d2d16de38045b98d17015607263108c6f050d010e5bd8b7903922dec0218c0e83932ddc1698a0313fa23345bb8b270dc62924582826b13e630ea021cb7105b62de41778b731c021734050838712262dec44787ff12d62ff4696834d1f063e4c68b869d0e421ebc48489411e8623dc18a81ad1d6a3b242d48309151605fc3d580430ffe163447284ab14a20c02021cfb5060e0a2c5048f050caa02a46cf8a83041221ec1dc8683067a1b041cc81c90b523b2468b869d150621ec34183b9067a1b041cc8b79145e17e46cf8d2d1f2620ec3e0849d1e32311c3a680431a86265c1158790839336cc2a78705177e265c60481c886131ffc5bd888f0c322c8458d85590f560d445748c99103a1382183c685158a2ba45c3430191b220320bfc17f16f50bbe5bd8913131e233430342db96f62dbc4428b70851f1b6432a828f13a1088e492822283432ddc3718209145e0682166c01910310b0e460864885570ec42aa428b96f60b4c59389a3134a28245f388930caa18044ff861e850f2dc43f489251a8635042cc87a70f4a1eac104426b912a19544fc8b0484432dc4492822082d72dc4492871514ce29bc1ac8a2d12c226dc55988d902d5098e19b8c7683b32a2c544835914120d640ec42618b32168c104423382f213820cacb710fd22dbc38a8a671686251c2188159009a1adc0ca422f8e42) (q (ReplayFast.packedGroup 6 0x253c56584b503a206ec04a84cd0e3622841fb83170d0a031c3ab8a38806b179c0da8059006a0f44185841706da321c1ca846d1411022630686490b1a0b0c0f089bf04b62bdc22480d708a6148c0448a5a81470b14337409596e21c7c13d407d94e211f203ac0750be501e60a48b8080eb00fc0128b79011a29f444d80c7015501be51d803e80c700fc01980070baa17a42f285db0bd613a403786470c9a02545b88387124a04ac051814116e62de41a087e900c62dcc1a08b79023e029406c828d00fa09b403c406380c62a2c57f8b0903b201d45048655051e02fc0548179051a11a428988c5018221c203aca8b15122f9c0ec87e916e60d044928c87146615ac04d80bf021a24943f3869900be1e3c3b682050a8a049a031cb71007e001c031806f02821fa45b9834100662de42ea85db0bca04ac0518095070e193432384e90bd617a4140811d134e26944d18893006e071c38d83590caa02a429d828d0bce06d4234805901820c2c1b684b707e6258403a8482823b018c01f80070baa176c2f2812b01460a0404f806f028217ac5b88b7300660d042748c870982057c2d180b90e722bdc02984b508260ec429382b30aa904360ff8655051e02a40bc8201118902fe17984d50fb101d608e89d4806f269c1408a0905ba063c402829505660a642a2846b0e4a12d40298037096e043403a80bf0f39050604a85f2825702545b88925000e01bc01f809f0bd629f4592822115ae1f0c5bc86cb0fd21cb42608a1b134620cc449828f0e01047e5b9834100e2062c2f3858a815729f4390815d0ffe06b408380a0812b001c01f809f004a29f45b887e90e5a31b44d180ab012a2f9c1d387b7023d025601f8007004a027c53e8063012a2de403780ab018e0b342f28b710fd231b44d385db0bd6061456b867d18ee007425a836d050214c43968aed020e06b44b08a3714a20d445c38923093a1a9c3ac411f9066286a063cb1716722c52055c06300de0254166803f000e027c0128a7d0bca00cc5b985e9030e2dc43f48c6d134e176c2f5818515ae19f463b801d096a12dc1b6828114ea0e541a085310c9a191c583863d015205dc146872501b600dc2cb83e2812b00fc003809f004a29f42f585db0bca17a42ea803316e21fa442e8ad70e5a041c636867d15da269c51489a314122f9c04a8b7110ba268c5f38a0914521fa453e81d30a662de41ca8b4312f62e5437a863d079a2c7458b852d059611f449184f507b502565bc80ab12f62e540d6809500f22c7458b80c704ea0d4444885568157018c01f828118e62de453a801d16861bd41ca8c8509690236576863a80df00fc607803f000e027c5bc802514fa1ffc3908107035a01bc45188a5141232545b8406f8e42057453085ef128224cc18e88f280cb228c452892114120db40258c7e80c726fc5bc40518ca21cca022ca63133e28c201fc03f000e09145b8803f008a009411f87f3184100fe022803f0066001c2688025053e2dcc2f940458066001c022803f00a22dcc268852080a3001c0228245000e00cc01f8613180611245b8804509d20b0c1354045807e2dc40d7836b16e500fe01980071a2e1a74032811f17be1944323864d16e205045bc85cd011a06242ec84491b3e2a0c43d81a10682014401f804500ca17ca022c89d17821e442bb854f05ee01146d940518066001c30684d101461fa41c38925149e264c14b814b0d4a2b741238435046612b443e8a95060a253c5f3819d02f215142de836d136a08a40cc812b084a0f043b1841b096a026c3718527054100fe68b869d000e047c0a0808d150621ec34185a91d923c645bc8f430ca23ed40328eb5132e07b43608b4700de080c700808d0b523b240328007023e345c019814103122a0c34e887b0d063ad40f686c1168e06846cf860d09a21764051844916e217343f48f1916f20e1c7c189251e8619447da864d0c8e2f7c17c82f70e4201146d9803f0066345c2e28423015634b4464888d03ed00fe0a186c50976060c4f387b91812130c696803f015501161a084e909a20e1c2dd8573037e157c0288543043a018c02281a5170a096425084fc840701942f941f7800e11245338715139625844d38725006e0f9a0f6c33d0be622720d0c06516e617ca0c4c033023e001c0328bdf18f62dcc2f9408d937e2de2037cec91d6a265c1a68f831f261ea40c48a211e0a02340374143924a146c476846b0d421e3a0a0c06516e22494003811f1e8619447da8bdf00663e4c68b869d15ae1f0c0d08ec90b5213a45bc87e90b9a05041118eb503da2dcc70086311b3e2a0c1108b5b063e07cc43d889d0bf21a9c4348683067a1b040fb84490bc606fc0c28f191b6616642a78791132e2d1c362820302a61c6c0a18b3508ba118c4bb82b7134e27bc1f3896f078d050e7828c090f72279c13e81431e463c343d480ab177a34b2101c007023e19440328b7100661f0c56b87e903ee1124492831f0d4e02bc4d3872500b225f417b41f7800e047c3288b7900ca2dc40f68b7300662f7c63d41bf8b7606340df8c2c815f24940578bb883db1fa456b89250f76221c3448a09015f174c38f86990fce20f405741a1823e001c5b88651059d05b644689b6828308cc38f8140823f019400380331a2e38ac59d87ff16e62f743188d2d16e217342ad8f4311ee283439089771466) (ReplayFast.packedGroup 6 0x89c2d080ab1606279c3dc8c09132e1c844c786690f22052c6cf41a196922dda0ceca81064d06665bd84d116ee06540c48b6f068203345bd8631033216f45498c690e7205840618281056201044a984690152029c1038a090cc206743ac419996ee06245bd8187122206545b78341019a18c43ff82510e42263c0c28a93050206644d289a314122b941038779015233142348135027204dc15881610b5a0e3c1c1811a833b0b8c1ff86ea83332a4c5bd8bb9158a314c2d18a9110a506560c48b7b0ca218c418c418996e617ca0c3c4af0b3e191c0ed40338fde02fc06080328307043c37341459c022dcc0a281d6809b3d0c36087d700fa1ee402640c393262914061816682e304d40b8404d897601320b8c04108462e220a4c3af0b1a2dec26b8651029221020b6c83102c1059e3f48add09a2059c562416b981a03d20b3c5bd02c105760938b9f02b905864dd80b882bb02ec02741598ef22e0439a873703fd052e6038c0c82932dec0e681cb05120dfc1ba4145974a36cc5b88d9f0b9a30345c74141941a2d22005c797001504ae4158916823f292451b40f58dfe075c6028a4281d320bc3818496818f1e8c79140958f7202ec2d2811e8113279c044408f8e421b64638408984fa036203ac4dd05c60a24387404d8daa279c026404f8976279c004404d9606028c05580338b42089a018c979011e035c25d8f050daa1694063402f80ea2a940444009960620fc04a80ab0805001e0188b6f000e0024017837116e100be0268007001200bc5b9803116de1c545cc8a0b16f2272c53789a300662dc2026c03116de2ddc1368b78806724545b3400996f200240188b6f14ce253c4d2802594ce1c54464814d02d900260188b6f01ea00bc0038b730c6208f402782eb09921ffc01286410b5200c45b7826d1e0a380468b8d2b11ea37ac3cc869d10f622741e18c1d11ee3ad4764899718121c4c49f8159009a1a0c12f89951e8600246cf8033043605845f68cb301d103d61968b7081d3203c07a80e8809f00bc5b9800906d500ce5b88ad7006500260188b6f001200945378715145a268c53e87ff020e013a06bc979173e049c05d80d6823f3c145cf410d871e046a081c7f315b100be5bc802f000e040c04f810d00622dbc08f8031005e065208fc025070e1634324880107fa05aa081c03116de1c540178b790dee2fa45a18a6f14ce28b45288a291346251c52a800906ca1d3433b877f1052040c21387cd0cae234c45881a7004a041c378410d96ee00c45b7826d16f100ce5b882e7194a06ea017c007005e138c086803116de1c540198b7914ce047c2748c330256001c08f8b790062043401784e300660502095c0250c92096c095414196de1bdc4a38245071a2dbc533871517d20b2419a8b5a823f047c5bc4033806200cc5bc40c19f520302017cb7116f200c45b7814116de299c0174141804a2c42095cb6f128e1bdc65886230f9605c2093cf19011100be49d83f9005e0e7453f89ce823f2ddc018826d16dd047637f822c821b04340188b6f000e1944389893b16f21bdc3b78a6712020cd451b410d821a00942f9410d96e209aa07acb9f035503a64078b9f1e863e4c07a80bb03ea03a207ac71512d218744bc8f05101e292451a8ec881d309f41de80d8805f24ec01740d78976279c06b40338ffe2dbc38986150aa200ca06ccbd10dc2028c11385a1069a02aa063c7b90146279c063822681af2c0c41f80bf01560f7a063cb0301561682060cfaf0aa502fe7d685c281573eb41f740a39f6a1e6a04acfb50d29023e5a386a281131b0c351407d87321a8a03ac6c30d8d01be5d4859280cb224418888fe80c703a407a403f861e312201bc30f12e100d61eb8b76801329cc00440338e2a271c3a889b08063001c01a8b73006200cc11e8b7900c600dc4df8cb716e6172c1a085b1075e13a42718631059a0644131843911821eb425b8585053a16242c880da806f00fc0038031006a2dcc11e83af0c62303c01b87210ffe009453e8b7107da245416b8064806f26fc5bc4031800e00cc031803f006a01bc0128c0f09a22dcc318823d0e122dc43f4888f124a09945fe872100020d040ef844918d2183427481e500ea02a432a8031151607fc50481bd0fce1a642aa85a3069100c601f80070066018c0378025111e00d43068b7318d208f460786310682077c0008bfd03ca01d40548655035213445b887e90ab600dc01f806f004a001c0198063006a303c00084d116e618c411e870916e201e42248341070e13a464380f9055600c203acb730c620d040d484d10f8e314423482a304d214444628145140901be01f8b7916e21fa453e8c6d15ae2894083872d15da268c027ca7d0e42057419c81ad018e028201ac0630066001c274806f00ea138c1d785b116f2022401f8b790d96001c03a806f00660914309803f00c62dc442e83af09c616c456b8b79168613a44df87e914fa023465b803500ea00fc003803300de2de44df8cb716e21fa4122861310ba0ebc2d88ad71686071c22480d7011e280450485ff0386021c0548c870c5a12d40e980b51122013c517890d056e01f201ac8c10b0a24545ad8a2f006a059c04a8a29134a268c4bd8a09018e2f9c21b8b1d0dea14b40d681bb06a2067c2ab836d09d609d405184b4812b2dc43f48a2f16b629f44df885d190e)))) (q (q (ReplayFast.packedGroup 6 0x2de4577820b0d6214ba0accb7b02a61a02060cb73078638046f586a9019e1824060400f8396003c0098651187d0196640806482a72d0c5bc41459d6a16a428786c082871f544a581b4828307746d985cd02d504ae0668826823b24e45d540d9932e0252060c1dd0da102fe1208b2a817337ac4e0822c816f37ac35480cf174a1f746d98b711b3e1734606811c815f1c8448a8ae68157303461e8d2c813b02dc21f407d817211ac2de89a90e5a1462019cb03006501ee47b803080af1f5c5868c08808b36cc0554033817e1fbc0604031804a00c46078b7a806300c45b98025032500c601280570af634b40958ba51e863e4c2d48b9b1d6a38ac5b888fb067605145e0896913ae01f47c1834d006601140ac8b791e3200c2022c80f0ab63b22019c07d069a31a47c18eb5004a2e6c71580570af634b40958ba516e20cec5e089d711f60514488863116de01ec7a18f930b521ffc013814705622de478c809d16ee3c0c2d2861d18b601143dc84bb02c23c8c36a8b03072600cc44780c5153e050c4b58069014a06d405781cf173902762c683af09a218c4254844717f22bd404e8af709161c5c3248543055e266a03ec0250282009402b87ff16e22b5c48887c302e615ec46f804716b63ad45cd8e2b1a5a04ac5d2833b1782275c47d81451e863e4c2d48b771e0a2de430e8f190bf201f43dc89e704fa054c0228f23072603641d78928808b201c0224153804a303a060c0c102b900ce7c9834d0065027626b858d068608a404e8288808b2dc43f2804502a62234467416184de3c64791407b80f600945b988830ffe3082013c0270fc505762d0822680f701ec012814082b300946074143911e1f944888c230afa25ac62140c79496084203dc0250af62dbc5bb80c716f6095c25484e900f631a463d828104aa1c5c087c2e31169031e0128c0e808b2e7c4078ec90e420112061cba30b522e7a050c7270efd013e4cb834d1f26203c2d4804e812b316c604815c81272dbc397825c80df165c210404987262e9c0634025804a2dc4488806f131e1cdc39a809300921da45bc404996e22444012898f0e6e1cd43f689a303fe22145b787e516ee12a402481831585024e5b8806f1222263c39b8735041a2de203ac651058501be5b9802516e2221403a8b6f019a01bc4a9836d13ed01be5b9802516e22214549806f18d20a0404a807516f218c45b780cd0186134459387e502c211ac0dc85bd17de024c4aa8bf303ce2dac0cc85a313522b145458a09038e1b740da84b1116902565b8806f16e60094442809516de2a4c31882510682033426783af0b62194465b818518e60ac4140805308d2086405382c280eb02845b8802500de22145b78b7709522dcc12b8387152618c406684d118d20a04087872100ea254c66088ae80eb05842358bef0126255445a8074821f00944428a9316de0334447899302b2059c47c897f12a502865bb8b73004a2dc4442806f021e2dba04ac9bf16f101be012806f05a627f4544891d14062de428e8b6913fe081a037c025111e2dc44428b6f019a2dcc54986d302da2de40bf806f09da18e430c8b4116421c840d680a112121d92037c0571b66367c5b885cd004a22146968b6f0b523c145b98b7716f212a4369888f019a2a4c0b68387012a3b240378b31132a05fc7c189110fca3d0c78c807d097600244f387b91e5e3cc450c81950c4a1c843d781431212250400181710f561ff42fc419596e222145bc84a9111e20c430c89bb15122a2c14087a119662474020895304e233043ac406f981a07bc411891700de1e4460481fd132d05b60b68b77164e0c6c41880ae82db16c41d784cf0b1a0e1c34385fd0c4a05b2087c257185e03142dc409395260d0426880cd080a10040538a91032a0b8a024cad709a2061c56e85a3019a2ddc024860d070e2ae40878a870a8a11ac158809308f201cc244824f08d1067631884d1137632240b0404996ee0e1c30684a909a2061c2d18975021e2bdc54383850a8601ec04985f10bc211e4589882100e61224024829b06662dca0ccc0c506fa197a0c1cb7709d21944161844908f5057625d87b902b905f625d815d93ce00267c9834d0011052611a8a4907ed02be26785b1137605844a9836d0cc2291401b40a39812057204ac7e915de2674186873b0146306c2d18a9307f6043c0b0880905c1013e4bc8127012a013a051caef133a1ca41a98ac0811f2a245458abb08150096047872f16f2299c0128803146d023e5b88b6f014617cc5b98b7b04ae0d040be81490ffe13a456b818305ee1f8c0da853b0152023c39280ae83072dec268852082fb028c5b787ff16f613a425483870c1a13440cc825104ae2a4c318852118f60bdc5b887e3122206d40c584eb02fa05e42f98be301521c8447b808f08b6060c3af8754833317cc5b9419588d625520a4c149014506265bd825708ce094432885b9002e1e020a6c0590d5d02ae5b88d9f193d028e051814d16ee028c39780ab134a268c3468b78815728c45338b7881472dc40cc888b16ee2de40c48b6f068203345bd863104a206844d38993133a2a4c6348281014616f455a8c7314ea28743cf800312a60e5422282b70cc9028e5bb8b790b4a3b245cd85a90d823c0c78c8c5b1d6a0d340cc891100ae17340ca8d2d174a3e4c7a18db3033a3e0c25d86d50146) (q (ReplayFast.packedGroup 6 0x1c25480970622000428380bf028611cc082810e809701ec003803516ee025c30789a713261c2c25483870ce2031422488ad00960c4432d850702da050a025cb710fe6268c4d28339183d00d63908034807b18c411e860f02921be201ac035134e2d2201ac12d00f2134401a81bf16de00a40038059133a031c03e80f5081e012c5848a7d17560d6c08e89430b462dcc46b8853014e2de40b8803d073e01d207ac07d000e0164063803501ea226c08e40f596e621bc0ce407d806a06fc5b7807b000e00640af4059825a01e401a81bf16de01ec0038129033201e42688035037e2dbc03d860f0052001c2de87ff01e22dcc498863100a603d40108383083a1514185895500b22dc40da8367030601f40e38a07158904a6029812902bf052444d811c829300843078b730c62320407a412d89a201ec30780071262238c0b98b728253014c639407986da120203bc36d146d014e00c801d096900d603b81490052001c03d860f037e2dbc5bc803500f2168c03b8b7109a2091404e81ab02aa2b4456d80cd158206f40af8aed02ce000c2118053190e04a4096841301520e545b98b7902a607ac1e6849b141e05fa0b3c4d1000e01ec188824510a607444d582cd02f22ecc43c89770e861d1c5b081b70cd60b9c4b9881682ab04cc09a86e681332dbc06682b1190e07ea03bc07b0c1e091400381bf16f200d45b88079155e02642d18add134e2dac1888077000e2b742d189a716d62dbc0bc8175050206e402087591496059c5578b791452055450a8a0882cf2dcc54882850e4101de520885704e6026c03b800700f60c443078bff10ae09140df8b6f16f200d45b880790b462b744d38b6b030e31ac0c98a910546129425c895680ef2dcc0a9897b14522c640b38b730b46183c507893500ee134452b858e82cf059c0dc84d10139059e02084230eb215bc52588608133001c188809113562dcc0bc8a29142a05545044079805201ec307824503562dc403c8ac71586268c51283390132001c48a895b07f205e441c864e8257139c217846912860fe204cc02900f606fc5b78245035601e456189a316f2001c188860f013202444d5812b16e611d40bc8047142a1dc204cc029037e2dbc0d580791586269c65184ef000e2de401a8b7116ea183c2688a570502320c63940758502183c00381990eb222d4020807480f32de457f8b0900f2001c2548a4b15162a2411a8be714be1b6c3d9852480f300a45bc8b7100f2052411a89a7038e28540c98b7280eb1d144624035805201ec12281ab16522c8c00383110c1e00d400984df04922dc42d38167134e2dcc49882810326292c4aa809909fe15ba01ac02914fa01ec0df8b6f048a06ac00381870622183c0e180350b462fac2cb89a90a1213bc561885717fe26ac03a8b7312620a8c1548281056a12e425b85ab13a900d6014807b048a06ac0e18b291646001c188860f006a292c254809916d615bc2118c6b03922dca01ac02900f609140d58b29000e0c4430781cd134e01d45b58b7318d600d421188b4839b169c5b841c38052269c2d38b7081330e242868098837f09b45bc41bd83561d720c9c07b000e024430789310502064c062837683571fa45b8419389a222d43ac81b5008206fc4aa40f381e611fa014cb7100522dcc4f5410382060fb44908141928a26b42a340f5847a1be40b18b70813f31646d98e2b028203d4696893f0155021e6cf81dd1bd636cc60686ff16e22fb428b8044805300a45bb8c2f0892031400380871182027a043cb79010e299c39787ff124219fa04fc09f000206ac3954087810e2dba0b1c91505ad021e0148b77047a001c5b887e5010e05843188721122a31e416b8281075e12a457a4087800e021c03d802916ee025c61780c5013e08f45bc84490c2623040b1876b16de0a0c49f872f145a1cac44d8abf1445021e44d87ff17a600a45bb8c2f089203145b7809f02c62dc43f2893917a900a6390802916e218c411e83af010d03c644d893911f9021e3f285d107a624544f4848116de0b5c1b68cb7087101ee03d800680eb28a45ca40358c1e00940c9809112622612014c5b10052269c12280070c1e0c440128035132600a201ac19915762afc03a81c701162ffc50485b502f22de45b08b73007e1b3c292872080532de44df80290c1e001c1888025013e19241d7819911822ffc0bc81bd16de2de42d8858d001e138c4718b710fca053465b89770e861d043a3894f190e0b6433584b51532021c144803480532de40038245037a2dbc06683af0b6200a4078897680532dcc0b082cd0e42083c629802881e32dc442e8ad7000e1f945248be70e861d043a38a97149a03c2014c02908a906fe012809108d506f613f8b7883772ddc25483af09ae16341c38af70bfa2c4c23c41ab85ca027c32441a9835208fc31b818d000e08ec11c84e50d6606d20d4c237197a2dba0d2c33916f5068611c8c66832b0c444e241739646054c0b941938622142c286837d0faa2fec0da416996ee0a240b441658b9a2dc2079c0f302c9061658b8b7a8307168c16f417f96e61f2c1fa866c810b0c44042417391361e52074c61d181203a45f6416d850222d20b5cc9316e209e432782b70f6e11840db407794222dcc03b8c11056d02e637f80b8813b02740ba851282cf29f44bd85a682c32dcc3188a7882bb) (ReplayFast.packedGroup 6 0x4b402a81a5122a015a02dcb710b9a0ac4695808680af2dc400f85cd03c22c2c45d8b731a5a0f0c0434055805e0d347c98b7103c200245bb86211f06001c04b8f051bd6367c0f780cf003e26043ee86830fe63d0c0a48ec9134a28cc02b823f06062dcc70083c315be1e6460e825f132a010c18888f10122018421d817900aa265c014880f17da0114696875f0e21015e4d2802f1f062dc40f08deb1b3e07bc067801f13021f742e686831e8605247648057127224fc5b98d2d07862de405b808704be26543f3884d076e3c6475a804e80af0fe45b84055935e3ad2021c1ef130238043cc80cf0fba2dcc1e18c1d0b9a36cc715809f00fa153460980571746030c09380bb02f900be5b887f303ae26944d181a5121203e41938aed020e31740c280f5170e06b45bc400996e21fcc00480f903ae27b403c400996f2074c4378eb502923b245b881e1003e17346cf81ef130237ac06787dd1b66052c05c89970dfe16947c185a9000e05143f98f43121204a4004879302b2023408e80ab005e2ad457482c6805f00bc06589e31e063c6404a402f83461eac56240099f0616a40038ec9028a3ad46f58b731c020f0c5d38bed101e25e401784bb0012279c78c87b8803f2dc40f08deb1b3e3d0c0a48ec9003e001c031805f00ba2e8402d805516de34ac0ee8b79102a299c537843d1d6a05140c985250c3616a40328b731c0203040818799132e010c2d287071e323e0c04a8f0313be2784050861880872dcc0c685a9000e2ddc04b862100da084c31b80430392020424882430ff203740b3406d800e2ddc04b8f05132e0f0c7c188b71e3202540278457157a08dc715406396f223dc036814900c62dcc2dd8159015613b418187930c4a0efc0a9800716e2295c03880730b76001c5b8836d1456299c047809907d901ce51886fd136e269c06586f513ba2ddc1c3863f115e22b424a807e80e30efc0ac84ed14ae16ec3f98a37146610f41b689a716de3194158899901e101b60318b730b76056405583030f26054c00386fb14b228dc51989b903b2032c37a84a9079a27645bb406396e20714081800716e207840a4806306da33042e78a31032628dc03286fb0b760634036815102fe16d404d8b8d01963232036c5bb03b22734497818100e20502031cb7103c2007c0038d9f03de37ac0678683029201cc7c1806d014e043c1818193141218245338b6f1a5a235c060859d04be265403180a51e32007c5b881e1029216a40038f431d9202bc5bb8f0310de169475a80d880db05242dd8b7103c2001c032808f010a006c03689a7193602641f6417f854e0a940a0c281190601fa081cb710fe605fc2bc8b6f14ce064a057c0970fa22cac17181f8811f0e3c20e8412810b07242378c6a80e71fcc07c81d715ae269c4d289a3194631940d2806d0392084a00fc00716e202cc0f0801f16f201cc11f830303262dcc5bb85b7075e25143e8828080e72de400f8b7103c202cc5bb80970b6e019431088f709520804648821316e624bc19f818d0352010c05a81c90082117c2b48085015d007e5b880b316ee07845bc801f1936023c5338a6f13460cbc0c98b7300ca1cf40fe890e803f2dc45bc83af003e16dc5b7805d02062dbc02e8b7101662ddc25483af0042007c2db87f30606056455d8387013228c445688fd00e60502081cb73014a1f4c549810316f5010e5bb8381071e010a040cb7709520a440dc849101020dec23c414996f2267410741298252052430f416b8fe62dc20b4cdeb03de033c3048b790b4a3c647a18b73078638040a58049104602e45d380890f32265c07487b881af1cbc48040d1949610f2051c5a516f1020e5bb887f02d5005606880150105005e008801702d1009618880250cb501d64b38074807b00f45b94029814600a406b415582aa001a0c1cad70305050e01281428393054c0e442018d0e001a029c01b00a5027604e800683b3054c0ec4027804e001a0ffc0290f0507f611b8cbc817f009405f41f795a60b42018c659006107b6012876a83d700943bd41e7848a00a44fa41e5804a215a0f0c025153e2dea048c0250121076e0128a40817337ac05c4025804a001a018c031000d021e0438b7a806700a401940f181e22dea0ecc2d516f5054e0a98b7a814302845bd408f811e2dea026c0290099075e2d38b7a831300a40c44089805202220e9c22f16f507461f88b7a839b00a41b541c987962dea0e3c9eb16f5070e0148a0a837f00a454641bd8052300a0dbc029071904960148124833b00a4302419980521e020c9c92116f505fe48f8b7a82e700a433a41678b0e2dea0afc0290bf5052659c8b7a825b2a245bd412996322dea08ecb1f16f5043e4528b7a81f329f45bd40f5963a2dea063c0290be9031601482fc81572a2c5bd40a791462dea02cc05916f101f61e280aa80f326944d18c5c80eb06d40708566809307bc41187991e862de478c85a50296012202ccf190b4a2e5a025c0b5179500d604b8613062231f40668c9c805300a4025893c8053012c03d8029000e00d45bb860f0e1612a41c380c50bda17c42f0844916f222b464d8b7116de1fcc64a809d00b201d40da891505c622d4140872105ad01d6014807b0c1e00d45bb80070e1603142f8844916f212a41c388ad0096326c5b785ed16e2325404e80590eea03e458480ae80b3))) (q (q (ReplayFast.packedGroup 6 0x183c0048073003600ac5b98195139e01e402b8071134626944ce800700122de4039801b00562dcc3ff81950046154202bc05716e21c64095824512b1015e03889a3134a2674003807b00122de4039801b00562dcc4e787ff032a264c4d3860f037231cc5b585bd0b4614240f186f50a5a15441228272804701ec0ba802316e6273c307824503ca09cc160809b130e015c5b94079801209b45bc407380122de41368b6e80c70104654402b80f600ac003403d800e01ec3ff8071133a26944d18993134e2de4307800909a21c8c000807316f20004391800700f61ffc038899d134a268c004801b00f229b408b8b7300c600f203cc0070e4600245bc801b000201c4021855116e501ce5b7867914da03445b98125039a24c403382810eb20104015c02b005d01c60048b4880df1aec647406d870e12a404b86130eea0a2407088e101a5006e00d89a71691006e5348bc50846010400e801b00321d6437d8285096901ae4d380411326108c3ac405580aa0ebc035836d0e4228c2035c01d0036006425a405594c626743908a30809f025c25481008087013c0214031865a34b2014cb731c020bea004c00716ee01ec04b862100d612a41c388ad0012005c35f806d0052091418880390a0e050c171816c80532dc4035800716f22ddc25483870052299c3978a3100b6269c5b988af00a900a6715803100d63d0c03d80071d6a143c2d48d9f03de37ac0678f831a5a07743ee8bc113ae00a40d78b7080532dcc70083c30f322af44b4855b1d92203c014406d8012001c5bb8b7100f618840128931035e2dca004c721001101ae4c98aa280730c4405f403180621c8400f4031806237ac6cf81ef019e1a7c5bb8b71122a0e8c56b827919263e4c3f98f051e861d843908ec9007238ac399891916e638043048b6f1a5a0f0c3188bc102c2058c5bc81dd04be265421d88f70bf21e6475a8abd0fae203c0fa8b9f017602241c98f191e4500e63b0872116e200c448a83a300d6184c003809715ae1fcc188802503b600040bc8557029e0bfc18f80470e9e1d7c0808a3309ce269c4d18281033606e4158803916de0c2c49f894906da07c41b4883d02ee078a035c4a9000d01961b68a6712a5016e3f98bd314ce306444b82e880533c147c9834d0051015e49c806a80ab0154027804316f2299c3004055809e010c00f807b089608f45bb8c0102d60caa027c02b009e2de2015cb7100c6016c02b89931346269402a802b16ee3c0c764838f003e18c47c985cd0fe60db405181451e32316c5bc841d1d6a20bc03d823d0c1e2dac1c1806f0b3e13440e685450b46367c51b8c8b0a7a04f440283ab0df628fc5238db30b7a10340c7811307ce05a41aa81e901b6011c4e7893901ca023414981ed0ca6288c076886707360e82031c01f0c620154010802308aa2fbc2de8b79083a015400284191942017c5b8806300ae264c20e805519423b24015805b08322dc42e687ff1b6616f45bb80a31e06051478c8c5b1d6a20bc00f807b1f2615142688d9f100a05a40c789390f79018e5b7893f10b2299c0bd82e680c32fb40b28ba680b7015c4c9841d00aa016c030802b16ee0db424040618836037c2c6856e80b7264c2b08b6a80af00ac5bb8a49146501560158b77134e2d22015c01f0c26025c254802b00b60154077810b01ee0424242844900ae0b8c268806080af007c5e28b790336119453a8417007628c45b7805f0512073c50486f3097901560158023095200845e28037003e008c254802b178a0e045bc87ff16e2008402a801f0c26269c1d883ad1462299c5b78257036a015c59b8ac30b46113202ac8e7071e2e44268838100f601bc02a40618c62062c4c6405b80562d24015801f095201ec04b8613134e264c0cd88e700760f6408c8b710fe626a42768055090a0a2404b823d01fa330a02bc4ed12a9015604b8613047a121c2468459018e031409d8131188900ae00f84a9012e184c079844708920e0423c8105021603ac015836d1982173c1f3803b0a6e06d2015c01f0952025c309838108f203ac085810501e61124223802b003e12a404b8613070211e4075810b020a03cc224844700aa269c4c983e7007614dc0da40558b7a007c25480970c260e0423c810b00ae16f43ff85b100a9015e02b87ff00b500ae209841b005614dc0da405b958a2ee460d8bc280af15842ba88e680ab1f84562404f933a298c51840438ffe007c03d844b16de08f4307803f184e0684448831106520c840dc890105ae250c06a80e70192038c4b3801f0c520b8c00b8bc50eb100be11e860f039a06fc613802e807f08f41f2402f80ce06e200fc00916e207843f98915038e2dcc0e28007028e2de447b801f16ee07440e984c7090209b4032896b16a224bc1b68b6f12a630aa00fc3af000e24a4254803f005900265b881e11bd6367c0f780cf003e26043ee87f31e860524764800700122ddc7828097005e3e0c310804316e207840048b77005e18847c18007012e3c146f58d9f03de033c00f89810fba1a0c7a181491d9204b47c9834d00aa06940328057009e24545b8404f961622ec2f78b7316de34b41668237016e02d412f8995182610ec014880f1d6a264c49e404396ea056475a814516e638042d484a907861e645bc8f19183a013c021806d0622000400d801d0082016c080405796e2) (ReplayFast.packedGroup 6 0x245448c4009800e000c0008c2500110006003800d16e2002c00087e5127e245406b400b801e00445b88b770fca003449f800300162ddc5b88017012e004c2548613000600543288311004a05cc00d84f10bba03cc03a401b800619440b9892f012e184c0f583af0c1607fc36f81cb072a1cac1a5812302420ae420c401596e21f9448a801480172dcc005891501ad005649f80d680271f94001893f029a245406b4011801e2ddc00680030022003c006872f17322ddc49f8b7914ce000c37b84e308ea2dc43f28c4f1962067c249401196e6002c5b8893f0fca245406b400f801a1cbc5bc8a67149228da006c00d0ab6003c004c72116e2000c5bc8009035e12a45b9804300d60152007c0030ca205342338245196e16c402b819d0012000c0a680cd0622194412283af00f6025c25480251802066401a847305760754007400d8496004c0068b7100060024309828904ae2dcc02881bc80132dc43f289150e422ddc5248b790012047c00881f71316065c00a80828017064400540198aa228c200acb2d1531004600d8ab31691002e2dc8011031100265b8800916ee000c0598b7900122ddc439800916ee2de4001807b002a002c3908bc480173ad41a68f931f063d0c2d28f191e0619446f58797003a260471589650fba2f040118c5b09761b5476485a9132e302400589e7006601645cf880f003200a40108d2c804726544eb89891d69005600a81cd035e2dca010c72f00b5005603d81cd16e624e43f280211d6a37fc6f58db30f2e1734001858d069a138c7c9800916ee2de42d28f191e06183c0038f831e86091403881e7000210440ae8ec90b520ebc420806f028a2dac1728d9f002a15bc62d814b0fba1e641be84bb045a2e9c46086d5132e03a4034800b13ce00cc02488450462125c0498431025e05c2010c00916ee1c845e2401980122ddc0598ba500f637ac71587330051002600d84d70012001c03d80970032183c2c688db09520e1c28a816f075e17f40108007003616345bc8343004e056c5b740218512034c085804b007e1c845b989390c21002639089150042001c03d8097003216d4004860f0375008611f824515cd00665b8801911220e8a00cc0070622006c26b807b16e2183c04e80210e46039c3f98023000e01ec5b8801b075e16c43f984d7032a2dcc0df8739005e019c01b84c50032173a011c1cd138a2dca010c0070042008c00b4021800e006c26b858d00462ddc38584a911b60e1c224817902de00840da4023800e0c4400d858d09ae2dc444880fd01fe246401183830a2a04241d783ea804701ec00d84d70c1e027400383110e4229245b887b50e662dcc03b8953128603540dc4021876a00ec17f83e08017002c5bc401d83de1aa40188da08037000c390801e80332de41b68a6700a62dba00acd9f03de208c0b2400b8b4a2722002c23f048a20da001cb9909a2008c471860f000e006c0c3807100de00ac0018133026a05545f580630059000e0048b7904da000c0028015003601ec01581ab000e03340118b71062200245bc860f09a2002c635817100ca21a45248021023d002e03d8deb003a1e5c6968ba50fba002c00280151e06008c7c185a900122de42d28f19069a37fc3cc803d0046001c5b8802b02e221a400c8003000a00540d584d111c600243078a490072008451b836d096a269c519403d892e02dc0228bed04be00e47648f930099008600387430e8e1d0433383890559000e00e8db3000a005478180231f0616a478c8b7900120d3450880211a5a00e4764803d001229245bc807b0036001c01581ab000a008406683110c1e31ac4a9800300ca0a144a782b70e861c6c3a38357141100f601e8c0d1b3d00f603d8deb0f2e34b45d287dd0016059405c825f0dfe00242d28b731bfe08c40308f93009900e64df8b78804309b4004401d96f20024136807b09a2008c47180050c1e2de400d802b00ba00740dc800702e2087408880cd00e201bc0c381fb075212dc08a80c500d226fc01e401d800e03341888009085e29245f483a8800b00740108005005b01ec268802311c6183c462816f000e006c0f5808b05c605e40d5807100de00b407d875905da1d1c119400580122de41c18545071e2ec450b801d09a2008c471860f004223140bc82df0b2e001c00d831116e2060c0028015005606ac066807100de061c133811b14922fa40f9803916f20024003801b00560334268860f004229245f4838f070601c4037811b0a8a2ec400a813f017a0af4151849908d22dcc24f80a9016202b403486e50cde06c201cc5ab170a040425b8a8f0e8e1d6c3a9892d146e197454c82e7034e055c05486ef13662dca00ac01b00f600ac0d58007019a1344307807100de008c5b881870622238c5bc8009012e12a41c384e903b600e4600817900c6013c023804100760a240368143090a01d42d18597002a070400281f30c8602a415e875302ae0b9a031c155026e04e41588597021a2e12015cb79001209b45b7401b80122de400387ff00362dbc64b8a67102a0e7439780d11462269c4d18a6d16e6018c015401b96f201cc4df872116f20024003801b005501ce5b881af16e501c6122864d0c5a057a037c1870c1e0ae40f28bb703d5015e1a5864d0c5a077a01ec5bb043201ba011c721007a001c03d87ff00e226744d289a316f2)) (q (ReplayFast.packedGroup 2 0x2dbc002800116de001c5bb807b000624fc00480970c16184c5bc8a6700162dcc37b87870366017c006892f0c4e18b4164863d0f960e54336836304ee21d2006cb790002002c5b98b6f16ee000c2718a67036e194400c400b96ee000c0008b6f03860dc45b84009875e000a000c007000600046128b710012) (ReplayFast.packedGroup 0 0x721003e2de40008b6f04da00045b787150002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000840080400000800800020000000000000a00440a0000020100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000840080400000800800020000000000000a00440a0000020100000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000840080400000800800020000000000000a00440a0000020100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 77, 79, 86, 90, 101, 103, 157, 175, 187, 210, 219, 230, 235, 250] 0x4000840080400000800800020000000000000a00440a0000020100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j11.mp hpred)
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
    exact (j3.mp hpred)
