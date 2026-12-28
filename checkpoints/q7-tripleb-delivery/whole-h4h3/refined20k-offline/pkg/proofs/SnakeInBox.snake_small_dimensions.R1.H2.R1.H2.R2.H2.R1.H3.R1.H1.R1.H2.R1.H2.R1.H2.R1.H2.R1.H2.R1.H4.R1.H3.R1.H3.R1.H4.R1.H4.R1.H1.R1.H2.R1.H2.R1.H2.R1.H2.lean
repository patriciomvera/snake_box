import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1da3344684d)) (.fork (leaf 0xbe15c2781f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1e6394718c3)) (.fork (leaf 0xfa1d439855) (leaf 0x126645274))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xb956b236)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ee35c63857)) (.fork (leaf 0x1d61ec3584b) (leaf 0x10d613424))) (.fork (.fork (leaf 0xd212423809) (leaf 0xde19c27847)) (.fork (leaf 0x1d62bc5582b) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1e23bc758e7)) (.fork (leaf 0x2022043c861) (leaf 0x14267d284))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xd95ab248)) (leaf 0x3783f0600bd1742b04e03c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1e2344668c9)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x19222424809)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d239c64869)) (.fork (leaf 0xfa1ec3583b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x120890)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x10116f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1722dc5a8b3)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x15069928c))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xe65c5388)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 2 5 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 11 6 (by decide))⟩,(low h 94 [93, 96, 86, 78, 126, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(prev h 15 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1ca1d432825) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x5d03a)) (.fork (leaf 0x16629451883) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfe1dc33857) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x11e88c)) (leaf 0x1ee2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1be3746d85b)) (.fork (leaf 0xfa1b42682d) (leaf 0x13583a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1da3345688d)) (leaf 0x1622bc5588f))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x2023c4768d1)) (.fork (leaf 0x15626c45883) (leaf 0x14968b288))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xe05b924c)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1e635c69893)) (.fork (leaf 0xe21a432829) (leaf 0x132834))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xee19c1b827)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x10817b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xd159b244)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1be36c6789f)) (.fork (leaf 0x1e61d439833) (leaf 0x11f637270))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xb155b2b4)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x10e195) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xeddd4254)) (leaf 0x38c3986b0c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 17 5 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1de3446788f)) (.fork (leaf 0xea1b434865) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3342e84f09c1362484501a) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf21dc33837) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xc214426811) (leaf 0x11d80a)) (leaf 0x3d05e0b816a2c84a034)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1c23646b899)) (.fork (leaf 0xfa1b43582d) (leaf 0x110619268))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xee1cc2b853)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1fe3bc758af)) (.fork (leaf 0x15224444809) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xdcdb224a)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b635469893)) (.fork (leaf 0xd219c32849) (leaf 0x105603262))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16e2bc53827) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xf61cc3583b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xcd593242)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1151dd)) (.fork (leaf 0x1021c434851) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1ba36c6a8d3)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1a626c49883) (leaf 0x148860))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xe9dcc252)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 93, 13] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 16 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1a233c66851)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee39c53867)) (.fork (leaf 0x1021e43a869) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x11f88e)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1de1bc35867) (leaf 0x114e22442))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x1ea3945a8a5)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x13e2444788b) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xe35bf37c)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1d61b43584b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xf61cc1d833)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1021fc3783f) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd55a3246)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12363f272))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xb5563234)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xf15db256)) (leaf 0x1ba3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 14 5 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 10 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 18 5 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1021842c851) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023f4768dd)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d639c718a3)) (.fork (leaf 0x1ea1d432855) (leaf 0x128649276))) (.fork (.fork (leaf 0xe214427811) (leaf 0xbc5712e0)) (leaf 0x1ea2f45a895)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xe21b43582d) (leaf 0x10e615428))) (.fork (.fork (leaf 0xd214424809) (leaf 0xf61ac2d84b)) (.fork (leaf 0x15a2ac5282d) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x14624c41803) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xdbdb024a)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ae354698c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x103e00260))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1da3ac5586b)) (.fork (leaf 0xfe1ec3983b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xcb58f240)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1021c43786d) (leaf 0x13783e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ee3cc5b8b3)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1a22c448889) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xe7dc838e)) (leaf 0x3883906a0cc19031442044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 3 4 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 15 7 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1a233c668c9)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x610a212422843084)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ce38c63867)) (.fork (leaf 0x1ee1dc33857) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xc3d802fe)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1be36c6989b)) (.fork (leaf 0xe21bc3382f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ee35c5b897)) (leaf 0x17e2bc5588f))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee3d479873)) (.fork (leaf 0x19a2b44688b) (leaf 0x14585a))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xe25bd24e)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xde1b43584b) (leaf 0x10960b414))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1622b41882d)) (.fork (leaf 0x1d62bc568ab) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x123816)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x116a2b)) (.fork (leaf 0x1e61ec39853) (leaf 0x12163b272))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xb355f2bc)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x12b826)) (leaf 0x1ba344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 5 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1be33c4784f)) (.fork (leaf 0xea1a432825) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1d239452865)) (.fork (leaf 0xee1cc33857) (leaf 0x12c651278))) (.fork (.fork (leaf 0x2a0340380600a213826010) (leaf 0xc05792f0)) (leaf 0x17e2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c23646a899)) (.fork (leaf 0xfa1b43284d) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023c440871)) (leaf 0x1da2b45282d))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1922a444809) (leaf 0x144858))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xdedb624c)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b635c698c3)) (.fork (leaf 0xe21a433829) (leaf 0x106e06262))) (.fork (.fork (leaf 0xca13424845) (leaf 0x14227c1081f)) (.fork (leaf 0x1622a452889) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xcf597242)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xf61d439853) (leaf 0x1388c0))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1ea3cc728e3)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16a25449815) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12a824)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 48, 56, 8, 104] (by decide)),(prev h 4 5 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1c234467851)) (.fork (leaf 0x1ce1bc34867) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x18620c21803)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xc758730c)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1368bc))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x17a2ec568ab)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e638c69873)) (.fork (leaf 0x19e2bc4888f) (leaf 0x14685c))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x128820)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xde1ac2582b) (leaf 0x10c611266))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xba15426845)) (.fork (leaf 0x1762bc5588b) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x2022043f861) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x124898)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ce394718a3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x125643274))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x11b806)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1422644b889) (leaf 0x160eba296))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x12c8a8)) (leaf 0x1da3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1be17c2b81f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b627c4d893) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1e63ac738e3)) (.fork (leaf 0xf21d432855) (leaf 0x13b846))) (.fork (.fork (leaf 0xe214427849) (leaf 0xba56d236)) (leaf 0x1ea2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1d61ac2582b) (leaf 0x10de14426))) (.fork (.fork (leaf 0xb212422809) (leaf 0xa213c2684b)) (.fork (leaf 0x1d62ec5588b) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1e23bc758af)) (.fork (leaf 0x14622c41803) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x12581a)) (leaf 0x1161bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e234466891)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x9611421803) (leaf 0xba1340e80d)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1de3b47586b)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13666527e))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xca58d240)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x10716f) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ea3cc5a8b3)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16224447889) (leaf 0x14785e))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xe75c7250)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 2 7 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(pinD h 12 0 (by decide))⟩,(bitC h 29 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 15 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12f82e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x79072)) (.fork (leaf 0x1c629c51883) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1de3a4738a7)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xc357f23c)) (leaf 0x1ee2fc5b837)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba36c6985b)) (.fork (leaf 0xe21bc3582f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1de33c5788f)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x2023c4688b1)) (.fork (leaf 0x15a2444688b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xe0dba24c)) (leaf 0x17e2dc5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e636c69893)) (.fork (leaf 0xf21a432829) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xae12423843) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1762bc568ab) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1021f43d85d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd259d338)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1be35c6789f)) (.fork (leaf 0x1e61dc39853) (leaf 0x139842))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xb255d2b8)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1f23dc798e7)) (.fork (leaf 0x16e2644b893) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xee5d53a8)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 5 4 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 17 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1be33c6384f)) (.fork (leaf 0x1ca1b434865) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x5)) (.fork (leaf 0x1be2844f81f) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ca38c62865)) (.fork (leaf 0xfe1dc39867) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xe214426811) (leaf 0xbf57723a)) (leaf 0x2f05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1f23646b899)) (.fork (leaf 0xe21b43282d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1b23542c855)) (leaf 0x1da2c45682d))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x15226444809) (leaf 0x146685286))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xdd5b324a)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d21a433865) (leaf 0x105e04406))) (.fork (.fork (leaf 0xca15422843) (leaf 0x13e25c0f817)) (.fork (leaf 0x1622a453889) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xf61ac2d83b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xce595242)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1ee3cc6b8d3)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x16a2644a893) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xeadce252)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 4 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 16 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e2344678c9)) (.fork (leaf 0xde1a433847) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x12620c09803)) (.fork (leaf 0x16a29451825) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021e43a839) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xc6d8623e)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xde1ac2782f) (leaf 0x115623444))) (.fork (.fork (leaf 0x10314b) (leaf 0x1ee39c5b8a7)) (leaf 0x1de2bc5382f))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x1ee3cc71873)) (.fork (leaf 0x19e2444788b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xe45c124e)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ee35c69857)) (.fork (leaf 0xf61bc3584b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1762bc558a3) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x2022043f87d) (leaf 0x13f677282))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xd65a5348)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e639c728e3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xb6565234)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x10d197) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xf25dd256)) (leaf 0x1da3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 82 [81, 90, 18] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 6 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 14 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 18 7 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1be344678c7)) (.fork (leaf 0x10218428821) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b62ec4d893) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e639c718a3)) (.fork (leaf 0xf21dc39857) (leaf 0x12964b276))) (.fork (.fork (leaf 0xe214426849) (leaf 0xbd5732e4)) (leaf 0x3d05e0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1b235c6a899)) (.fork (leaf 0xda1ac3284d) (leaf 0x1348b8))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xb215c2a853)) (.fork (leaf 0x1da2c4568a5) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1de3ac738af)) (.fork (leaf 0x18628c41803) (leaf 0x145683286))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xdc5b124a)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1b6354698c3)) (.fork (leaf 0xe21a433865) (leaf 0x131832))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x420740c815)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1de3ac5586b)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x121812)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x1021c437851) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1be35c678c7)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13625c49883) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1298a2)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 3 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1e2344678cd)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x640a813024043084)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1021e43b859) (leaf 0x13e84c))) (.fork (.fork (leaf 0xe615429843) (leaf 0xc4d82302)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1be36c4d85b)) (.fork (leaf 0xde1ac3384f) (leaf 0x114621440))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1be36c4f89b)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xe2dbe37a)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ba3544a855)) (.fork (leaf 0xf61b43584b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1d62b4558a3) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1021fc3d85f) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd45a1246)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x2023846f8d1)) (.fork (leaf 0x1e61cc29833) (leaf 0x12263d272))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xb4561234)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xf05d9256)) (leaf 0x1da374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 5 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 14 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 10 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 18 3 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1ca1a432825) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x4e01c)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1da39452865)) (.fork (leaf 0x1ee1dc39867) (leaf 0x12d653278))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xc157b2f4)) (leaf 0x1722dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b23544c859)) (.fork (leaf 0xda1942682d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023f44087d)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x114a27)) (.fork (leaf 0x13623c45883) (leaf 0x148689288))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xdf5b736c)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b635c69893)) (.fork (leaf 0xf21a433829) (leaf 0x107607262))) (.fork (.fork (leaf 0xca15426845) (leaf 0x15a29416825)) (.fork (leaf 0x1722c454889) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x10317b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x122894)) (leaf 0x17a2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1be36c6b89f)) (.fork (leaf 0xea1cc29833) (leaf 0x11e635270))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1ee3cc738e3)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x149862))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xecdd2254)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 4 7 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 17 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1a233c48851)) (.fork (leaf 0x1ce1bc33847) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1322240c809)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1d239c728a9)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xc8589310)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1de1bc3382f) (leaf 0x11762726c))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x17e2ec578ab)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19e27c4788b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xe5dc4250)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1d61bc3582b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xa212423809) (leaf 0xea1942a845)) (.fork (leaf 0x1762bc5582b) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1131ed)) (.fork (leaf 0x2022043e841) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xd85a9248)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1d6394718c3)) (.fork (leaf 0xf21d439855) (leaf 0x125e44274))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xb8569236)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1b22644b889) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xf45e1258)) (leaf 0x1da3746684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 2 3 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 19 4 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfe17c2b81f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x112a23)) (.fork (leaf 0x17627c4d893) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e6394718a3)) (.fork (leaf 0xea1cc32855) (leaf 0x126e46274))) (.fork (.fork (leaf 0xc214427849) (leaf 0xb9d6c236)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1d61ec3582b) (leaf 0x10de14266))) (.fork (.fork (leaf 0xa212422809) (leaf 0xee19c2b847)) (.fork (leaf 0x1d62ec558a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e23bc758cf)) (.fork (leaf 0x12622c41803) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xd9dac248)) (leaf 0x1141bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1c234466891)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x7a0b40e80d)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1d239c54869)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xc9d8c240)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x10416f) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x17a2ec5a8b3)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19e2bc4780f) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xe6dc6250)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 2 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 11 7 (by decide))⟩,(bitC h 29 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1ca19422825) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x6604c)) (.fork (leaf 0x1c629451883) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1d239c718a7)) (.fork (leaf 0xfe1dc33837) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xae15429813) (leaf 0xc2d7e23c)) (leaf 0x1ee2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba36c6989b)) (.fork (leaf 0xe21bc35867) (leaf 0x1358ba))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1be33c4f88f)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x2023c4768b1)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xe05b9370)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1e636c698c3)) (.fork (leaf 0xf21a432849) (leaf 0x1328b4))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x620bc1682b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1021f43d875) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xd1d9c244)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xb1d5c2b6)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1111f5)) (.fork (leaf 0x13e2644b893) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xee5d5254)) (leaf 0x10d1c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 5 3 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 17 6 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1be33c6388f)) (.fork (leaf 0xda1a432845) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023fc60881)) (.fork (leaf 0x11519b) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1da39471865)) (.fork (leaf 0xf21dc2b837) (leaf 0x13c848))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x11d88a)) (leaf 0x3d05e0b816a2c852034)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1b235c64859)) (.fork (leaf 0xda1ac2682d) (leaf 0x110619430))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xf61cc2d853)) (leaf 0x17a2c45682d))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1de3ac678af)) (.fork (leaf 0x19224444809) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xdcdb2362)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1b635469853)) (.fork (leaf 0xd219c32829) (leaf 0x105e04262))) (.fork (.fork (leaf 0xca13422843) (leaf 0xbe15c0f817)) (.fork (leaf 0x15229c52889) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xf61cc2d83b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xb215422815) (leaf 0xcdd94242)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1021c428831) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1be36c6b8d3)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1488e0))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xea5cd252)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1c2344678c9)) (.fork (leaf 0xee1bc34867) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x11620c05803)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ce31c53867)) (.fork (leaf 0x1021e43a859) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xc658523e)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11562326a))) (.fork (.fork (leaf 0x2943283505a09c13025842) (leaf 0x17e2dc578a7)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x15e2444788b) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xe3dc037e)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ae34c63857)) (.fork (leaf 0x1d61b43582b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1722dc1c837)) (.fork (leaf 0x1d62b45588b) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xd5da4246)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1d639c728e3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13a844))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xb5d64234)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xf1ddc256)) (leaf 0x1da3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 6 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 53, 101] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 14 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 18 6 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1021842c821) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2023f4768bd)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e639c718c3)) (.fork (leaf 0xf21dc39867) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xc214426849) (leaf 0xbcd722e2)) (leaf 0x3d05e0b816a2904a034)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1b435865) (leaf 0x134838))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1a233c2884f)) (.fork (leaf 0x17a2b45582d) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1de3ac738cf)) (.fork (leaf 0x18624c41803) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xdbdb035e)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1de3ac7186b)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xcbd9031e)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021c437869) (leaf 0x1378be))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ba354668c5)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1f23d4798b5)) (.fork (leaf 0x12e25449883) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x129822)) (leaf 0x1151c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 3 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 16 0 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1c2344678cd)) (.fork (leaf 0x390360680ca18822024) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2402803004003004)) (.fork (leaf 0x16a2a4528a3) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ce38c53867)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xb615429813) (leaf 0xc4581300)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1be36c6985b)) (.fork (leaf 0xfe1bc35867) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x17e2ec4f89b)) (leaf 0x17e2bc5582f))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x19a2b44888d) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xe2dbe24e)) (leaf 0x2023045e8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ba35462895)) (.fork (leaf 0x1d61bc3686b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1622bc1882f)) (.fork (leaf 0x1762b4558a3) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1021fc3d86f) (leaf 0x141852))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x123896)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x2023846f8dd)) (.fork (leaf 0x1e61ec39833) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x11a804)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16e27c4b893) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x12b8a6)) (leaf 0x1da344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 5 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 14 4 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1de33c4784f)) (.fork (leaf 0xd219422825) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x87)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ea3b4728c5)) (.fork (leaf 0xee1cc33837) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x104151) (leaf 0xc0d7a2f2)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b235464859)) (.fork (leaf 0xfa1b43282d) (leaf 0x11161b434))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023e440879)) (leaf 0x17a2b44682d))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de33c5786f)) (.fork (leaf 0x11e23445883) (leaf 0x1448d8))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xdf5b724c)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf21a433849) (leaf 0x106e0640a))) (.fork (.fork (leaf 0xca15424845) (leaf 0xda19416825)) (.fork (leaf 0x1722a452889) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x102a03) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x122814)) (leaf 0x17e2f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1e61ec3a873) (leaf 0x11de34270))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1de3ac738e3)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x12a8a4)) (leaf 0x19e31c61847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(prev h 4 6 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e234467851)) (.fork (leaf 0xee1bc33827) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x12222408809)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d239c728c9)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xc7d8830e)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xde19c2782f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1da3ac568ab)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e638c59873)) (.fork (leaf 0x15e27c4788b) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1288a0)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1be35c63897)) (.fork (leaf 0x1d61bc3584b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xda19426845)) (.fork (leaf 0x1d62ec578ab) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x2022043f841) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xd7da8248)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf21d439865) (leaf 0x125643484))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xb7d68236)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1722644b889) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xf3de0258)) (leaf 0x1da3746688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 19 3 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfe17c2781f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x10ea1b)) (.fork (leaf 0x17627c4d88b) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1d639c718c3)) (.fork (leaf 0xfa1d432855) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc214427811) (leaf 0xbbd702de)) (leaf 0x1ea2f45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x10e615266))) (.fork (.fork (leaf 0xb214424809) (leaf 0xda1ac2684b)) (.fork (leaf 0x1d62ec5582b) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1e23bc678af)) (.fork (leaf 0x18622c41803) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xdb5af24a)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xda1341680d)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1da3ac7186b)) (.fork (leaf 0xfe1ec3985b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xea15429815) (leaf 0xcad8e240)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x108a0f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x17e2ec5b8b3)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xee0e41b833) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1a224447889) (leaf 0x1478de))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xe75c738c)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 3 3 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 59] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2102202402803004)) (.fork (leaf 0x1662ac51883) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee39c71867)) (.fork (leaf 0xee19c2b837) (leaf 0x13065927a))) (.fork (.fork (leaf 0xb615429843) (leaf 0xc357f2fc)) (leaf 0x1ee2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xe21bc3384f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ea3545a895)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x19a2444688b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x12789e)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b23544a855)) (.fork (leaf 0xf61bc3686b) (leaf 0x10960b264))) (.fork (.fork (leaf 0xce12423843) (leaf 0xf61ac1d82b)) (.fork (leaf 0x15e2b45588b) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1021f43a83d) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd2d9e33a)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1e61dc39833) (leaf 0x1398c2))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xb2d5e2ba)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16e27c4c897) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xeedd63aa)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 5 4 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 9 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 17 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1de37c6788f)) (.fork (leaf 0xea1a432845) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x85)) (.fork (leaf 0x17e27c4d81f) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1d239462865)) (.fork (leaf 0xfe1dc39857) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xbfd782ee)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1b235c4c859)) (.fork (leaf 0xe21b42682d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xb613425843) (leaf 0x20238440861)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de39c678af)) (.fork (leaf 0x19226444809) (leaf 0x146685508))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x12689c)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1e635469893)) (.fork (leaf 0xe21a433849) (leaf 0x106605262))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xee15c1b817)) (.fork (leaf 0x1722a453889) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x140850))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xced96242)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1e61dc3a873) (leaf 0x138840))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1da3ac728e3)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xeb5cf252)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 4 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 16 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1a233c64851)) (.fork (leaf 0xde1a433827) (leaf 0x130830))) (.fork (.fork (leaf 0x10ca17) (leaf 0x14620c11803)) (.fork (leaf 0x16a2b4548a5) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021e434839) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xc758723e)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfe1bc3384f) (leaf 0x13683c))) (.fork (.fork (leaf 0x10c14b) (leaf 0x1622bc568ab)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ee3cc69873)) (.fork (leaf 0x19e27c4888f) (leaf 0x14d693524))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xe45c1380)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1d61ec3786b) (leaf 0x133836))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x20230440841)) (.fork (leaf 0x1d62bc558a3) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1da394668ad)) (.fork (leaf 0x2022043f879) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x124818)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ce394718c3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xb6d66234)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x13225c4a889) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x12c828)) (leaf 0x1da374668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1be3446788f)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e63ac718c3)) (.fork (leaf 0xf21dc33857) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xbdd742e6)) (leaf 0x3d05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b235c6a859)) (.fork (leaf 0xda1ac3282d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xea1cc2a853)) (.fork (leaf 0x1622b45282d) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x13224444809) (leaf 0x145683504))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xdc5b1360)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xf21a433865) (leaf 0x1318b2))) (.fork (.fork (leaf 0xca12422843) (leaf 0xba1540e815)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d638c5586b)) (.fork (leaf 0xf61cc3585b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x121892)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x10e1dd)) (.fork (leaf 0x1021c437831) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x1de39c678c7)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16626c49883) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe95cb252)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 3 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 16 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1a233c66891)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee39c63867)) (.fork (leaf 0x1021e43b839) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xe615429813) (leaf 0x11f80e)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1b634c4d85b)) (.fork (leaf 0xde1ac3382f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x2943283505a09c1302580a) (leaf 0x17a2d4568a5)) (leaf 0x1de2bc5582f))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ea3cc69873)) (.fork (leaf 0x11218d) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xe35bf24e)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d61ec3686b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xee1cc1b833)) (.fork (leaf 0x1762b45588b) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1021fc3d83f) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd4da2246)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x2023846e8d1)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xb4d62234)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xf0dda256)) (leaf 0x1ba3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 45, 53, 5, 101] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 14 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 10 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 18 4 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xea19422825) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x5a034)) (.fork (leaf 0x14e29451883) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea39462865)) (.fork (leaf 0xee1cc2b837) (leaf 0x12de54278))) (.fork (.fork (leaf 0xae15429843) (leaf 0x11e80c)) (leaf 0x1ee2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1be3746d89b)) (.fork (leaf 0x1da1b43284d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023fc4087f)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x2023c4778d1)) (.fork (leaf 0x15623c45883) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xdfdb824c)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e635c698c3)) (.fork (leaf 0xe21a432849) (leaf 0x10760740c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xde19c17827)) (.fork (leaf 0x1d22c454889) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x104a07) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xd0d9a244)) (leaf 0x17a2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1e61d439853) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xb0d5a2b2)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x159eac292))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xed5d3254)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 9 3 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1c2344668c9)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x10210418821) (leaf 0x15222414809)) (.fork (leaf 0x16e2a4538a3) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f23a4738a9)) (.fork (leaf 0xfa1ec3983b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xba15429845) (leaf 0x120810)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1c23746d8cd)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x11762744c))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1de3ac578ab)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xe65c5250)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1be35c4b857)) (.fork (leaf 0xf61ac2582b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xb212423809) (leaf 0xbe15c27847)) (.fork (leaf 0x1d62bc5588b) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1161ed)) (.fork (leaf 0x2022043c871) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xd8daa248)) (leaf 0x17a2d45683d)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1d6394718a3)) (.fork (leaf 0xfa1d439865) (leaf 0x125e44486))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xb8d6a236)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1722644a889) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xf4de2258)) (leaf 0x1ba3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 2 4 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 19 5 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x44421645f584da11442f9c44914be110a2f1c3210b2d1786432860d1161177e04f82648ab721942ad402d805a28722e8c909120e097a2e5cc3d18a5172647088ba8b0b27a42c245c79c6e0adc71c45c59b320e8c6cd45b58462037a2d9ca5101b116c66ba8d84856337441588dd28b5b264c4ad45a59cb216922d3c7d304d10ae615c8e628b4b0ae4730459f927224dc518459d8a0613da2cdc7390e65165e28184f28b2b1b94314458793fe161a2c9c36b14fa0db22c8ce0708aa38222c7ce4d0a12393a2c6c825154a208a15cce5d0572397a2c5c7ed103d162637d86f904bd161e32787288b0b27cc51845398fae097a0ebc65103ae14e22c1c66912b515fe47088b48afb20ac4168a308ae3279c4f88a308adf1f5c40e456d885629f4216456b888a2a0c223456590b6158e46c88b88abb1bcc4fb87288ab7218c12f455992da19a42a6c99312a914e637985388a87109c21780a708a20992268c29f09a114e64fc87288a6f049421f45338c961af2298c3a1073a0992297c74f0a4514b640f8acf104514ae4e989d506cd1496485890d04bd148e417882904d1147628d84ee8a27234c46d8a3089cb22242724511918622f4518450f86760cf412744e5911a09a2265ca230992132c268c299049d133e07180e504c9133619c8337049d132e5118a1d09920f8c12782510585132650e83e3098301f405c44b3865e0cb4127438b908e0e2a252c2f905fe0992237ce7f1d1d0dfe1bf8cf088d70dfc677446586fe33b221dc37f19d510861bf8ce885d30ba4601441d85d2300220dc2e917fd105e1748bfc882b0ba45fd430386062fd2207c30317e510361818bf088170c0c5f7440986062fb2195c32b17ad0fde1958bd487df0cac5e943d586562f421e3c32b179d0e0e1c18b80876f0e0c5bf43b587062df21d9c38316f50d261a48b6286eb0dd45a943b186ea2d421bcc37916890c9e1bc8b4285ef2cd417b8327164d0ebe17b8b228757285c2d643a9812a100406b43a590b60e2e46c88b087131b1c55286c4870b09f42eb88510ba50dfe672828119cd013606b804d01b50d8603e807686bf243c488825e80ab288c161805505950cae5e5827f17990c0e5f4865117d50bce5ec8a5d17b50ba65fb828717f10b865c282e107020e0c5da82e916e62e045c882e1176e2e5c5d042e9974e2da452a8b6a85c30e141c4838317060e045ba837f16ce0dd45ac836105e60c0c195835f05d20b847468e8b15d10b861708af685d30ba4582435f86be2c3a195c32b16390c0e1818b2c85e70bcc59e436186c22d2a1c4cb8517290e165cb8ba485ef0bdc588827b16250bde17b8b1487072ddc1428b7887030d241bf8b6486930e041c18349064e0bdc59b8b3916622c945938b21162a073c589438386f22d1a1c0c37516a90dfe1bf837906c22d221bfc37516ad0de659f828316810dd65a6827d169d0d86179834916750bce18182f316550c0e195830316350cae1af832b16190d7e1af83611d163a24573436185c22bd21afc2e916050d26179832716510bce18182f316310c0e195830316150cae19583491d123a1c572434985c22bca195c2e916010c9e17982f7162d0bce18182f316110c0e18183271d0e3a14571432785c22bc2181c2e915fd0bde1798b0705ee0c0c7418e8115bd0c0e1708aec85ef0ba457d42f385e60bdc7428e8315c10bde1708aee85e72bf4174ca1915f10b8650a8aea85a7002454f800a859f002454e800a8573002454d800a856f002454c800a8563002454b800a8517002453b800a851300145208006850f001451f8006850b001451e80068507001451d80068503000451c800284ff000451b800284fb000451a800284f70004519800284d3286c50b8a2c84cb286450a8a2a84bf285c50d8a28849f285450c8a26848f1f9c00342438fca001a11ec7b3000508de32e80068467196c003422b8cb2001a10ec657000d086e32a800683f7194c00341f38bf6001a0f7c5d1000507862e4800683bb171c00341db8b8a001a0eac59f000507462ce8002839f166c00141c9800e165c00241c7800e165400241b5800e164c00241b3800e163c00241a380061634000418d8006162c00041838006162400041658006161c00041558006161400041538006160c0004151801215fc00541378ae2002209ac56f001104ce2b68008825f15ac004412d8a6e0022094c5310011049e2978008822f13440044115899a0022086c4cb0011041e2068008820b1024004410385160012080c289000903fe143800481eb0a0c00240f385020012077c27f0009034e13e800481a309ec00240c9848e000205bc243000102ce11e8008815304d400240a782660012052c12f000902860968004813f04a4002409d824e001204dc10300010266080800080f703fc000407381520012038c0a5000901be050800480d7027c002406981360012033c09900090196039800080c701c4000405f80de000202ec06b0009016e034800480af019c002405580ca0012029c0630009013e02e8004809b016c002402980520002013c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xbdc5c548ef970e2e721c1ce67070523b6732838291d7399c73548e79cca39aa1fbc3f71865238e1fb8c3085d30fdc1748c3487670ecc60d43f791c60fdc1bcc41d081e0de41ba8be491c70ecc60f48d7876630721c1ce6907050ae672d82b88b1f392c2c748d19c92163a3cdce470f35233e722879a8b8f388c2e348cd9c42171a444ce1f1111232e70e888890ef386c44348759b8621da351cdc110e90ac66df82b10d46372a158c2b11bad22de6a288ab8d4a34c2435cd0310d521a66808868908b33f442248a999f2210a352c75d0d2f22a43528cf70d2e3422352c6a51a2d22a66908d22907f331c41f469f998a1a7a20dccc10835229665e840c8ebb227421086a919761d7466646a98d52336a44ecca5112f323c44acc7911273194448cc51111f30ec445cc270d0f102460a4415977e0eba204c6a10d0e0f1e20a840917ba2ef41e346878d0e3022350cba908df2e1c5cc432796420c9a1dbcb1f064d0e0e2378383076e39d21c1c3831cf911be23786a1076e39ca350c3831cf5171e2e38e350d4238b22e3c5c71c7d22264448e330d4238aa444c5c71c79221e4438e310d4238a2443c5c71c7521de43b86a31b9d21de1588dda90eb21d43518dcc90eb0ac46ec486d90da1a8c6e4486d85623752435c86b10da1a5c688486d8d4a347a435cd211a5521a6434886b0d2e343a435c6a51a3921a66908d28908b211443486971a1921a63528d1a908b348469348439086211434b8d0a908b1a9468c48439a42349241fc37f0d721d7466a46b98d52338a34fc46b0d161d74669468b8d52338220dc465082e1d7466844178d52337a206c43b08161d74667440b8d5233721d9c3b307ab106c1bc8be108190ece3438c0c875f0ebc1d8c41708160f545ef43af8d0e302a193c3b30d161a7c1d88327075e1ae241dc9030c661bac3e442c19446287401d80bb01720b04526863e8f6b0a043ec87b4907328843cc87268e4b1464392466185021982084c27f021e04222ffc27d011e01da2fdc0490b8617fa26ac27d012601da22bc4530bf50c1625382b708ae0c1426a481b87262a0c1ca43858c1a1b9c1c2480980e2019c1c8471580d201cc1c84713872e294c1c84287943e1c54553871282730a1c229811b032e044409c45b38b660372056c28501591c463888a1e900b1c3c50f48038e2a287a2b4c2810f690b3e1678568817b02f450e476d8eda28823b4c76914411806142860084970a0412548019016288a3ffc80914451fa613f81088fcf030450e47e58176287205fc0bf14390b0e1618a228fc709ec01547e18582288a3e5c2b709a901b6141806c8f9309fc31442cb8596288a164c2c914451eee1628a228f73200c51147b3859e28323d8c2d314211dbe3b78a208f5f1c3450f45d384fa174a3b5c76b14411d9e3b38a208d930b4c2b943ef88ae116c517437987de0de45e18bbb177203ac50e43798d922e5c5cd8b8506f11eb65108769157a1db23d5c2a30552093a31ac527024a18d23d4c2310092035a368cc370da230e23d3c27b0b7e168a3cfc05b04c91e764c689508d731ae4599458f8b1e394a3cdc58f1ca11b263648bb08d3f1a7c5af468b8d162db23c8ca1f0bb61e2a3c7c80514451e2e50f873b0e211e264ae89630b090c066ab83011ab11dfe645873f19191dee6cc888f1b3503d651182c301ea0b123aecccb0e2e33223abcc99191629cc64647539aae20c46ac42c7858e288a3a8c0b914391d3e3cc87668e4f182c3b3472584ee1122391c125088d1c6e51182cb148a0b1a38cca1d0182291405e44b5896a050424347178f3a2882384c489036205ca382c64f0d791c0e341868504bd1bee24684268c6b12ec31a46d98cfe19dc12f46d5943e1c545588710876b191c39c872c87032144426825e8693036452980de86570e7c1cd8a2e860722d456888b085d31b5436c82e185d20c0c1ba8be706560b845c28349171a0ed2170cb9707022e845d982e117911b663438c108dab308c61086d505e70bcc60946d586ea2f8c207841d07ef1a1c607437587ee1b543648bb306ea0e045d146d5978e1b245d78ba7178a2eec52c8bb88d930dd41dacb97173d0de617b8b8886eb0bdc1a48b8e85ef0ed436486d506ea0de435c82f68dab1a7c5b046c98d162dba35ccb2f0b862cc2354ccd705163362352cd1305123452351cdc7080a3712350ce25093e389a1dbce6f059e39c21c1ce7705a639e21c0c34917260e0c345838116e50d261db86a10d3e0d22350c68b16e11a7e5ad8b5d0d37020c50e4687980a28843438c068d2f341c13c8d048d23287c4e8863b8c761c32346c64f0f261cc2345cb69012e2daa344cd511ac6359433ecd571ab2352c5458d428abb193c3c9855c8ce709a414282648cc309bc151824a8cbf1cec39c85228cbb0a0414b865b84a6092a32cc713143d195e4188a228a671154221421d8a66097a0fdca1f043a07ec38746558d82086c0f082688ca719143a8857c84371af410d86c08c8b1d4c3ab85228c7f0c5c18782648c6f254c55f895881df0e3407783928c6b09dc21f463191fa23fc12f46258ef2287401d80ba8c43123c213461f88a2114c132461b8912124451744a5894a0b1230bc50309f11856510876f0c2e1da22ffc9970d7917f64b28952893f127c4b78a228bf704442b645f988a6044421545f788a6) (ReplayFast.packedGroup 6 0x21a248ccaa31231238e59188e287672c8c1d94409963e2c8c20443f796460fda352cb2315462c7c3524989963e2c8c5518988911f2c8c58f888e91232c8c58f88908ebb2c7c5918aa30eba35ba5a3cb1f1646225a449cb23163e224a5a2cb23163e222a343cb23163e1a1a20acb23163e10521d7cb23163e0eba5a1c2e911e125be590896e8b8f2c842e348d196422342444cb211111232e59088ca926f377449b49339bba24ca351caa10d4521d65508db710e92d066ee8de0967f37746f14b3d82461fa259dc60510ca22c259cc27307191d660b8805302ed1d3e3a78a208eab1d643aa8268966f02fc52180bc966b0c7429885929667355c3398d58875b17044cb881c874f0e9c1d68a2e96630a5c14e824e965f27dc327873095bb35e42e28adc965b236445d4b2b918222ca594c2b9119e169458e4b278e562b0439448ef8e062542371c6e3143d0ba659188ef05d22c960cf8c2485d3238c1744b2397b2044c5ed4b21932638ba58fc32714392a865508a1c963b39b41c14b1b8c0a17ac2e94b19887e110c09b8a76962f1b446094b1584ee12b421f4b138a321672588c4bd095e2552587c3dd07ce28ba586cacf14720992404c8090e2a1f9a585c9f7120a271a584c26d073a1c4a3e7c7b70f9e15a2583cbbb01d62ee2582ca1d08a6114430f84cf005a26f205ac3d7079d02c605a80b106cd2c0e0258afc960327e450084f684eb092c579827515ff264c40e4afd805e1f8a420ca231082257c4004afb895e121a57cc96d0b052bde4b487b295eb264c2e0881c848f1e3c12387b884671ebc119871095e709c41254af180661f8a577c61f0ad52bb621f844704da2bae0548264950735c46c18d9115052ba628d84f895cf16447074ae59bf63832571c11b08a615aa3a4cc8b0e923232570c507059d2b7e53b85f295bb35f456ccd8d1b3d2abe50f8805155e1c421d7cb97075d0ede04089e4864f0edc01e832695ab34dc6a54acf81020e842c9419f986e067c61c4acd84ca279401a81789503110c54084468e0b37ac6fd41db8e0a193c0ed4ac598c631aa55fc6430e6208dc3624abd87f22ae606e80ef099d2ade3de8568956b0a9c150824e9563017c1274aa7903e2b344104aa5986e1b4c61c4a7b9bee164449c8dff1c1e29ea551ccf304c633d2550cdb907d236ea53bc44f14ed2a7e26787e49537193c4c6870503b7076c3624a83925e270c4988db112661a8c54146478e6e2a6a07ec7390c8d03de5dd8bb901ee03f41324a9d8f92097a0d0c1a10f952a6e39e8a308d8f36446d0465583c2077436341b3836a06cc0ee8654821b04345174a998a4609a454bc7d110492a464c68704950724e46f18a7b1bde37fc7074a7d8fbe262c4124a7b92de232c15c88cf11ce16944764a77889a28ba53ac73b04d1299e6358c7e94c7297c56685b91326208252fc5b91326207a52ec5d70ba529662ed886e94ab11342548446949b1cec2f4872e948b190c520c7390e6112d624784b4947f288c249803b058528f60df81bd1391191e3238730931f263c3d84a3b8eea1996332877082f305cc52d81789473096c1ce836e946f03d44f28172946b265c38246798cf219d412f4a33828e093a516c3f9079d090e40e881f04861952337c66f0cd6097a515c67b1453264c4a84a278f7629ec1644a258c8e166a3e9c2690a461f4c41246398cbe148c31c880494371efc2b44a198eea19c43b84a178bce1cec3998ab50e5d283e3de87b4927b23dc507493b927624f41344a158f7e1ed2508c67112ce256a507c7c10f6928364fd89e50102164a504c2730495281e28f84ef140b06fc0de824e9407095412549fb832e066c29849ef82861d9a4f5c2190ed9047e08f87e893d305bc531817093cb065c0cd826493c7288c12e849d0585275e01c819b02e9275601881590fc5273e30185d293930aac156824e938b2404481825e919324043e3c7d70ad10f961f288c91445098613087c71445270e2e28da09383288433287750edd26fe51086790c1e1d9a4deca1d0fce293c3f249b38a4e048c21f49ab810202f243bce0b10ed269e6f48dfc934b37a46fc486d9bbe36f443649a19b3a36aa4cfcd7b1b1526566ad8d6e931310346a349839a66351a4bfcd331a99229645288a892f332446534977992232b2447c88f18f522de6338c7a9157319c640488b9116314a204c409185d227660b8c2e912f10246144895982e30a23aec6a5116e3572352c40d11563522206c6a5081a210c3ae8cfa8d4b1a9469a440d9126103444e8cbe9127224c44b8ca89127224444a8c929123223c4498c7c911f223c4488c68911f222c4478c5491171a1c4458c3e8d0f10243438c2a86c309f400984b306c1102620a8409183119ce18b8837107a0c3c33945958cea23e413f864b0c6616520ebc0970e2e075a263ca0313c5131626384c4875f0bdc5d583af12e31a845e0441585ee1054237c46f1759171e2e3858e91a3171c468496f919a23424b0ce051c29250e7028e129273380c70949379bca37d2499cde51be524c66da8874925f365c6d3492d9b2a369a494cd971b4924966ca8da4924735d46c3491f9aa6359a48ecd551acd246e6aa8d68923321ac69f483f996620fa48bccb5107d24566448c9c920f321c64e48f59912327a478cc5f18e90ba61748c4a91df0ba462442f791de))) (q (ReplayFast.packedGroup 6 0x23fc5f04ce191c2182c46088b4958b326432a877f1589337e141861e9227127c489842699bb1e4c377825f0c921cca66dcd57107a356266cc8c11171335e36d8b76998710e46fb4cb987ca230451f4cb78c1e0e925a8c6e916a132b60508448994f1bec2468c9f814e10ba64ec12501a1292e0448a4a9937257c4c2895a836706cc5314c918c9a1f22644c49f12a52c2e3708b0a990f12ec29b4c73812a0fe41c64b3f9972086465b43f7967e0fdc633ca6b18590fde1fb8c4494d730dc61c8a6b1849317e6b683251ad52e8e1eb8ba28a6f146c29b4c3d91e6263460bc96512b5300e0a78b02980328741f18bff80761d425fec19d033228ba5fdc3f90099015651183d304ba01525fccc1317da2fde6208c43033e309444a4a73846609a248ace0d11110c066af830116d123d648a88f5191632346418a7318ed24de460884f117518e631c8a1e90eb21d449b493390ea24ca20dc41b1089238e4718c44967f0fdc6234937967e24da435cb3f1be121a64348aa310d635025fac8691a792fce4348d3a8d4736cc3514219843228725f2c63117c92f2e0c68bca9193217c46449cf8dce175c4e74a15909a283a47bc8f71429275614f89d497e309cc50147238a361c8a1b0c00d06c1278628489e097ab01245ea4bef863e0954330465d866209cc32e4a27944e288a49ec84d12792fb646b889c935726ac50e4beb8112036a5ecc6df17b12fa63e28a2297cf36c43514be584be1b6432486dd17c1113624a844d085d2f7e4258bde97c318cc3e447d58faa2a6c1344bdf86be2f764e98bdb8dc229fa5ecc5d717652f5e1fd83ce9493036c52480dc926324c44994bd5827e2bf25e9c687168a2f462e58b249497036c52580de979f23cc4c58a109683367c158cb411b5a0ac25e6c7670ddf1bc4377825e93b327643d94bcb8c6204d63e08568826704d409980da862735646ab831315171d4c51149a19aae2a2c6ac486d934221b25e4c7930edd2f1e307860d0ba12a5e46c8a96978b127c4ac4bc38e5e2acc3964bc188a604745404b37966e28725dec0ff04c92ede63b877f18fe325220aca1d172e1052079c43f01e6111a5dac85910ba097a5d9c85d0bde174a5d8c251051e2bca5d4c03105851d5e510825f0b1218343b343ef81ce03a41f784ce8cab326c3ab8c7718fd091e3c782470caa09a25d2c3210a3e185a5cec84f16551d566458755191929e651182c714f21eea5bdc52516f52e6e511848d09492e6659f8dee937709dc38947798eea1de40a38b8e92eb1ddc4ba87b28cdf29e41b540d1895e10fa059c4af088d026e50e84e909d6136c2a785450a76288404d80d1021e26ec4da89b90cde051c3f480b30f5a287c24787790eb205dc04f826508b62e6c4594b3d8c1e183412f445b84b62eba059c1470fd21944247860b0c1e18344e285f7085a2cf43c9861f089a116c50f8b27006a1d6404b81750166013c53b83f101b919be4dd8b77143d0986510860f0cdd034604d827f1442136c27184e901a22db4307860d04be09843ed4a7f93f2271a4d8c2790e251f6e2b487d70fb61c4a130c60f04fe183412f8a1d04c62ebc3e0810f04c103460688a1c8bbf0e4c53f839081a3043c5cc8ba9136209fc5d2855b0136288427184eb09d22ec40a387e9143e1ba44e389f9072e03443d68b9d091e05dc3ac85de9733153c5d2809b09b613a40878b99176306b450f4b99975e09fc2ad8b9911652ebe1b78a4f06d12ea6202854f04fe2e942ad88b09363026c26d84eb09d226c45d48bad93a6287a5d4cbad149e0da45d44bad86de2ea650f89d104b606b45108147091e043c2b687e9014209943ac8b9d0f592e965108a1f0dd22df2337c16502a619bc5104ba387ca22ca5d0c09507252e7e02285b2973b1de450f4b9b918228745118b8f89262e3a5ccc1471442230450e8a230076124c0b88a1f0ef22e5637487ac96fb2df4510466f8eea19bc3b44b938dd2274c4e34b918de627dc4e34b8f807605c2252ca2305261292130c7bd04c21bec5114b8d824210fa5c5c097012a15723eec7dd0ad12e264e889c68137123c275809a97032de45c04b8796f22cda5c1ca2307c628fa5c0ca1d006e0f8c05f41ad94421ba43ba87ac835306a40d6832a813728845c0809b16cb1ba450f409b81362d925c0c1470211026e04d807b1442287c3ba87790eb205dc04f853096ef2ddc5104b7f96f22dd25bec793137d2dee4fa89c696f3039450e4b778f2627025baca1d0ef200d43f24b73822605d25b8c7750ef205ca5b7c11108a610c2034c0d900d2035a5b6c60f0ab52dae5b0804d01de09925b4cd431abe35845b3c7531a5e260a5b2ca210f262d8e33d876e88b7133c22d8b5496c3038c04580da80df1d4403787e496bf30dc61c81a7035e09925aec40116b702541c6452b84ba14aa5acca2304ba123416140a582e202940b94b578ca2193c2214b5581ce03a45174b53820609925a8c79914752d3e1eb83e9117110565838414969b288c3f08a8705912d2e4708b498c1622c2550c3e5080a0ee445c489784c615a2445cb23184a28741938b97112e172c58b888a95072c845508ddd1aca35cc6af8a8294f72c8453d4931954224c2436cddd154221b243bcb2110ed0ac655082b091af2c8c46b48a595462292206cb2315462c7c2068d4c908b2a8c42248699546) (q (ReplayFast.packedGroup 6 0x304c1d983f71b6e31846378c771906287c3bf8c99144210545fc8db518d62edc658869f194232ac20d8bf5168623d448b8869172e287436d8d2f1a6e1a246a88db31236248c1808e63944239764cd8e5c86032d2c5d38b0717a622dc4bc88a5060239866dc8e5f9b52385c33d879316fa28ac3b38bc70c1a37dc1af8bb89cbb19ec56b4e5b9b8e150a16dc77f19290b1e1d482db05ca0b1a72ccd891506352c4bf8d431a5a0b9c16e803b093a0f8c1664af591c22bd25ddcdc71ca92ee67218dfc81e32eec0788bb89caf100470e4dfd9bce16446fe44a1944600ec1f584a11c4939562178a5b085122f645e88d51171394e24d84ff07b6085c167410d81ce03a408684ce9ca303940cd806c9c9f354c04082649c9b1d4c6af4e4b8ba22542724c33309dd047e09d811e9c8f0ccc5034e45812a08c406b4e4180be1d42393c7950e4d38fe0cc8d2a861f20dc18788a50da6384c4bc4e3d9abe355c5118c130602357c4528d5912f220dc18786d31121275636e89d4860334bc1808a22821b04440864b699b7226845b44e3b9a96389a71cc02f049d38de4b28b2b0c1a183c31889589c6b06446124e33886a10cc2298b529c6332bc34f4e2f9412093a716ca230076338a715c519049e133459c4e2980ba2ef2620cc411b69389671282c295af255456b89509c3b0ce470e4b1b8bae2c6a713cd5f1b71389616887e09c4723046e9471b85ba0b9c38d4e21880a0f1445c4e1f807a00ec3dc4b1b8dbe2c6a70ec0910719386e63a8c6c9227254448989549c2731d445b4e0b8f3636ea704cd391a95087636c821c9c0f22dc6ad4e059abe36e46be46d3986e30e45af82850da537f66c48d831be137e66c68b409beb32ac20d4df398ea31b463f4b53872e33945a94df19b22291e49789c312622f9c49c8b991bfe383c4abc8cb16510b2e24f89568593288c1658a470591224e44988a49bdf024406b4de9967a0e2a6f2c47b170628726f1c3371411378641b8a969bbf35fc6c68d9f8b8a367a6eec0950462147c5248b6b01ce03a40888dc7084d34ae10a817293ab19345f0464581162922320c04913a918ae31586411a55047e0de811e8a5f19142974ddb8cc2093a6ecc09501ad375e38b87669bab101446c80db099e01cc069838e9ba72cf44594dd1918222ea4e7c5ed139d1d3e3cc874f15861daa6e7c9831b81338e51183d9058518ee50f89df0c7504a6217842b0a1204a248ac34306ba29ba3e3cc250f8d19de33b864919c51f1e5a389148f831f0447e87c69b9b1f043e346d792722e6436b4dcb91122ca248acc75162e2f4a36bcdff1bd6383c6fd891516511b4e36986d704d136b60168dac931326246e04a258bd6289243dc8d310f6191c3964dc989f6142c27b48358e761ce4323883504d119862668660919f233c6dd4dc789f613fc5174dc58a12277c2134dc38fae16325e9cc4d170a2f4a541cc5f1b0a2a0a445cb85189a222a53dcd8514f5370662f8994881b31345c28b3f0819248e62f89229b7f317c2d84409970a10224c4cb85189a2622447cb85189a223a448cb85189a22425a3cb85168d224e5c28c4d11252d165c28c4d16891a1e5c28686875f2e141d74c75989a172a174cc4d05d2317662e8c749b7b361415c4dbb9b0a16926dccc5f1ae136de6268c589b6b313462b4db398be35ca6d8c67b12ca23ec2d64daf8a060ca4329c42f086613da297c6530a5e15f26d6c03f0fc529be27b8a6f09e136ae01982c294eb1ce453a4cf3806633ca3aec4270253044c3d7410d88560434213812908551a966268c5f170a1a944ca8d8b0eb92ca66c288d11651369e4cd84af12a13696482879c9b4725dc20d4d9d821e366e24e81709b33259447d8952872309cc1c8444b8f2a1b6c50c407380e6016c5de409d813a112a6cbc11902161fa26caca23093a1f826c5c9a11a85361672a85291cad2d0e6268c59168519566428654823f043c08f4c4d989a1b8c6274d758a060ca42784d6b8b7e2a9a4a0c05704c924ee5cc8dfe836b07240da893b128212346aa4d698a3e178a5d4c3e31751359e33d879c9467053c5194d5b92f222926aac50304ba10ba6a9c53106420dc26a6ca1d01020f8c59b4d41822205d269fcb85174e2c1c3434d3d84be2ed42b44415970a105269dcbf31a9d34ce42c85688dcf1b94373825e8ce719cc2c64b8d84ee2e32695c6830f9134a601e803b0ffd349e132825b0a85349650e80e519d52d6e2938b5a9a47016c6754b5d84ee149c5ae4d218742022c40d4b9594422e5268fcd570c7e356268ec0951a15346e6b186891aae356466d8d37106e1d5468cc41b1a2f32546554d0999ca342268ac31f049d344e1908a729a2328ac5104d0b9a160e32687c3211a1b115c5394d0b951a0e3a684c61f16ad29ce2988b090726022c132430192fe0c023c5c78b14e5341e08784269a0b0d9c038836e9a07048c084441b967e106a452cb3f11491a7e59f869e922f2cfc48b483f967e20fa352cb3f0d49262659f89888ebb2cfc3ae4d018a0610ba67fc2770b192a7e50e80a5153d0db6132853104ae0db267ec24f19f3043c67bc61f0ad933d61c98391080a09e44124cf380921f8a1dbc36f06d6095c1db4cf184ee1c94050843e99df14041674ced899a13ca675ca1d006a26f2674c6491075339e42d8a7e99cb0e5c035838c99c7) (ReplayFast.packedGroup 6 0x3aa428c8ea1066612ac2518a1d118202fc1fc83d7161202d423c84691d563ab443383a31362206c04b8eb11133287c36d89df0f8a1e4439d889904321ddc3b9872f153e0d7470f8eaf09ed3ac631c8d290b1a22b44f58a9e9d5f25cc2c24ead93be1f14437869b06ba2cdc1b8839f16a93aae10b8cee9d53230446c8ea91d23190c39c8e909d433a7473184b11d422882754cea714b3223452c4ea78a462a642dc8aa6953b19e454e4ea595521cca751c02f0ea13a864b2867b1656256c74fc60f0c1a18c25d0c51f17413a766f28e629d371b6c53a82869d3322ac16d451d837a147274bc0a504c918b631687c89ce339c44764e9596e61eba187cd2f1446389c44d8d571ab20c3c4c14e93842a26f2748c73315522912747cbb71be93a362ed85e90c01212647e884886bb14041ae4e8b875e2252744cd631bb91d56713889b19b6260c3aa8d5a9c0f287c630877f1c0d02fe23b80be9d0f0c84195839297b716545ed4ce98c1a2cf433c8ce89d0b024406e4e839cda37c21aeca1d06ba0d8c27e8e8196aa2cda5edc93d16792ac66c98da0817f02fc50f8a2103b22ac44e98bdb121e244473e4ab18a062ac273ecb3d1659342604a8a489563288433d8d091cfa2a4c72a843309e6288450f899b1226043c50e8453025e14f41f786db086a2a4c3c9876f04322ac273fc1cd01bd06ae61b81ab18712ac650e83cd077e092c3f280bd005e2ac273ec0bf1cf7076473cc8c10ac5342605f8a210cf6342273bc60d165934264cd896512a9263e4fe898e8c2b1b6c3c9841a898b038c07380e51a1102fe510867b1442287450f84c514460f6429e803b025e02fc4cd8ad6817f12746ca8e2d022a0f0473b86db143a0f6401d80bf0d361f9410a8625093a106c30a81290e2e036c53b80670622187a2b0c21514ed13165118a1d007628840ec899b025e131450e8a230aaf127438d44c595ae2d2c2b183e5093a365408a8e770fca085c2ab8561098a064425f4e7781c6016c08380e71cb525863e0870290f721ac6ff85911c1e25844ab487990f2236c43d43b787c60eda315c9090dca18aa48bc91710d120fe41f88689ceb245c48c4e73907e2462475cdbd11d539c66de88e69cdf36cc4914e6d9b66360a6eecdb31b01238e4718db687ef0fdc6db469f99621a7a621cc431b69177e2ef8cf495231a145484dcd9bba2882393c72714411d3e3a78a20909321246e64ba99752288a5a8c60b16a12f2e0b28bca970f2e1c50e4e538282123c57d4b1b90a22c6a4eac53d1ca523e647c89d48cef1b7433b4e6b99ae2882734c31f17e1399e2e8825f17ca10ac36e81131921399601a80e50336010c0364a918b7e1e4c5484e6181ae375a596c8c11659397e38189549cb3039c0748b55021a371c2318e548de319ec6ee45878de217bc3c98586973f03945cf4e3d84321da2679c29d19e538d62f78a5c9c4b04fc09d824e99e704fc6794ddd8f261b6c3b34dd5992a368a53ec8d914f9358646e8dd09a1f2d544de4bf998ea22aa5ddc9ff0be21e843278b2695b32b64351492b9a4a14c20ecca21143e1b6c510899b03b219ec4a887931222243c59e876683b30764199851917761672493c92b124e2c9a0c8c19303220d225ddca210cf607647318a1f1336255424f83f9066614643c9876f077e2dfc6864b4382ee290c0ba48a597f236d244dcd611b711ea621a8e330e260a0c3c587c3113621ba20dc6250edd0c0638b876e858f133c52441d998c2287c510841517f236d46358b9718260b1c595860b174e28745838bd31156266c71b88c1117210141d983f7168636dc63788f5194220fc32a8caf0d3e21a418085270efe1b6c64a8cab08362fd43a9891d17761ea4202860b0a4e12ec17a88191bb216cc33d879303b22de40718a351ba91ea66a18d4f1ac636cc49187a9184a397c6dc8d5f1a9634e44528979112230dc61c81af835e343a3d4c095095212e408f87a9099a37726eac61f15012eee4cd84a1893e19ec4aa42c7894228841808a1f143a398c36d82c71a8634bc650877f18c210545fc8db518d62e5c6098b4b174e2c1c5e988ab192a32ac20d8d371a960ecc1fb8b431b6e31bc47a883f12321954657869f17e6353c48d8d1b1b66248c04a8a23093a17e429387931cbe1dbc6dc82191abe38f46ab8d591c6a375416089a1918a22e2250c67b14410b1e511849d0076129c25b84a11c4a0f7c33d8727058e0884206ca7717750c065108c1307660fdc5a18db718c231bc47a8a1f133631dc3bf86db1906326448b8a1d172e10545fc8db518d62edc658869f10d210346508cab08362fd41808b2b1c6e182c6f38ba7160e2f4c45b8979114a34e43448d511b66246c4918e611826182c5838ba717a622dc4bc88a51a721644307860d1b52266c70b867b12a22f1c1af8df71c86268472c4d0981d2396a206cc1307660fdc5a18db718c231bc47a8c771906287c3bf8c99122e288420a8bf91b6a31ac5db8cb10d3e21a45cb8a1d0db6266c6508cab08362fd41808b2b118238dc3058e2111722e9c5838bd3116e25e44528d390d1235446d9891b12463984650877f1826182c5d38bd3116e25e44528d390c1e18346d4899b1c2e09dc25d8c250cf61e4c4a88bc706be37dc72185191bfa36e47268819081a1b0435e8c37035e0c846844e619a86352c7268e608603)))) (q (q (ReplayFast.packedGroup 6 0x3624381841517da31046358bb70d3e2fcc6a7891b0a3217e42c880f7133628840ec8477017e10f628c8a1f15a2211c4778853087a2f1c45a8405071a025c3c9892681ef37dc2fa80f7172e32843938df5174e1d245e988ea915f28744cd8a21017e076423b88af19c3127c5e2823d1b4522be50f8a21017e338445786f099c30b2c0ec80bf133628840c8cce108ee346c09784a9098a064205fc1d9017d2fa64878e5e83b3266c5108be903b212826d7c70311f2097a6d1c8511cbd23be426885111dd2d164b2895883b3266c5108be903b22d1468dc84d10a2337e3818ad6968b266c5108be903b2215e18988530a06194a316c03b07b21f92189c85710aa1c0c5a241d997d2076446c8a1d1a36288c01d82c313360b2c5108be903b218b425d84a90972346c1898a1d144600ec50f86db13a6339c48789111bd22cf41ec8e350e0638f43c5c4c50fc90c4e7218a1f0efe31dc60983b307ee31846378c831932067c5cb841517da31046358bb70d3e34bc5f982e9120e245c6a18d4f12362874511803b0db6385c1898a1d144600ec3ca85c91696182c4f789eb020f0f944ea83c902e61f943f08dc9020d0c4e69f84c518ea22dc6d18d370d1239bc189850f8a1e0f641e187e10c4a2cdc5248de10d36019c3c58cdf02510c4e50e803b11b21b6c3bd8da911720f943128b370fca1a6c10a82170252328453b84390626381a161ce2d058636ae1f288b8820f041c5fe4d1b97d218b450f8a2103b2330e46c8e791ba239dc3078bdf1b5d2fa625782ca92071b6c4814b67943a2e5c69f4b4593722542599c01b00320074566488f9ac639ba41acd5b0efe287a3a4cd390d12352c73787491d051ee628c84f28aaf287c44785568e93389c5b3889a8c2b1d4c69745578efe356a1dccbe90f710c3e6a187531b9d0b2e51082cb0db6287a165ca210e920b2c187899b095a2874253812f0aae287450f867b12aa259424f84c507c61852187ca21059612b41dc8853108e1464511867b133625544b2849f0bf226ec548892a85970ee451087930e9221444268679106a36a44cd8847109e390c6c48d4318260ecc6128c2d18ee0fdc1748a1f18c21dfc6378907190632641878c13077228843a4879310a2213433c8835143e1dfc63b83b307ee31846378c8319320ba44838da91336211c4278e431b12350c6128c2d0ea633845d383af112a310c6358bb70d3e245c48f84771c2e2b5c1658a1d172e379c5838591168a22dc6d18bf51a9e358c7378e831c4e352c69c88eb19410c3e6978e7508ee385c56b89550596379c24f84150b2217e444a8c4318d62edc34f8bf31a9e246c1878ca0906b22bc3b34833906620d2548c79304321dba165cdf715220b2a3a4c7490772214c5894749909e0ee2165c6d91bee330c2e882cb1ccd0c3e6a18d4f1a5e31dc6218c6b18fe2edc68d8df51cde3a0c69b8a2318ee352c713830f0e922cca287ca23143e12746e28a17021e0f241dd8dab0a1d27f646d89fd0f461ec21dcc3b91439381e6f38d371a96389c7368929126229ec5cc8be71b42364c6bf8dc111d6260a1dcc99b14420ee473d84a091d731dc703438391d60e0a73dcec50e363ac47618e7a9d8b3ac40ec8ec3133618b42fc8a1f1cf2288c01d8a211446236433d879314b2158c1c581b307ca183430787e11bc219cc53a82690fae17a466e4ec394423ac450f899b03b219ec36d879314b23b0c75881d9017e3b02761ca231c5a00ec1ec82910fc206cc2728de108363a361348a7501d63a32760ca1f11b2374473b860f17be0ccc5894d618c16358275fc08b01b93ac625783b89c73133c06f49cf8a4a2e421dcc3b91bc91d6e088842b015205d21dcca2107723ac475c43b9817e18b47588a1d091e287c5808e631d76146c75e84b1095a071c31e88d91cf212ac25184c513aa28f433d847d1ba23adc10d871704671d6c119869b166e0f441dc840d0b66036c10a85c3011e273c13a8e388437086c2e185b307722cdc34d81fb0d8a08ac11b88049d7b1b8c37484ee947b39e428d8a3d0c2d3aee25688d91cf2146c24784b11d4e140c6808617050a150c21a81bf037a28f4125824f146636b2580cb011d730ca473c4b01943e1b6c3c98a59096212b446c8ea70a062c045264eb7837a340a758c62d091e287c05f8eb11d670c8450b4eb186422874316848f0bf23ac466c84050a3212ac25184c51d663ad634d8b371a0229cc69283dd07ce1582759ccd9080a146431687a9891e17e450f86db1182340453984350f520e5c1a78b7e9d63287431689d5066612ac251848f017e3964750833311820ef41e18e9d0a3218b4757c48f0bf2287c36d8d0114e62dd43d44ea187f202d274ec69b166d398e28489d314dd29663c986db1d21285e28489d30ca523961998a16875b1f7c47283ac939f1a6c3f3463d91ca170452c89cf0c7a207252cc79911ca17041214a1787f22e82481c8e10f2a285c48145c98c161722481c5230fa616dc29646a39bbe1a8a37ccbf51a9d18b67578a1d1cc602fc3168ea107ae0ccc1fc8a2d174228f41ab8ae88bff06fc2ff462d9d3a398c25680bf1d5e288425888d90f8a230450f89df14b23a9c3168e790956128c1948a6f06b918f63eb86788c5b1f144648e770cf239f437c89030c7a18b2757ce6309623a743e28a1f13be28843c986db095a) (q (ReplayFast.packedGroup 6 0x1ba426d84e30aca22c446388bf07ca17843ad81a30cea1dbc10c877316f619844e88301138a3bcc31989f113ce15c4328857d12e6163449082790a651d6e50e88d904c61ba459e87d71a6623242c689ad136a123c12d85f7099e2cdc34d80811a4e2dfc2974661943a136c247825b0bee133c4d5846c8a5f1c4429789990f6112263c98a2088ff287405b84e909c613ac2008b95089e003c0bd8ef904ee0e62236c4cf19d609921dbc9fb076d113e3d58e6686e3123c683430193a227144e3417b81160244330416981c63afa04ec489143a13a426d84eb06e2122423f847508da153c50e8a21016e13a426d84e30a76151454e827b004e00a404e84890052009c23f854f143a288437484e909b614ec2a2884f10c621947678baf121a19e41cf8ed91256133c10c80b186020d2204ecb4b013a274c4608e79173a388477380b102d21ef4475860d138a286c3ed827906b20d3c21f8449170e02846a941699caa109c686844d089e2c140b48e9307ba1d72058ca211cf23b9c3068a1d0fde03946878bdb1de619445848a73088e1174555409d943a2ebc5108b4b04f61ba41ce839f07363a4c555818d013a02c426781a5014f04440bd409d86921c5c4e088f7031a1d6c0d289c514362d0c13c80a7013923de29881a900da045c72a89c511ee397c50d4a9d89d2136c54e884f1df22eba1b8ca2307c63bbc04083a106e13bbe04d8b9509a132e603e8b369557287451087ef099e3b643068ef08fdf288437489bd0692086438b87ee953b13a426d84e309d62a72244ca1d1706153c5108eef143a02dc27484db09c613ac2448a9d02ca063450e814f15fa36b465c8e790f7a2aac7738d0f138a286c3ed8ef506b20d3c0628b369973053c50e8dad175e36c477b4a9d953a2e5477c824f175e026c5558ee68913153c5108eef143a1ba405b84e909b6138c2758b95146612245d78cb91cf2388c710827f0cea0e4c127802f15fa2a4406289bc953b13a426d854f1d6223645a783671a0a2a7277cc4eb172a0e843304e93943a00bc5178b551d253bde72a848f084e029c2984ef584f21f5c6854d0f891e150a244c0b709d628745ca8a3314421ba429d854507420e7c04d824f005e36b42988ed90c1a1eb477882190912343a76cca1d14421ba433c8ed89ddf287451086e9016e13a426d84eb0a761514427886310ca2ebc33c83a1073e026c5ca8a33049e00bc6d685311db31e4c4e0876f043226f4052848916a91d7650e8035170e1a6c3ae4bf1832e066c4f2826d1db11d765b886e91dde1d725cac09106c12a7603e86618136093a05bc2551bc619842a2853b09c6136c27480b7143e0954064846d08ea11fc5f8843f0ca211240508a21050214c40d48a1d006a2dc45ca860f0c1a3494779821515392fc65d78a1c953b113419547ef972a1dbc30686788cc3153c27184db09d2287c12a866117e20a640648a231442193c5c587ef080a23641c647ef932e0a042f086790fde149454e4bf189d22fc2777c6e916e21ebc3488b728fdf183c3d381cf116a1fbc40f4a9d8dd20a047798eef153924364708b3b1219198600b80110cc12dee374825f0a4a2dec383864a9de71ba412f89c50c662a72486ca210cf220e205bc0b704a62432778ca210dd21eb40d68219014902de274890d016e3bc427183550e253bc62a78eed9d62288a486c54f109e0a0426d8a21143e3bc44608eb11c4638844868eed1442287c374867515223492778c4e9002e005451184d1141124360c181550dd20a0448685950c963bbe08986208c97192c54e4eed89d2138c6f1827308ea10fc22480a116a53bae10c8c0095c30f9c5704adb95b6254a774ca1d07c601ba337c66f06d132166358c8515893b9e00f8019011614c41c9406b80ce01ac1b44ee591b21f7c40e476984321b8c3b44ee38742022c07180ac9dc309741b84edf8a4e0e6276ec49f12da05da76dca1d144600ec0378a369db32d4c2f94b5b84e62d6a76bc3d717ad191607186449dab096c4f24ed3974e2c1c5a3430f9a5a0c3a4f7c6db13dd186604b861901ad3b4651183d316b125060bc80a512813a663798e989d9f0c941ce8bae9d9b14c45d74ecb880a20726a0c53113f63502570c49b15c103b630f8a770086088c07680d8965337dc6f68dfb1c222ca243dcdf710f5276646189d89d93274c4e74ec78a3613ca762c61f1d8709ac2244c9f993e109a758c8471cf13a66028830101b13a0e50f8e6a8897182c2254e7b846a1b2273bc14113ca0652733cc03049d18ee2eb863a9cbf09e42244e35824a02ca703c60d17b12ca65948ae511112d2646e8b4895cb37dc2c88ae4908321043234dc98e2e03f2678c51919e137163078b3d1b470e042b44ac780a208c41d447878f0e1dba396c72b158e1cb2676c517145d2fae07d806c971b146458a459f8b3e24d2568c51f19d92aae4608e20949714645c64a0f81c6292a493c11b08a62a02477cc6118d63a6450f48eb9216283a457c0e317d51a7e118809507f22daa165c76915561dba0eccc950d3d03de09c8264817f0b2c25d80bf03b2266c51084771a3628744578a23093a076407b8749879a38b207bc8af1a5e31dc60983b307ee0ba41658a23093a287c3bf890718c231bc6418c991cea266c51086db1bce02fc0ec84770626390c70b8d43033e36a4423884d10a2) (ReplayFast.packedGroup 6 0xfe43224f4199e6093a1d3c25904c906c60d883a6907320e45104f27984a1b447934ad382ca054c5694f3f87be106a79ec40511c2035a79dc7c9022633da3e3c7c7116d3ce633d898d12b53cde33d8c3c9e6b2a8459b4f31923624746c58d4e9a2714646894d3f98c23212477c5c1132e19e447087d91039229620a88949117105445288ef1a7e3cc45d38a1d160e222a799c51906662af269fcc13114a23bc0cf8c75143a2e5c69f8f3194421b8c797c67b0e4d3cb602883fb01ad3cae1998c729e53133c1f7826d0be520e633d88389e4f30b46204f25870233626face31194123be4778df519413c8e1958bae9e4300545164f1f94460a7c5d4483b84fe20ec3e4824f1e3b044c31047bb8042008c00e850315b51e7e3f280f50f3d0b6616c87ba9e370fbc52449418fca01bc4a0476d94421e543b64a4b8976292a78cc99315ad3c5e6418c989c77350c3a98e3a9e2b0c845894f13822627a2788c047033606520eec1dd10491cd61348a750bd21cd2569c7031e0525ce7218972916b22d456988b291f31a0c47c4f0393162542485c90b0fb2225a43dc5031e0518ee51183e30076278a22eca1f0eea18ea22ccbe7056221d443d43ef87de116422e8b549e1f140c58643b7876e05ca5ffca1d04322ffa3aace270eaa3562786c29b169536ae1df8daa9e17115c7718f09804215c2783c5f504c93c16256872487330c8429883989e07146427c4bcd8f262f32780c3811c452bc60a7829f15e13bfe39881f30e513bf653b842c944f17a444688848f3f01bc3cf8a269df7097c3eb8d3c9df328740718d4c966b0f5c59a4ef7908e336277ac9931de13bce28c832116113bc63188c169ddf0f5c2b84ee388ae2b6a76fc04306913b661568bd49da3124c2688d608c43095431043b9944623041dc4ecf84f233fa763c5031d8d3b1628d8bc09d87127c24689c48eab389c3aa88371aad3afe4cd881c9d4b153c733c2a51ccd3a6e45c83e50ae13a4e13b840107312b6e132861f15b5399e1948ed69cc3238449b4e5f891e115a2b8ca1d099e15c41324e4794460a6c7684ced8a1a33b2714c111032e2d0a6b5c277136535860a08afa94d3026c30b48e391c630dc1fb83b313df304c5348c388757287401e83aa8ac3114c2b0464b8f2a27ba0aac1550c952a465488a209a1f3a6c50f4b2d908e2cb2656c62d14391dae1f38eaa8de31bc451045ff8ed62882197c32f0bfd329e0408ee295c3085c5704c039d4a1cc230cc7170c310b2e1658a2097f70aa46014be9803a00645af4bdb8046007c5af47f59a5e1fd469641358d0a1c0c341838102692e564c58c169713149c2fa4ac3885a2b0c0bb4015802a121475b8015140f0f341e48527139206fc30b4015879200545118a2114560a741e682970cf6281c48789110f26288459e87678de61d9a00aca21079a0f2400a87578a0629ba00ac67b002a0f0c1e4875704ee2ad4594827f13360b944a8890f167a2e243cc876716c92e261d487170ed6287a594cab5054a19ec6d289b28eaf19ec6cc8a2b1326243c4888955167a1d5c42d88d91176162c2e185c10b7e37642c48a511cc11d5e24f8b3d1326149c33d8c7304f22bd457587170eae1e9c2df87f310412bae2938a9d1a1900561e683c9001a005413e8a210cf6391c2938b29144200541e6800d1c8e0f0c5c48aeb16c92e261e48015079a003472383c30cf6369413b85271782024c5bdc5311dbd2ca65158993121e24441af8be9167a1e9c2df87f3104235ac13c8c7295d719ec41c8b9f14392a7604a8bfa94c3112453084448ac3287422884cf153a085c2b04adb84b63952561c75915d52aae50e803b0eb92a7667589ab0c3d29e60a0848f0ada2d0c22885e0948f16fc57f4a43892629e24fdc8471ac1079626781e516a927c630588e10605279e4c58bc712a11dae3b58ac30ecd271656d89548c3b03ac30e49ad9a0a38a41b745ff80fa17fa4ccc26b190d25ce6c98a468c7718ec50f48f7880a0fe445a48eb92ca18da464cc410da2229244fccad087d1fbe25184ab16a91ec66fb886b1bfe2ca22b7c52913f213ba299c4cf07de3b0a297c98d120a2be2275cec504c9138e46c856e88ff1ba45c4446d8462283a0d6c25d194d05ee267809c816f213c12d8ece813b093c02483488137287c2478a21035a182c50e853308fe027413186e9016e13a426d84e309d605ec1f288a3113e2e545848a33013602dc2758a21035a28742998b95146613a42718b0902f6228c04e82630dd2136c29d854501ce133c3d8832b0f2606944e081111685026e59b869b06a602044d887b1013616342368265049e08645218dad007e1e4c14f87ef144615a446389ad136a14ba3d8ca210c1a183c2fb89c50fb633a20bdca21035a287429980b709d213ac5ca817b016e13ac5108a1d0a662e5451984e909c62c24374802f0f2627043ae821916c505ee0bd824f1df209fc40d8b6d1c411d7650e80a50eb50dae2e1881c835b027412d848f016e13ac50e8533172a28cc51086e90f5a06b41b58219005e26f407189408cc3183c306866086d705ec27484db09c613ac2a78b951df2093c1c9809b080a020445a830307ca0daa3adc4cf13791986292825f0ab61ed22f0ca1d032e2794267857181022cda299c533013a097451145338912153c23f8a21196e236442d809d04c6))) (q (q (ReplayFast.packedGroup 6 0xec5c780a501323b44266806500be390455c871907d6100c794426184c211720beca1d007638fc28c85f5035a0d2438b82350ede106c5e98b7107d629dc0be494992922e4c3c3c7730f0d36be51588ff11fa2cf418188170d5a2b5a5c9c78917252c6e58d8dae950b288c01d83e304ba18ec5428d94832b12bc0a081949f0712bc68f41d583aa254a7c0c09717851ac636d85e90e761ac27bfcc7713b639ac609485d8c1a217268fc1411a3d3d26257848d1e913df631585229e770e046e84bf997f23cea7bdcc2d1e4103f64ff80fc9ee73dcc6ad44b5854a153c25a410382063952725c98b1c953de67138b90977b25943188952924f249c27549e18e7a278202aca2307a609746828f6f00aa2ef416443fd8a2a0ff473d4d0584ba140c6824f7787c601f47b649459a6e25127bac10f1ede275c298494596c625127b9cc611c253dc65b988029edf0974281836e9edb097428183668887114c08e851b08853c4e04480e301bd2abe50f89df0daa2abc78988049487290c5114f6b893e25527b4c49f091e18da7b3c79913823d9660984149ec7213c4e34df19bee2e046f84f618a2a142c5174f5f880a0fe466c474f9442182c3a74ee5891e38a2577c4af15dd06c64c58ee4835730dc61c81ab03622d7a7aec68312a53d6e69b8a669dff170c77f4f5984be1c0c6484a69864229a42f14f57891e38a478742c787f20b1a7aacacf0cf60b2c5664f539a7225fa6e7cd7d1afe373c6bc88c11a5d3d461918d149a3f124c7a44a8b9a3e2a2a749c88f0cfa2e2a68ec41519133c9c6094b9584ee149c2008d1c929b0254749494b984a32224a2ce89172a19f2047c08f00a2133c2da472d929a252c4a285ac8d631cbc358872c9e9f25d47714f3f86be28aa6ebc0e51dbd22963718dd6882b10546208c4314d622925f5c9e517d6099279dca1f0efe3462798cb711d293c4e10c8f129e43067c6204f17833e384a77fc0510d793b5620288d91a2520ce4198a749d9b1f1446088009d93153c485485d91b221744584e8b91b23a9a73fc7930e5138e62578e768ecf288403687669bbb31fc0ec4d65909e33621d7c3af1882310c5358e8a991319bc6168c431e4e304c7454bed939e386c58b470794720fdc47a85fb0e0d2f4e79f8a1c94f329e450e41b5836a2882204c66f08112e566b28ddc972335947364b8b9aca39ba5c0cd631cd92dde5fa8f3096c72fd46a84b4997e63cc2533cbf31aa1238e4718c7085d3238c17443f787ee31c251cc3f705d122ae5e988aa93b72f4c45b49cf97a631b220ac41517d9235e20a88d6875f0ebc5f64155834605524bac48f191115762ae8d6892170c7476648c9864221ea448c9db12e920fe4798b948cc3147c0df833909e514be5cb852b0db63cba295cca1082a235c1fb8ba70a562c1c464852f107e1b6c718866117a62ddc609483b976a2d2241ac3f91c891f766308a668e0f38c441f47018cf63c62337c3af11ad19866388c6d0ca917ee63b877f1e2d16560718081018514be1748c7111e914ae5d38b0708110b2e10c82ca82fb05f42b54525912220d2187c30f1445144631f8d9488ff1884227442f8fba2cf20f9c371089d076e288851311710736087813b1a0e3b545a141ad9c52133a036c06d02f724146b3406d80da287208bc39d08b501b650f81cd03e606b4511852f0b2a07340ac81db0a060124008800f001a182c190809b005e123c5708e3f1c5201b40e6815903b6182c2478e290c1e287c30685030022003c00685250de6193408b860b039a05642478e29005e140c008800f001a1bcc05b84cf0eba027410c87170d061dba08bcb910d061f240898707084e1dbc12d871702f501b659e8b6d121639546438b79033602740368235022e3c8a0f9c9f708fe140c0f9848f132e193c306860f0a4a27dc29588630fb2242c217452b8c9e1e4c5c5860d0c1e14943058b3d0cf23b242fd8e7f0ab910be49a8455085d07ce307860d13ee11fc281864f0a4a1bcc5bc80e3091e07cc431890b0a8507ce59e86791e75076e50f89f708fd073650f81db0c1a183c29286f30c9e140c0f989f70502073412741f3967a19e441d41db93ee0cbc306860f0a4a287c37987930c9e1a340da8b6d17221c045b141b58cea1f2437e876e835b165419083e30c1a183c0da8a1f03b602441b0807d09c214ac5c0866f139e14c45b688f90359076e04d89f71da20736306860f0a4a1bcc13f8b6d0cc22e4418082630a120dc20dac64f0f26183430785250de627dc33d8a350b86073477f89970f261bcc0f98abf03b606d413441cd9716165430583e3064227dc50f847f0a06157451c81ad039a38e2764c6f30f26068c0aa8675022607cc22a842c8b2b287c4e9859503de2c2a2caca1f0c1e3b2223fc60d0c1e14942ca8b6d08fd3b361eb8f208d3f0ccc34f4e9784ca133c01f85b28f3f1e7c08889e89973182c7304c8786423b325b4c25709263a5a373ccb9143907760ee881c8b4f2da4713455d81362e920f9c9970aba2cbc4fb864f03b607cc55f85a71269117647e8a1f0c621b9c22e4bcd89e6026c27c489b9c4e226c6c5898284e309c46434153831a054c0c18a210cf62cf45e64f4d854a0a6c5118f4b8a4614b44cb85b90fa53d2614d854f090d3d1e328864f17193b264278ec89e8b047422984429ba724444878dd29e87) (ReplayFast.packedGroup 6 0x34ec71d82ff0b8a36243a98a39120e39cc48f888f124a36a45f388751c8616446308f7f1ab60c3c6ef82b10b3e1b6c0ca805b144628740a08ee51de60c8428c867b0f26054c37889bf152217444958d25159a28544d88ed5050a2cf47be858c8b3f37dc36b8de70b3e264c3c98153137e3bc20cac05b0a8a287413b83210a3205040288bfb0802395c77989bb1dce27941ab835507360e7c2798ddb024202640ca8b430446186a33ec4031cf51246248876a8bfb153c4f845b5864205042478ee50a06045c0d6809d04aa375c64343159446167c41f4199864216720bec503064205f41f1825d042a3c3c79183151cc9054624781410642140c08b81ad0a7615140288bfb08022fbc742824f021e2d0c506819d033227941ee8a2f011605422d3cb43021e2722286cc6117f1135633d874e85ff362417f4459860e2faa1dbc8fd0bf90bfe4e182ff1b210e166c485c512490c0e3438f1685ff2e0433e8b9083cb008400f80191dde28720a8c1510a1a3a1a0dfc2ff1cc903ee6b38bc70de1016e07d805b13b2287202dce6b01f6016a057c3030c1e3c9202dcd43015e288c3a98ca11a5a304c1d9841507ee2584190805b1c8636247638d3f0dc6222c7188d371a76352c7138b911b22270c41c81be83ab19ec2a641bf8b8a362451187531a8632846968c13076628e420a83f711ea39cc48f888f124a164450e83211c2e06fc6d48df108b2379c56e81d50b3e079a0dfc9d50a3e1a7c118809507f204e40f280da8343068466c40af81f602ba0d0c4051e7a012471540af92c2016c092849d023e147c118809503420ccc47c8cf3037e135436d8ad103be1a6c284873f100a1c440898219195a27a40578a1c8343016c08f849d0a3e17d411881a10db6169c4f8860b070a192c50e82190a060eda2d3c7930db6016c28f85f5023e127411881a1143a19ec01d80950ede375c10c89e90222133c5b582650b6a1014404841b8b8609e457f41a1864a2d2c19b8339143a38940d6809c80b7016c07dc67b01f3279c378405b9cd6016a05fc49d1df23b8a02dcc1307662e5c20a83f70bf6287463b877f1472241c4b085191bee1b6c6a18e431c2e362433d805b144634b43a98e75123e1c046f385910b8a178c650888b101e1be469b888f1a9624947138b911b2236843938933174e24e4583895718c2383c7bf8dff1ab62e6418786a280b7169c36d8a1d0cf62584199851907b200ec2fa849d0cba062c3ca82cb083601bc49e89e91c4a044472082651c921ee407d805b01f2151c20c841f1b8e068405f8f768317197424e8a1d07b21b6c7a1876d04ca38a45718e2503162042406cd430e331be438c459f94462594342868307023c04792859f11fa203450d45a798260ecc0cf89610a321b6c3bf8c771a86390c6c4867b0b8a178c4458ca10e4e28745cb8b670a56105430c880f16c6352c5bb8b8b124a350c63b877f0c32352c2e285911b5237dc70b8d8918c2384c6ad85a7172236446d08be710ea24e44ab8e0f1bfe2e6478c8de6826b288c1f1813483cf149c5848a1d024a29545088aaf03c708c450e8dd7012a09945b58a19194e078c0f38403161d2abe448818b15c5292e50e84cf143229245278f34943328746eb857083cb149c0928a551712133c0f284b915c528461188dd7171202542938f131e7a09947a28ae304f23afa4ecc40100a209dc25d8a4b064214646788e571a4213ac01a8e5105aa2f54734824e82871ba40a187268b4f34e46a585a68edb28746eb80e50ed9262630a898892c33444488890f167a1bc23cfc31d07f229ca1dbc03b076d005650e8a2307b200ec00a879e8287050c37485190bea182c50e879513d624f47308a22927b28741ec803b093a250247cc65d1e8122964eb861e912338a424f8b1115c5205e00c801b151520461fc80911bde0b1c0c48ae28edb1c5c20d40b18dd21dd433885c30a3217d4058871d9b4e24444878b3d0d6e286238cce890c2a251230ccf731a71167e7668a22876b03f430c83b4816319c457184cf016114464638890870b182c3b6417d86420f8c01d849d1ede2ccc6a04135807638a412e851080cb05f41c28a1d02fa00ec24e8065026a050479b8bcf039e28721c2cf371445073e19083e31eee2d647728f7509a104d64798a2a80cb01940be88c9143a073c2e186e31316127401d893d179e277c4798f8315a63c0c66f8b1b0286175c1c28e071e62025c0cb8f3280cb05f447c898b11e623243718a1d0b8627c45e78719039e24f424e803b167a0c0c202881311aa237c2cf813519be22943b48141171e0264768806501ad167e2eb8385155e1c8438e87370b3d203e1fb8d3f1be905f60be8a230d5a1bc40e8c1d10c1a3bd20becef904c2232450e817d092612bc0a083e300761b8c28c83210d5a203c0cb819b15da0db4090805f1da1203e5b8845d8d6e1dba0bec17d039f288c4b283b9039e1f1446088011022203c22e88ff11fa2cf479d445d94461ab460b417d88ba27c40be47198eee258c4ec417d82fa11767c1826082fb05f413084931ac107564b281d511fe23f459e8e230606205c68d41d5968a07547ae88171e4909863568f1882fb23243718daf0e5a05f41308a1082fb23246d785c3028211c423d86e308ba211c42e896102f911766d784710d5a170c46486e31522050450e86410a32)) (q (ReplayFast.packedGroup 6 0x229c73580650f760f5c2f083290a06016c076899b097215841418b791cca00d45c386e7106204146f0869b04c6097412a8a7510062004712849f16e503b6453860f1cd601943dd83d70bc20ca428183fd06f60a0c5bc8e65006a2e1c37388310d361134082826304aa20043ff8e2512d20eac2d784c7093e3a544f08f7080ab288c07680548ac3140c785867b0a65041672a8baf020a1582226ce6507ae0c442b0844c86f70ca41eb850306f51a1e42e8cb706bd0dee5718b0c86ef167c1c143738a320ddc1bd83730be62924072861e858f067c163467d8b22196232bcdeb0cad19866a1891f0c2a2d2232ccb991285195e5cc8e008c67364449642e985d2241a30dca3911e917f617488f48b6b390c4b745a79c8623422cfce43119d0f0650783c08abb17447ac453b8db61e1a29ccf6714410ff62a383fc8a67123c7b5452b8a5628820aac18302a9124629d849089ab1354510450d9156105620a89ce89c70c5c32b444d893a097409443c1915e3c4c1adc40506d503b62a38a931446127401d89d507b2140c12e89e306b635543f083c100fa3c6c7708085020a03b2218c4bb124d0ed64ff83b486b7288c12e85030c7612741ad41038206116a217cd251e15102612a8a04870b123c1eb81e5099e073437389c886b7341c59842c7881231020d0c3ef097614cc08d8a80832b36fc49440658e0206842a781a11cce019402d86db0de218340ca41a183420b1c18ac96503a90b1e0d08f37058e0c5409280510462266471c82bd0de10c5633d86f10c1a183c3c986db0342144402d81cf92ca19dc3188be5176a326c50d895b0d6a26446018879039e191a163c05b03420b1c181c60f0c1a078c77a42ff8d66138a163c05b10ba078c6e642bd8c16283a15dc4b31eed073e45f88b883431c0451181a105260504249803b0db61e4c33d81510edd06860d0805b10ba23640e78481129e1c0c34186851df621646d58263147d078e33c86ad0d5e138a0e7c6db0342288c0a08493007612040a88bc88343016c36d885d00ca065646c867716fa14e457f417d8c1e2ed421741518eea086451183e31dd6020451b405580aa0a5c24e825d07a60ca42818d751eda341402f8b311c4a043c4528430823f31dc3bf8ddc80ab0ca424e850304ba2dbc02a40b186521d5a04dca2304ba3c7a02dc05b0136047c0a88a1d02fa068409284af0a4e03cc57184cf0c6a327413c872d1a1202c4765417d82a22d4408fc1a10136016c0a886e9143a047c0be805b02a22874511803b0dd2391c31d8f0d032905f6470860b0a4e17d465c817d11620656431890c823f016c0a881a10136149c2fa8a1d095e2b8c04a8231023e213c525417d82823b941eb831d1ea9050e1f283d70afd047e08f832f0a19026e735815105fe28740a1815100b6026c0a08493007612bc28c867d02fa016c0a181510dd212bc68f884f117a1cb40ca88fb129219ec4ad417d892205f46d881ce82fb115c0be419580b628740a881a10286050404d8519095e347c2498d61032a19f401d8e3f1dca00ec24983e304ba12446aa82c71b2a0c4453b419589260af415d8d651cca10143228f071b6217e20a1c15105fe05440a18db11445050e6968ca1033e304c5d383af02862d9c70d8e8f07660fdc32a8e310efe31dc51c89071ce62ddc69b8a671d260e1450e8da9013606846fb8d891bce16444988939032a35e42e289451b222e5c6d08be7173237fc70785c51af216446f38b07144637dc6098d8913b238ec56e82b11bd62b9444485c71ce2382c43b89a510da267c1878d5b18c20c0a0cac05b028605042478a1d1dca288c0d081510dd2274c42788c11aca14646e984050c8a17d47b1826513ca2b344f98283006a2dcc10c88bd15ee343c32c87c31081050e0a18a23013606546d88150832b016c50e831d07ae28b41558ed902823b9453c810f03c5050e0a881950342050a0cac05b143a068404d8e530a320ccc0ca42ff8dd23cba04dc15100b6026a0f1c24f00fa1b9c0728b348343054433d806d1b9905467358f15143a016c0a884810c75054602d814102a2124c28c81e302a2287402d86db02823b942a2853b02fa19ec0d041e38bea078a163c5031de6393a0f1c6db0cf62a4455541a18de2054c5be8a91178e2e3c50a81131eb105460a88f14832b17d40a08ee5091e0f0c163864501222fc42d3415182a2016c2a78141143a3adc0ca8a2302a2016c0a08eb7143a3b942a785190bfa08c404a82ff0c1a183c0d08b6b03c610144ef8f250c66288c3e28965062a18c449084551c69078e02d8141143a3b940a885fd0462375c28c85031de615c40f1835b0899065628186610a1a182c2ae86e3064215fc1f2819504321eb2286c2310b69068619c832503410bfe4608519064223dc5b5415189aa05420cac14116663d5a0a8c5c51b12288c0a88753032a35e46968d431942304c1d98ba7075e0fdc2fd8e311a763a246c88da1147231dc3bf89071ce6247c6df892500b6153c6d48be710ea287458385191c861644534888b1a6e38ec56e82b110d6250c5cb8c611efe356c187899f10da1ec46f68e0115ce19ec6e5883f1c1a379c4d34151832a1b6c02d8a1d02a23cba0cac6db032a016c2a78c770efe304c51185fd16ce067c6508ba7143a2c1c1d78b97139e143430c8d2d1a860ecc1fb85fb1c62) (ReplayFast.packedGroup 6 0xec7148b9b14fa18fc73283a71b29011e00a801d00b6017c25a81b10b8620d200ec01500aa018c741848f028238a402d88471d62158c51188c500760074031805b00aa017c4238563118627fc46c87df008e262c36d8a7d03ba20cc346406380be016c4ff80550db60054423848f096a06c446c87df0b86289c2a78d6107860ed47a6405f802a335c24781411c52016c02f84af0e46114426780670a6d017e035806500d2016c02a8cd7002a0e2c7588a230076381c3078bdf108e158c4628141091e1b6c13f8683179208640a8862517fe2dc454f848109a2067412c805f00c6131428a84ee80d701a402d805519ae0e2c7588a231c0e183c5ef88470ac623146f4828100d5007600e84a480d70054320848f028238a402d85190bea133c59b808f091e0504087812113ae03440358aee811f093c266805f0b2d01ae1c3864480d3015402d8e07002a12bc25a8d1f1446006c06e4067870e3422023c797131d006e0a08b2d1e92288a00ac055003627c436d867b00ce011c02a805b003627ec511849d05960052033c44b0035011e02a805b003627ec51183d911ba182c36d844b0f2a17c432589eb093a00ec6ce8cad1db6250430e83cd07922cc414485b71c8229d42b78bc2803b038c4238eb10ac6288c462849d00762cdc0338a4905c60b6200dc01b0032016c02a884711b20eaa00dc0fb003608c4092851b003a12ec1388ec5133213ac0478e251e21007602d801b11b201a200dc06b14461b6c02a805b1d62275407684bb07fa03dc11181030036007401a8e650612011c16b838482070dc407640f789760ff41fd805113aa3cb406c809701ca039c07481a10a52142c7b08bc317fa125439f830501ed03b602d805500d6288c7038b2d01bb183c02d88d90db629643c989931d4e17a439d8cdd05fe300a035c06b037e0dc2035cba70cde39ac60983af07ee17ec0328c6118d6047c2978c7718fe1dfc583805b00aa2e5c4ed8dd516ee211c70385911bee385c3bd8de71a861be40358e6b00b6015470385190bea078c0c5406b9b523ac41c585631a5e183c69b8bdf1a963a4c0358b91125224c465089391ab616d41c1859f1196383c49d8be71562373c40b80ad8a0602fa035c755194101a61188b891bae09942218ae304f20e1c4cd836b1c89015602a84d4808f0994023845880ab015456380ec80ab015402d8bbb1cd603b40328069091e2fec03585030042040c0e684b280d7019473580ed00d22a140a0848f00b601544ff80510d62124477285030db6133c378860f0c1a2f1c0938019083601ac0a0848f0032106c1ee8081080e3cd442c8bb50aba09fc089847f0ada2d0c213808517fa0d3409680ac80d703740358085065a0cfc0f9412780aa016c4ff86db1cd609944f28283006a2dcc2ae88590f9e375c6e4826880d72f1c4ff80d901ba1c5c04b806b164e098c326817c8207096c08140ed80aa016c1d6805500b606c42e180650f7601a425780ed024a08c47898e7681db016c02a8e6b091e05043ef88d91316209409a805b00aa27fc35886db01da23643ef898b03ba1f4c1b9862b07ca049c5a74135944604d41f18019033d049e45a860f176903b6735806501d901a607d805589aa066c0348e6500aa348c10c840101ca19ec74c406980aa016c42d812707ce0f745d18b4f1542183c30688d311b60d7c02d805500ca1ba4281819b00a212ec09c80e308da01a45248223046a025c0eb89f919ce29dc5e18447139a191c15b8f60827319ec7a7412780ca140c3dd8f0b0ae2125424d801f0336019402a86e90862140c56d8139024e014428d851505762d541a483f304463d8220dc01f1e11066e02a86e900b6106c0a0848f08ba00d40cd8b710899106e02d88d900aa216c5a786e9083603945ba844c8837106c02a445d80b6216c46c8065020b2d3c082444d9cca138c46c8993103e19ec22e441b80b6216c46c8b4f00ca0dee281837a8757007c01081e51d350dee7858307893e075202ac055060e015425d837a860f3994184830700a2100413b80e519d6036410a8217046a0e167b08ade86f71c9428c8cf1080209dc1cc808b0c3d0dc625d87250802191430f42bb8f76140c2188ee304ca14a4285849502722d5439f8f811491015636d80650a06015424782bb00ca39ac02a81410f76123c0d6805b11b203b442e8373169e2164381837115222cca1b8c48f095e016c46c85031dc60a141b882310a6e022406f841a86e329641bd42bb944618ec04d825d05320dc415d824e86f7264c74543739cd60504247805b11b2067c141803503362dc45c3869b1ee21ce439d89931531067e0328105891e140c78540ed9cbe123c0a087bb0a06153c1c28afa80ab0dcc02a8da91af239ac60983b3174e0ebc1fb819f16ce386c32a861b194238c448b86611b7e385c03285911bee379c02d810507560c94763888b101a0dec1f18d2d1a6e03b21bdc05b00aa21740328d791cd632846098b67033e2e9c1d78e1b07660fdc32a8e310c36245c3308dbf1bce37dc2c88e171b5204141d588590e0623641bd89931cca20c4439882486f701941bd437394460f8c02d8321159e0dcc7b743ab846223645a7867b1bae0dee2818f0b093e1532082cc771d1e1dfc30c880d01db38ec6be897280ab39ac032805507ae019437880ed16fe0dec4cd856081db))))) (q (q (q (ReplayFast.packedGroup 6 0x2b4692840705e2085c10a80548037288403584d501a60554023867b132614cc46c8ec5023a1eec267851b0a063a6c0a78f0b0036022415e83e707ba04cc11081cb14ee2a0208eca2100f601ac33d88eb076e23fc59e8dcc808f288400a807b00d613540aa8b970a5636a408e8d79184a2e9c1638b071942350c3a985590e0207544c9812d123e304c6f38df70f76075c2c880471c621be40ca8ad51c121fd454b8c610da614920aac0d3079a0f141e5811d11b2049a0a7c5031d8a1c0456d412780d628840ea849f0e02140c26a81e51d8e1eec2fb83731d2e16cc50285c304aa09d208eca2100d60f040358103944201ec09a86e90cf628ac0ea8911121e127c59e8e3d0755034e510806b00f619ec281851f174a0c8448584f7026a28ac0ea8911121e127c22b8b3d06e60dc43b48cea816302fc69640af81620ca41eb8a2100d601ec33d81350a36185c51581d51222243c24f8b3d0ed20e42035ca210cf601aa036c94b0a722e9a035ca210db6122451085ff00da183c306807b1dea034c427884d0702288400a848901a617fc306851f0a0629a40cc80af0902120c5e3806b02aa3c74502406d944212242ff860f0c1a01ec77a848f0ede0864069806d1ebe025428f83210a0634947738ba101de09941aa8c9e81a7147c244832f0642140c53481170dc61dbc4e08219091e034c00f81111586188451940af9442122403d806d1d923bcc2488321065e025428f876f13820864692811d0a8a040c093827f037a051c0578d971da9049e02d824f06aa24ac1398a0908ea227a08ec09514de147448a835706c63a8c02d4103829e00bc4de875d099e0fbc233811d0ad502b63a78b9e80db01ec5108ec9015a01b451080ad01533cdc03d406d9d62217433d851f14d2288424483210a061b8c08b807b137e123c2ff876f00da08640cc85d10b5a120c05480d3899e034a056cec90a3e1244244807b144202b419080950a3e0cbc2008bfb171a049c2568277129a0ed408e8399069a0d4c5c340ad8206288433d807b14423b24056885d1de9040e46c8eb10f76397c53484cf0dc621744df80d30cea19e45da883b05023a6c0d88385140a00fc10a8e9706920e1c1f881cb1631034e37185030ede086469289bd190e00bc204406580420a143bf81ab00c902b646c860f148e21cc458407b864201ea04ccdf70b2209c203dca21002a1e4c03d867b0ece1b6c3b786f113ce28d42e18a231cd62bc401d82191d86193c1c48491137a132c07380e9002e051c3bc82b70e1202642408ced09dd01ee03d8a21132619ec3c986db14461dbc10c80ad144239ac36d867b144601ec01d87930ede086431d8a87090a02941658a2102a61b6c5be87930cf61dbc10c867717ca0e044248bcb04f214644958712815b2b5c165407b94460f8c51089930cf618ec3c986db0ede2dfc0568a23144200ec3c986db0ede08644de83e305320a7c543807a815b2b5c056407b94462884735803b00de2dfc26484cb14661de403d8b71153e02945b48099169a26b4081810101a614043f78444856f288c01d8b83148613246918ee90759088e6c68b410cae19f44cf886d04460aec15b838287831a1c5154047944200546128ed3160e2e9c6508c61008d0ed66b58e2e875f2884477874e875b28cc5b440a9822215b40548edc83572a940d585230bbd01ae4c6827b00d62bf21d5cd25074f07942818ee28723140c21743778b86170455e42d787c600ec2ca849d099226f46008d2519fa0dcc1a38bb0859730046928363017d09c6382827105ae0dda0f9cda9123e1c640f986c705950e166928e9a86e703940718ee2825b359c5e388b50cf627143fd885d0f4e392a02fc05f184a2d1c096437193723b54458436b9de614641908be903561b4c76a871310523b3a184c92b13750c165d3894b184a3b4c096c12d05ff2c5c6f9408f82d2023c5b042eb9b1217146fc405587e6015215bc59f05d60ada0eecd430df2077216cc8e30bf90b1e16388e283bb350c0ee81e30c2a2b520e6cd431c12073207bcde70b8a362407b82d885d7164470642d99b1a2d0432b867d043a0b641c142e38dbe289216cc59f0b2208d20e6cf790c2a07320cacf791c0a065407682ca85af383415b41958b8a0652165c93117ce24ec32c8271046a0dda163c94b0cde3dea15dce110b4d0ade708888884e3383c2d342359c1e0072111cdeb134d087670b85b483e736fc31941e3911e24920eecb8b1249075e20a8654839b226c5c841bf913635fa0bece271afd011e0be804681f71b6c07d41b180320eaa0d0c6ef0ab9067e29d8a2082fb05f45f6419b922e19820c5c99113f905f6163805e82a33184449414181160e6209ccd890b8a1b1a09ac8fb11d5019e5d38be900cd04b620a8c7e824f149c3d581231629011e5fc86d10efe304c023411f8bd21cec5e1410389fa142c5e640fb93fe193c3c9873481ef36242e28ad881e3043c77e40ed8b8a2ac206ec25f0dde192460140d18ba21e72047c7171dfd01ae2e1821c80d319ec4af898512a9019e078852480cb350c031c9890d49017e46b8d1c80b7093c7a8839080ab29dc1758a60808f143468c401d9c2e232a00dc85b064a3b1a00ac015003a015430589f10036016a00ec047003a08c402f801500b6015442387df13163ac42b183c11446231424e8e830282) (q (ReplayFast.packedGroup 6 0xe402e82c484470a6c5144221896e129c517421d99161d146464217999608bc664421591aa22c20f9c3d707d2156c45941b58a4606d413441dd8aa608220edc9cd139628c205cc5d9143a0f5c05c41d984b2114421541d784ba140c21341d5841e08020e6c20f0402072e0e181c1049d071613d85a2837f06fc170800b182106fe6118c2105e60dd45f1840f083a06f60058c0e836b1f0c40541ab943e274c38741a18e16287a078c33101e1067e0a5849302e5066e214861e833308a409e810282df1a540ba8a6502dd065646a88df146105563a58a3081bf08a406f415394da08020a8c22701bd053e3d087a501b1053654784f4816308f40584141838a287c2cd413190c204c2099c6f70dea097a098c85f04bd04b63998ac90e5502c6058825e82570a54147824e824f0444298411d84fe18bc33686288207081c538820280ff01fc38640c18bba287406084ce81f7147c27740f989de133207bca1d07c6020e04180b881e30cd4127400b980a053460340098016284c00440d39416002a068c9a30015000e31380028163188c00140af8b9e000a056c5cd0005001e2d08002800b001c2cc8004815700242c0800a815300242bd800a814700242bc800a814300242bb800a813300242ba800a811f159c00440898a6a002203dc4d300110006124800080eb0914000406d847e0022035c23b0011019e11c800880cb04c4002406382560012030c0ab0009017e051800480b301d4000405580c20012023c059000900960128000802b287c50e807b14421b6c02380550cf6054c5488b7d01a22ef400a8519144219ec190830908ae33c400dc49f1336255200aca21002a006c73580471b12015436d867b1522135460983b319423d94383807b02a62df45de80d11bee2c1c61288e3174e2e5c0eb877f18ee017c0ec8d191a861d4c79f854d093e018c37c899316ee14646f385c506420eac77982cb1a4a115c281808903ba1b1c6d485711a5a3434693893307ce2b54529840301ee3184032817c80c716446f38d790b8a0eac0f940559442019c02a80630a06123c20086db0c9e19ec26a898d1522023c6928ee280c7288403380a880ab328400d8a21002a309473586db00da238c2fd8e31172e2df403380470b8a12446c48c130efe31dc174879300f6350c0cd8b0700d62e9c1828d1903ba1be433d81531e6e1bc454887670ba2379c79c8d25011204e44998055091e0e9a02acda917ce349479b8503091e379c4cb8d43172e0c842e28d890efe146402a8e5f017e3b8c2ab80631daa24ac6968285011638240df822313623d2c2ef8d790c561fac6e24089839a356c63087c680d7265c5108793075e0b8c481405597d20152033c0470642288400a801b1cd6124460983b30f261b6c3bf8c7700f6309465085190cf613540a98f6515222df45d38b9711c61c1c0338b0703ae38c45bb806b171a3c14050830880d734947798b970a3237dc19085c51b121dfc63b8d4303ba1d4c77a80550df2379c72f85570b221e7c49582651daa073470480631b523a6c3898285027205f44988ecf17ce0bac49c8523127629144db809880cf1f7468c405597b60dac2018d12808f288400a801b0f261b6c03d8a59008e193c4ff85871806047c51087930db619ec54d87d50ede2df407d86fd0ba206843db8d32808f01540238a21002a006c7358c1307661e4c36d877f18ee01ec6128ca100d6288433d806680d719ec26a81531eca2a443b78b7d033e2e9c5cb88e30e0e1ddc58381d7060a38c468c8b770cf62ef42c886db0ea6379c5cb818b00d237dc6d4877f18ee34943dd8503017e34b47ad806b10b60d7c6738f691396115c2898e9a80d71464200827700d62f6c0a08b5e80d705447a981951af2211c77b81db10fa21fc03540679442005400d804717f61b6c5488d2501120b5c3dd8e5f099e09942b889bd050a0f9401e806714421b6c5be815314b21e4c42c8bb501ba192405681b480cf022402a801b1442397c36d804715221eec0338384815b251c123408994421b6c0a98b7d1dea01ea035c73d1785018e5cb8c6100c5019e7a3887d10fe39fa02aca210db601ec02a8ea5008d015633d815315222df45de867b132614cc1d54047803601ec51087930db619ec4c9819f0ede17fc3bb860f0c1a236452c86db1d1627f408f85e90e7627b466e857d1b85006e00d8b95144201ac33d8a2b008e2f1c6e64047944219ec6e6807b00d6288400a8701194213545838559182630945d382c7008e2e5c0eb8e310ea6350c295891f1b52006c306860f1e7e16446fb8b971826379c6a18d890a0617146b4888b18c21be40ee8931127208741c1859f046a24ec5f38139039a3de403380b115a9011e0358a210036147c795833303aa127c4c98701012a19ec6e68279115a207422b8376803701ec035801b108e230475888d9015e040c1948e21079a049a00dc01b06422d74510806b0cf603e40358a21002a01ec0ea849f01a615643a98d4300360c8426a87010a06045c6f385c51b1235e46128ba712960b641638ca11bee16442fb8373008e140c19080950a3e0cbc1e288e50a8e14f406d8ee716b63a5c1cd822101e2093a023c047144228ac37489b91222243c59e87ad06e22e8c5ba40479ad234fc4458e31122e07ca00dca2100d601ec0aa812d0de22884023867b0036) (ReplayFast.packedGroup 6 0xa046758b370fca26ac03e803b005e288c1278bc512ca33e22e9c69b0ba61bb450f4183830624442f145ed87c628722f3c8e10485179604a85568bc7264c2a245ab863a0c9445942458076138a0daca230a4606d42d582448aeb16e42ba4237846e2aa455f45e1992e318445b45df8b7e20722eec113084d17662dc86cd0d81175646082748b9f1bac376825e8b33182429c41bd829200aa057c59918ce06f46224003815e000c12f45cd8a620e521edc3cf07b60f4451744c1943a1304127426784ce092a2ddc6030c0e097a2dbc959157625422dac55502ae08222d9c6990d3a1eba2d7cbe7173116a6609858117ed169e107815382a6080a2d1c9f70dc2274424045a18f7a368a2cfc50304e1166e192831d1161134e0dd84d282ef180c303835e80a710ac0bb817100a6187a162c2c510890de61bc8c448b3306f46234597921e225a29bc7ab0a6e093a0a0c6e30281051e4258bdc8217042c0a343f38cf60fca1e3c529078d094614c82508a57218c295458f8dbe17542f285d2848b091451145878dca18bc33587c88b030dfc44e457b8f8a277c43745798b7e090a2bbc64917c115d636686c28ae727743d94567845e080a2b0c1bb15d1068650f81a10f5d037e02480de84f709ec2808bd08abf2384458455d91c2170440f4557844e036a2a3c1450292093a2a2c6d912a1068656081a085af28745cb82d68a7b0d7c2b4421d9916323410e874d146100c60ae800d053e00c429a453b8c1614e642d88dd116114de137831f140514d63f1824e8493083c0b942398122092207ac0f504720992297c6f314fd14b612d82648a57240450d45258a4a287a02ac05700aa05d2292c6e90d21051e08c81470fd114762aa847481f706ec07d43f5863a0fd405a450d819a031440d4251863e09cc12843658a0613c2193c14902e10b5e58382d685d30d94546836685b32c8c6128a1d064e2e5c17485cb162e0b621d7cb21075d0dde590837686ff2c8c1bf42f395460bca1bccb2306f10aee59182ba80172c7c591800a837b2c8c0de42bd96462a8c58f82bc842f2c7c5918aa3042d0bae5918b1f05d50b8e58f8b2315460b8c6b7450b963e2c8c174450196462c7c16c427b96462c7c13d42d796462c7c16b42b796462c7c15b42e196462c7c1708c8089fb06fc47844f5943a039401a87e681e3093c0788b3888e711cc7b5415b82b6057412744f38d0228a2271c20f029605c226ac14503a9134e113820485fb083c0a5820685f70bec17e8a2e870f1dd450f41bf96460e1c5928379037d131e0a48b028987052c25ec4ad090d12d650e820f1d450d2e0a48afc86870d2c1a187508083010401687e287db0fb41e744a587ca0f5c13a449184be1b64244c6090b760712241c6050c12097a240c8fb138d11fe3ef893483f7287c0fd8a40810f021c2044475841e052c101446f8c3e10aa236c29d052e105a15bcb97056d11ae09e8acc88cf02f43a8871500aa0992232c0bd00aa1d4222ec5b904d1116654c844d905e298a221c8e711d908de32186c5046e1cca21dc9b512a110c60178178885f16fc1af4421921e2ada20ec273087d08fe321823e8837087c1168a76882f06dc0dc824e882b087c101440f84e617ca205c26909ca1f44442440980f20922203c20f033105060dd8a45155205021fec2a70542072a1fdc6630cce097a122c78f1596091205cc20f017107fe0ff8a6504090fde2f685d287e71a040ea41418c8605021eac22701ad0dd6296837487971cc439786430bce148a096c43f071a194404b812c878f09e4440838c878b257c4ac43318a461d1c19843c1930e1b3c36043b58b5207121bac1250a4e18d4411881f04f212f421f41b5836a288a1b5c0350c3d0946128824a86c7288c01989e286ab19c44b68952844b0894107813d04110cc62be87410a450c166bd8d8e842f085c6a342f386aa22a2175c2e118f50b6616c8c528017002c61742e9801630a2171c2bd06ea357215ec21706d6352210bc2e3057a210c10b8cfa85c70d8c69a42bd85c60af41988cbe85c70b8c1828ca885c70b8c1798c9285c70b841758c7c85c30b841748c6885c30b641718c5485b309ec1708c3e84f7002c16c8c2a80170b5c0058c188057003c006827b009604ac015407784fa01f40dc8076876723a430943b1933a25f218dc55f09850bde2af831a856f0bdc5d582b712e10b5e17b82d708dd0ebe466858e875b380c70a43a79aee361a169ccb305a50e4665a82d2837f06fc6254387837e31220dec1bd18650de60de8c30837f06f40df8c3485770aec60d41bd870e06f41bc43878576307a1bfc2bb18390dde70c888686eb35141b5cd3106c7085c34b42d3998e0b4a163ccc5058d0b1666082c486ab32f415e4217866210843548cbb042e3332198cca5060b323c179cc7905d73194174cc5105c730ec170cc2705b3002c60a42d7977e0ada005c6a1078e002c60442d386fe1ae410b8cd4858f11ac345821719a50b162328417042e334215ec43b0816085c66742bb87aa002c60642b78762002c60540f98a3203e214ac14b03a90a3619085030bc629c427b428b8502196a0a0c1bb028109d64598aad117109c627b8a7109e5092613e8076848f0a24146424185160902122c807144508fe39c812c847b089c104423b85a6152c2b940bb943a03a405d42399446))) (q (q (ReplayFast.packedGroup 6 0x28ac4c985b701aa016401c818d09e601144b2895f12d22e145d382b70b52127c6098ca312a2218c0b2840511aa00b415d80af18b613f463b88df12d2257c46a821d120e0b4c2028d891b0a37dc4b285911bce1d4c6d4849f10c635b448784f30502385c13187bd0ff235e469685c51232287c63086e10a32191c6378c4f0a06320c62b80d9158a31ac6578bb7058e32ac5f982c5123a34dc2d88689124a35cc4988d81127236446d08be7173237fc70788cb0642171c2138a7316120ae4087801916be2c742d2879b06ee38346fd8deb05622b746b88d5f1a9625fc6a182e304ee25e41c688b70122172c12788950082309417386ab025900b629e802d11821f344318a1f0dc214644e98503138e0c842c283c70bee1f6c3c6809714e60e8c11f8283009621ba016c18d02ca218c29e88151a86235446f840512ca257c4b4849f1b52287c28c85c51af2328c60982bb015e2e145d382b70b52316c27e8c77043a241c1698d891bce1d4c4318d6d0dc2191c6278c5718e2320c5628caf058e21a448f85b1124a24c46fb85911272328c5c28ba7056e16a43708c4f18ae31dc60982bb015e316c6388c83158a32bc1638863121e140c2e28d79031a059429e82791b1236146f387531ada0a0470b8c6118d62edc65582c517ea353c6b18d731b0236446d08be7173237fc70788cb0642171c2fb8a730fb60e3467282b90736024458e8047049e1694016803f0fc61e6c1bb8e0d1bf637ac1588add1ae2357c6a58d371a5a0afc12e81d705d23404089869b0352200c10c804e834322e41f288c1143a083c28c85030642115c5848b0d006a2a7a07bc7d70aca1fdc2b4404b8bb609a2022c95f12ca25a424f8863121e0a044c987b50fb21fdc3f588b90aca101446f88d5143e146407b8227012a035c2e1804510422a34176838e808b170c4108277009601140d0808b04d5068622b804d0b9903de37089f70c8e2cbc4e3878d03b500e648784f3145600e4069c1bb044e081c068c20f143900e65118059121e18dc24f89930b6e13cc4318a1f0dc200e43eb856519ce28742cb83e513a2083c01d8d0108a22a7a01cca1f0dc2218c5118d2f121e28ac6518c61132616dc06a8b85174e0adc2d48c4f18ae31ac5db8cab058a34dc6b68c7718260aec0578c5b18de320c5628caf058e2fcc3448d7309fa1dfc48382d31232354448d83a7007218dc0c684f300b2271c4f98519093e059450e820f007605c408980d112ba258c07b8a1f0342201439b86470f0208543c283b30c210346107849f144600ec0b88113020608bc0528407143e1b844c982110d36068440280d30e721cdc39d871f0f021e0c1d8897b07c6034454f86bf05121172108c03b0ea21f9c27a8aa1018e133c071825901de137c2a140399b1201646d489d313a235e46f385c51b0224946c889311b4216bc4e989d104ba379c4d485091b12361402c8da9121e18dc24f89930b6e218c6b684f30502385c28c85911a02250c22a80391ae22b741588deb1c022b9c46585c705722c742d2879b06ee38346fd8df70fb2193c49a403984ba340406c8321007226ec1b78d431542352c1c98d5f0116355c6ac83170a8500e61908531007206a427c81cb037a350c6a58d5f1aae0c5c6ac41a9873614fc2a481a914ee082c0bc405980b2288c4878a2b09e60a042a9833302ea0a7451683d9143905d60e68a1c81b30444229842480b3243c5158637132616dc279805880ab170c0258820809f040c6778179045a06a2023c00f021e33f402a856d0eb2084420d80d9009e011c0ba42c5967e0b12171cb3f05e50b1e59f82c685bf2cfc1c842d3967e0b4a15ecb3f0579085e59f821681eb2cfc171405599fa093c087805480b3259424f836711b222b44508a1d041e218c487828102ca068c02c8a1d07ae0be202cc5a10b2e2e8c16f85ab04da2b3c54f8035005e03d467e805904710d9e50e83d7143a083c4b2849f10c6243c14081650346264c1b387d70b42165c2b485fd0fd6170c2c68465041e01f407a8171021e0efa232c0bd096a11940718cfd00b217fa1b3c86305020be42b487eb19fe0b7a02cc50300b20d9a1dfcab50a690be6140827905bf0fe450e820f063a146450e838d16122a7c01a802f19ca09ae0488cfc81eb00bc01a808100fa33f206ac90f09e628ac07a82f911c2218c1f28aa111720efc1dd8a1d041e0f641018a23084209e43eb851901aa0e3207ac86301ea129450e40f5921e18dc07a849f050228741078035007600bc511896504d60b5600f8021099e26aa135ca1d19fa0c8c03e859308ae14c207ac5c111c2243c31b849f132616dc2798863050203d413a8a1d041e09243a8806f02e202944de805700fa09942f9858b04d6043c30f825b049e14c412382df05aa1f8a17cc90f0c6e127c4c985b709e6218c50e820f05f228744878a2b09e60a0407a802f039628742ffc20f0402154a17cc5d5144600ec124806f014a1f9402b826504b22874511803b05f117f641387eb0ad117ce511825705f31f8416082f90ab903d64878637093e264c2db84f3143a17cc107875100de01f450e820f0b8223844318165031a264c0b88173014a015c13280f5021e187c12d85fd0fd620c429e8279073a091a2fec2810aba09ac55a853505be14c412340f5944603d412b82910582207a2f9ca1d041e) (ReplayFast.packedGroup 6 0x1cf40ca4101808a397450e81ed020103be33d82468177083c09e85f51599011602280bb143a0ccc28c899b01de10d40cc828d09c2137c72a41998aa613bc1f981d509be11cc68040ef808a02ec0cc83f9133603bc199810c833314641fc833304e20d5c1cb410d8a320e5c67284e1143a083c1ce83591a4a0d3c23384df0bf2296c0cd40ef8aa60ccc43d40bb808a154c19985191336288c50e820f07b200ec13587e501760a5c14e80e703960fcc27c81ff12aa04dc24f8dc700e704543f04045833206ec022807b118214644cd812f0a7e09d445c8405012a155c50e820f05d61a040a2814912aa2b5c266849f01de0432022ca23033206ec28c899b143a083c01d8073041e146413b82e705ea0bc41a5804505c205141754073835e025411382070d0205140a48ad712aa133424f85f916d62a843f28d95058201cc67a41af9446287401d849d08ca02943408ad70bf1066627985911bce11744608c13057602bc06a8db718c231bc47a8ca305a6287c3bf8c771906326465782c710d236a420a8df70a32362470b8753143a2e5c02b85a91b6a31ac5db8cab058a2fd448e8199035e175422e41af974e101c5838c2503b622dc4bc82e31a721a246d98923035e146413b82f11c3a0f1a0d7cd431a9639346dc8d831b2222e449789c3080a24c45f38939173237fc70788cb0b8e36f42218dbb0f360ddc7068dfb1bd60ac46ef8dc1130606fc6968c37187212740d7439385ce0bd41a5839305db135407c4199943a083c6d48ca318c2385c13a88b9174e10140cc8b0703b622dc4bc82e31a721a246d98923084a34e4538851904ee0b9c70e8391098e0bb41708d2d021225fc21b8e4d1caa36e426d8bb8884b350c6a58e4d1b7237f472184db09d239546928e3285db1274015842505d913ce22e8a1f13361f144b288c112aa2d1445c86810cfe28742028631041e387c2eb81030af60c844de8a95018e206a26fc8fb1689117622e84a5943a083c08044658aba09d41f282c088bb069c22ac51905191096084810f086e10aa20aca1f0a320a2414641bd807606f417681c109a90ffe1148208878f083c17383bf072208021dfc2e7098e0e4a1d9c54704010ec60dd855309dd0e460a281490722151a1d3c64d0f922f842ee4101944600ec24e8d2507c6075c6aa8d9500de04440808264872707041c881ca842b355c6ac8cdb04290e46266826e864f083c193438f967a2e721b3c31d0656206a193c03b1b350c6618e832b072d0c5e1af854485f3087c10342f7995e0b1a0d3c8fb002d05be0d3816e85e7051468142ed82560b82175c2270205011619c804485c31334579824e85b300ec12442d786ee382a15fc8b701a50af665582c484df09bc12542b991e62d1215bc83d14bd0ace27d8dc717fa34aa0e2c5bb04be16f40e2428993a62c2a141c33307b20f3a13dc5c3069109ae19983d9145909a632487c8848f1e4c3b8423f8a3228240e584ee843b29cc6d642178ace050210ac83704d10846105841483e731345c2827a83b72e1462682d880172e1400541bf970a313410b41b9970a313417541a9970a142a0d0cb85189a14020c1cb85056d05ce6268b8505c104ce62681bf18b904b62918aa680671b54096402b806600aa096c711050e14242ee40f5989a317c5c282bd132a362c07a40f792ee0b12078c03b1b3903661ff86c881ab313462c84fc81a725e417140d181260c8c03b40ad872a295c1cb407b844e07fa02cc2270296083c2a8820880af2e1416b404f98da31fc2f0404b86c2093a022c093071900fe0178326807314b429882650c3e091a012c2c51a2d005e4c989510cfe009401c81330bc621945158681002e02b42db8a1d041e146431b849f020608bc023803f138e27cc0228a2b1326254434080250bc62874107804710ca146431b849f1542012c22b804e808b011401a803b144625a44b2895f143e343420283f9080222e42c588bf0d4e191c399404b8c6e28744b283e3144500fe50e820f008e040c24f803f1542142450e820f008e287c4e885f7009500fe50e820f093e015c022803b02d6288c4b2803e80af142424f8173006a00ec51189650bee2eb4586404f943a012e52784f514e5011e27684e9040101163f28a9f018e033c07740179326254433f80250bc61a042db8a2b0c6e060c50e820f0266219424f8519008a287c4328519041e09f42eb8a5d13a6025c4e38721100a044c0b8803b005e288c49b8b9d080a154c00b80f0808b07cc02288650a32287413e849f12ca140c01f8111021e011c01a802f1a2a2c32023c7e50ea205cc03785d300ae099404b8531161a09b42cd8405071d0116511803b0fca1d44052817300de174c02b8265012e14c4584826d063a0e3c20288b0807f28743ac8cf705a9005e00b81cc8073264c4a88a2b0d02034a016c4830abd00964c9890f10c618dc51585b709e6127c06a8059007203dc0168227012a149c012890f10c603dc2938095044e127c1408165031a0f943f687f70ffa287429e820f04f2081c20b81b9036e00bc0b9806f0fca2a7c01f8057137900fe30f80e9073a096c1c78247019a100403d83190a6a0bdc15a82b2804b22e4202804d01ae034411380950502081c20b8025014a14c41c782790ad21fac02a402d921e18dc4c985b700b200e42798965093e218c0d0890f0c6e)) (q (ReplayFast.packedGroup 6 0xec1078a1707c608ac0eb87e101061b8c08982c91bc20afa033c4ed05b9014e52f85b903c1011600185f9022a2754029820f00e6014c1078003022a011425b84a700ce0ff41e4822a80cf019c0d1820f067a0eec2a381d5039a1374017804100de150a033c06701560812022c24900a6083c0018a1f0066045446c81ab008a0cf419d8547042e0752022c0030492287c08a803300a6236402281ab0e72083c0608a1f049200cc08a81411d221b840674073944638b414e829700760f640788b31039601cc3f08205043e04dc2068e5906160c44061807904c902ae4ea8bd707a2087c20640678346129c25b89d50386072c2a3834b00ce0bbc20680ab07b508ae68084330c2d030650f8a170bf208bc0ff81030dc6070c2a38267049610d4215811302c6030440241ab93360ca40d5404591b2287c4cd83c9077a0f0c50b81ab05c6190c50f8739041e17e411781ff02061b8c3408045100a044c115842b0d86114417042e382823a443708d7485c3170c267814e8357287c75385030bb61cec213865302261b840d54067841e080c0e6806708610b7626e8e431caa10e453d40538492287c4cd80330cf61e4c52c8053049200cc08a8ec080a7288c716803b07b20a443f081b309ca37840298e8c849312bc0ba423383960b1210ec2ab0399071e15581cb0b6905d66f28321038e000c08a817511b2123c50f821d0436287210eca1f142e12b42588ea70a06176c39d84270ca6044c370880484370a5423a822f028105d628c8003091e17e40ba814b022a11ec504861719b2072c202821c82eb071c0a58003022a086c15582ad02e9086e25584a30296123c5048a1d0a3a27540e6802f0492019c20683d107d9071e0e382dd1d71071e08a800305ba28742478a1f1602398c75d851b1d7a12c425681c70c7a236473c84ab094613144ea8a3d0cf611f46e88eb7043608bc11942dd8006123c50f81151d660c8450e8003091e17e416e8cd9080a146425584a3098a3ad466c84050a32000c3d442dd943a000c4ea83330956128c24781151cb23a8419988c1077a0f0c74e851900063aba065ca4d1d4d000e00180cb05a7287402c40cb800612c416987c5143e277c06587930db612b4754851905ba0ccc25584a3143a230408a83f907ae2c2405a847908d23aac75688670746206c04b88990c7234a41078a9e81970b7450e8003022a052c0ea81c30382272428e820f1bc6032c0e642df899a08e2065c02f0fc6032c4de42dd8006052c001848f143a083c16980030956128c46087c5022a259470f80a50a320c8416e856506ba13da16ecb090eb507860f086c285a7379400142c98b7220f455342c7966e0fa470f42c5841e04f41ff40739446125c03942b3830622520dec33b067a0eca067c333056d000e72e81150066266c50e8003019e06f44cd8e79019e07541fe81a3098e07320dec99b041e080c1178a1f03aa0504159844d0bae1394460857a819f1a0456b40039cba045450e8003133600cc511803b041e0f643f282b304fa2b5c1ec820f00761a041f982030382032c0678b310a6a0cec1e74003943a266c0198003143a0b140e18a23022a06f2162ca1d022a083c4cd8ad70d020802001c38b11b222e41f2820f15ae287c511803b010601bc4ef8002857f29d440242b78a3213ba159cad70f821b62135ca1f18c21dfc15f411588ee04520fbc0430c3d04562a9803311b222e41f28a1d041e2304511803b00de1f9409780e901ce039408a81f70aa600cc46c88b91182287c50e899b0716083c1f28a2300761d4434d806f13be000c56b4115944612746ca81151cb5000e3408a230076083c46c849d1b2a0c9c0528de1056e044c31f8a75104a20143eb800283ef154c0fb8247918200cc2b142078a8e040a0fbc55305ce07dc01941fd93f212020fbc2dd11b20b244d041a386762bca018c1a30b41003e008800f0061077616f891883b70b4c48c41bf86f236da057c0af1b6d06be65882c6833713fc159405983760162003c8550841000e00380028057052401541998f261b6c3b840f7992a03da0b3c1bb044e0772086c8d90bbd040611381bb03fd011634d8b3701c6020c27a816302ce11ba019c101008a066c019899b0cf606642a98955093e043421a8d00821b140c1fc8519066613e4086419980660ccc28c859d0066154a06ac41108322d0a029ca1d007601363f2820e806700cc29380451336066c59588c11c6e182c3b288b912aa28742028095044e127c2fc820f16c201345b581bb0a860ce419b84d90a8e08f2019c05318260aec05780d51b6e318463788f518ee320c50f877f19320b7c02280570b5236d46358bb719620b1c4348b97143a1b6c6d48d891336385c10781011bce16440cc8d43169622f45d38b0703e622dc4bb82c517ea353c48d819b16561d4c66c87650ebe18343078d6311be25544a885d106be36cc24f896912be17e46fb8e431246191c5418033050e352c0898d37085634b4228803b0181066e08084a48333014c0228a1d133609dc25d867b0f260bc41738a2b12aa131c24f871b16563364306860f10320d7c35e823f0ca214641df8e1d099a0e4408440f1841e05140784101808a3972029c04503ee07f40f68a1f143a1b6c4cd867b02022cac4608e3712aa182c3af8e211172127c4b4895f16c2014c08982870e6e) (ReplayFast.packedGroup 6 0x133c76f40318aa2394c50f81270536288c01f8147122200c2093c551143a0b140e081c31da23bb2079c4cf04ca0274079812709ad065e1198ed882e714244d784f6825f072c27840f381c60e840d4809c819f28742a882c50c1e07bc3b281c103863b44053cef5144501de25780f3095e01dc127809d0092038c73b4075880608ea01fc55105560ab40e580ce802315440a5860b0c1a183c50e8229041e0b1450f81c1038604bc2688a2300ea0044017809d0ba200fc12f8a15143a0c842478503014e24ac0cb4075825e154450e8a1f0c1e18343b28233050201d459e848f0a0617440b9419788b6133a097c551143a287c3b28bd504660a0459e848f0a0609544848172807f083c3b18765192204bc089848f007d029e0cb80a6824f0c7c12a8621024e2eba0e2c54703a906fe4828f02837b0ac46cf40b5863a02d2058ca1f10a202c436d82868343288c14f83628337154430b418f837e30dc05782bb13dd05ce36e83a682cb0ab40e3414d8e060712091c1a102e503ee54981bc8193216c0fe40b98aa60a0a049c38704010026004819a810f0534277407b8672070c043407993020f1203bc0c9087d019650e80e300f22cda014c029090a3adc5038029879a0f2407d8a1d0126089c54e83c3012a155c1ea8029144601dc48288fb08da264c1e683f3115e255430f849f00ca1e4c0148a2308da0f3403d406580ca064c0c7856a80cb264c2e1861f012a149c35e865116ae077c13684cf00ca15b2049c029144601dc488890f08da0a441e183cd0792120c049822f0f3207fa049ca1d15ea09e447085c10a4e02541c688830c3a01ec50e8093143a07ac3164093841e08f203bc46d079a088c1f98a1c80530f3404980b907920f340498123005201dc4878911090605944c988e10aba28742d3868112aa1fb43f988bb10ca124205cc99312a202e20b2c2a1054e105c1508ab50a8e340a091c51f076100a604983cd005202e634085a7143900a61e68093078602541ea80b90052089c54e83c91326255456b8165093e01d42fc8b7a817300a4064816481270f341e487570cf601dc1e183bd07923694293823905422f0413b8ab5165209fc091899b05a20b94540895512a2127c4b6890f167a043c11f879901262cf433d885b13f6237450e88bb159e00e43fd8035091212442c483f70172287a049cb5301262d9211fc3a9044d08e633d8d991456264c487891112aa2cf411c885b11b222ec2c585c30b82376452883d48473127c2938c7304f22bd41138aea81271dc410c85470eb101de1e4809300ee2872094c69b0102187c094422b94ee15b2096c993025908761268266842f0954214420780fa08e2102c2730515080634d852483db0f84283825d06dd036e07483f101b5078613282590a8500de50e803701ca1f920b9c1730579075e34d87ae8167099430f80b2839b2d2c34186850ab506e62ad85a2810b021420441af821e1bea0d5c51904e10186107820680bf018402f836883530c7c139871282e7015c1bf8c2d188231b40b982db143d068e5d38b070351066e3a1833083230c84427851909ed05d637186e903a90596113841703fd058624984c2826f117c2318b54825f19342c3411588c21f2a059c11b0165036628b80d8820f23ec29740f98c1615fa018c84b1cfa05943eb890f0061011664a81ae8007041c001899b01f211dc68d8a1d022a288c24e80030e9204540228a23093a266c07c8107000611dc1898853025e12a428c85f9026e266c07c800308ee041c21e41378bea133c01d849d027a07b4138819b07be1f9208aca1d133603e4083800308ee33840018553008a000c083899b01f20642083c1150007266c07c81370942266c07c81370006346c4cd80f9026e000c42b404d8be21cba001c1370066236450e8161144600ec161899b008a03e409b8033000612ec25484b902c2013450e8a230076287c36d89d319ce243c4888de907b2083c3c5404d943e2874511803b0db6013450e8a23007617245a5813d041e041a026c4c50a1e287401d88d911720f940264161826e000c50f80f90066330a09bc4af008903e602284071439034e156821c8197287c0dc877f01a502ae0e181fe808b011428c884f051901ce4388a4c809f08bc0ff4045809e01cc511849d008a2872039c175000604544cd804f0356287403980f9092a127c0b0820f133627e44aa80cb0d020fcc37b80470406287c117813717b23a4452688ad08b20ff405541618652140c2ce84331ca9013e50e899b009e03e60ba80730941032e4ac89550cfe0d7a027c115009e06ac039849d1446019e4608564809f05d40018073093a34b46518c130576309461681ab00ae22546218c77015e31c46418ac505ee2fcc09988f503b6083c1c9804f0dc6080426a814901f1013e24e8a230ea6247446c8d2d092a385c6f3820f1946266c6d4877b18ee350c6a78d631cde032c0a48161186e31d402782bd1a6e352c7138e6d125224c40d189831b8235fc033823f13360abc15a831b097e145409b8205039600042ce40cb841e080c1178a1f0196280414640cb9d22032a0d5c03302e9068e63b826a8183024440d407380e6030438d40679bce364c6d08be71732019c17640c1849201141234073849200cc0228e79144600ec1078343049200cc022899b0006287c08a8e791446)))) (q (q (ReplayFast.packedGroup 6 0x6e7148ae3003502de4f28a1d07b200ec24e8b731c5206b405b4007827a2d2c50e80070ce206fc0e84007943a0c8435682010d5a1ba450e89d303fa001c5ce8d65122206442028f6312ea19142948e29017507f63568a1d144606fc24e85c30a3217d40fe42018a06045c10041d18dd219c42e185190bea074438e42018b861aec4aa849f03fb06b410040079aca0e3c409800683a32b8c2678200828317041048a230d5a07443568209144625944648a1d0b8607c435b86bb0b7e3c642d686771de223f411188d910ba05040fe832904063a9a111cef30692038c267811b823638e2104ca1d1192098432084931ac20a640e542079bde2cc20fecbb503f902de05b826484070a9476b420184520d220fec58f04bd07de44d8d7c83e7191c60141bb837608920f7c3290a061582064c9d1019107ae268848683bf070c0e087aa834b0974166419b8c16050a0c1c5fb18c632120acc3210335029e14f8159014d04560d2811482e7015c644415d84ba0a745d4415b984a060a00cc019143901060ae8040803305cc13b81df0032187c2568d6b17de03440ad80410a6d05ce2568d6b0f56034450e40d9837605ca046cb611439006629382771e8a023400c827708020e6202bc0571882310c53580d883c317dc0f041df895a29820ebc51904ee395a043c551010d075620283f91161060e0c18c2d18863c9c60982b2816f02dc50f418f831e31c2099c18f026502be0578c70838f02bc099415383e622da095c1f318d9015e02b8580823b015c1bf40a38b9e028a056c0ad023902662a38152810b026404240938256024a069ca8901a506d64278288819b0c74066408f851e023a0d7c2d5143901d6116807483570c8c1034109827604220bfc5e902fd06864c9855c825f083c097418383060dfa090c7750db603140c8400b974e2c1c00540a386be028a084c12102110646013817a819b0f5c066401f943a008400f875a82ff176c39d888d0c0105ce2a88ba482ab243c4a940a384be18bc0514153882e340c12741478bb22acc2ba404d93f20132097c14b02a5049e0e58551052904761ca8713012e14a4394410b88a2114c26783f906922d840fb40f3894612ac51740e191c22cea06cc05711290026416882b0012055419840d583a610fa067c0e301160382066c029145903163c98664817b287430e80bc816f2dd40eb8b3681672cf41d240878376146c04340a98dde03ba053c48d15f500ce019844881470fec1344093849e1334047c25304dd0226090856a810b02a4051822101b101ee10982ce80d701ac044808f145d01de11787930405010e0e08108804f0b4c307860d00ee024c01380430ec61d9450e820f014e02cc3b28763012601dc0538551029601ec5118551143a052c03b89650ec6009c5fd820f167a0a043df81cb0412021450e807d06c2031c16389bc810b021422740b384be1f5c05987d70f7e34ca059ca2307c600ec50f84c91dd229640598a2309a20704085826511b2095c3398b4c81672e0c1318d3c81632934291407b892601ea053c577143d021650f827f176a02141808519010d021629489f9010d01de2a880430296397c24785031dc6008450e820f15c201dc25e82a30552072c2b8820907ba08b410f841b04563404087833f010a113a03bc02700021d8c3b0876500ed024e50e80590086024c5fd860d0c1e18c42a8814b1cbe123c28184bd1dc60d7c1518021025e15c4259833f1a0d024e01380010ec61d843b28e9f00ef264c11b85030086123c77182851326083c01388d91d4e01da03dc293097901de281848f14460f8c01d825d035e06842654027804e01ec19080770502282428c81a906a206ac6748a1e80ef0c840138a1d041e010c0a580930a6201dc57e802f0a1a26f203bc043012614c4190807b0a322c2450e84cf04ca35345118551039601dc043409381260c8403d8027143a083c307860d0eca052c57e802f137a0334062881b014e0d341a984b4814f3bd45c140938162093c08581ca80f7009c50e820f00861d8c3af848f1cd2115c0598323014e04a404983411dc6341c071807b049d02ce0138e69091e115c50e820f0aa214647798617099e072c03dc02f1379009e021860f143a083c238807b08ae14c42a8851906423bcc30b8b13035215c40e18a1d099e09944de8d21004e2a84127827f0ab5029e12d833f0ae1024e50e84b5166e038c67e407b943a083c307860d0eca052c03d8093014d02c650e8323040e070a049ca1d180200ec128829f0992024c127810f171d01ee2a88519064213bc0e081c309a2029a03bca1f19d2146429589b10641010e50e803f841e3492008c5550652072c1b24001943a00442578ae3000200fc30582290062146201fc0210032182c3228aa10ae10006008855100020c94589820f095e2b8c247860b16da216c13f82291a4a033c28180b71a4e03cc03d4031895e2b8c01f40018002052c00885511ca612bc3b1875f0c16183c451838110a6287413f8229058a2b8c28c81c30322287c03b81730bea3b443288791099e288c1a4809d02fe103c06a811d12da06d439c80b0800300442a880310166182c50e82c5045212bc5718e530a3207040e185f51da2133c5118349013a3364021800104e6103c2028b528167182c0088a1d07f208a42578ae30c8a146401fc5f50166) (q (ReplayFast.packedGroup 6 0xcac0564005823a015c05780750caa0bdc4a28e89000a048a06fc07518fd030619180c0809327440248d9881b730f433f81b881af0c140de401b97de01aa002c01b000a1b4a067c9930cd2051a064c99311f6259c2c140c5823a05ca01cc03904c902f625a8f5081770574511403984da00e205bc0f101250006000840680f713fc03d40b190662a5a053c59906bd028e1ec8b31079d02862818d52807f230c3be8572800f12740f0400188aa001c000803e800f00fc05084548003000442d88d9000e0412050c00110b623645a7800706f502760998906811b04cc47a400d801a0b7a044c6e101910216050808480531504014404185520102040c4950229010e0a2804280eb015c0954073880a22ba02fca4d1531001e003870080a312740d24049820e1a0c3428130800f001c2a78049000e0ca47504049800e0aac0cb403193fe03f405840078062001c18a40358db607ca003c0350cf6001c306860f0f261b6c01885110002073a022c8d90fae209a003c04500a22fec000820f0452001c45a82a3065a34941f2821d035e046c2b84045800200c418180350062000446c88b114b21b6c3c9855102822bfc039812c806b15440dd40318e02154451186410926358414c80078aa208ca000c007006200045118251014e01aa000c4551b620002018c0070aa100a6245850707ce01ea000c0070052000422a80350c1618343078049006a182c50e84550002001c02280290452375c307860d00620c945b6805f0ca20d7c2c3405f895e15ac57784130822017c6534031891612bc57182291bae14c4281851900ea00c479486450102022c06f8aa10b260ba47a88413011101260248863014501262578ae3143a08a46eb8531011a140c28c81e9041a084c69380751e5206a40d58048811b28742818d270c8a2a840d7403580021dd422a86e9018900a6000812108a900060038157143a083c5998ee500020114014832102863c3a014c00702ae28741078ee5000201140148645006a06ba035c1cb119101160228a1d000e154416240498c8a02741f88a770111011650e800708aa213c0f481c103e2070c273804502ca13444f88a23173a33640c88405011a00c2022c0070aa2394a01ac3e511ed00a610783210a06045c2354007800e1152005c297007612741298ce2800f001c33d81be800f001c31a800a8047154c0f7400782f6001c5118559000e288c0118a1d00920c741eb802919722b3a014c00b000e288c33d8d9917122874107804907ae011409f813b00d6266c239845704ca00d426080291cd101ae50e867b041e002c5c48045027604fc02483d70a4e049420e844706d61302024ca1d0046002c4f881cd1696066c1078325159e2e2409e804591222b32003c02316a2001c0248045001501261e98a1d0076083c0374045808a28741078a1d0076061c0bc404597122792003c0230016001c24e825d11c217b407c8a1d0076083c4f4811106ea1fc41604023804619c40058527024a001c024800b000e2874022819314210126511896d06aa05545888911167a05a457183b50ab6075450e84cf1a11011650e83e30462025406d8dd70a4e049452a844715c6284430f8531009206bc4578ca70102100c022806b1dc101167a8837d1365008e011886310ca1c0c0058325000e079a011c67b0016001c50e809504622e245088a4b155d002e0228023008a112c0058229143a100402884bb01ae022c6eb861f0e49024633d8198808b01140bd4065805e1f92022ca1d001601442008229019e0192005c00b0043241400b400b8016112c010800b143a001c09e820f145624444878091063a0f5c5678045143a0f5c0bb890f12221e5434287030bd623842ad85d30179024650e813d041e2ccc0e68b4b01c2066c4488325029a2b3c58680bb007a141428385210fca05e40ce8b5480e31bfc39740218016112c00589f1030232e40104065827a19ec022c89101761462010c13d143a0fe44e986e914460f64010808b01c6019459b88f900e20424276881a8043288c24e8a1d00760f641fc80b70042096419a80910fc203fc40d400b801604a42ac8a22801704f40058229143a0fe4322810b0359002e0c285c51b12350c3bf8c77172e04740e38907143a002c5d38f21015e17ec0948d2d03ba288c3a9891f1af236fc4928b07182604ac63f80451a763a246c88da11b522f9c43a8df71c2e164449c81351bce2e646ff8e0f1196171c1c18e0b06ee2b946f582b115ba389c6a58d3701ee31840a94185827a04a45118a1d030a0fe432282291bae0624338896d16222b8c7838518831328740c283f90c8a04a40c48a22835b083c1fc83330a32154c5f8840f086208ca0c4c20f118214642fa80bb13ca38a45718179093e000c1318e1e830b04a45118b9d0c1e183479f418191f628aa094c13d143a08a46eb86e9034e06043ba825d143a083c24e81291801060650e83e30452375c107803b1df212744a081790c3e09b40c281810889001e2e08006830f287432e803b099238920b4c26d08a21102011c671037d008632e8cf3093a389412780b7021e0762003c00710c6219438186bb12a210ba00dc02300422a2a002c1c9000a0852003c17b143a07442e18a1d000e061c50e80070b860fe40b485190d5a006c05d41878a3217d44088e25081e042c0c481870839) (ReplayFast.packedGroup 6 0x14d2001c25d0005003e0a58005092600ec10780011326154422a850304ba2dbc08084750dc2011c1178013001e006c4fc80cf0436236402f401384ba0f8c078819f006226b4166400f81920f8c107803b0b2a097424e89930bf209440098b5900a220c4264892b180200dc67e8007001e01541a38519136100f61078d25017d00d60588a748027124c12e85f907c6083c01d8595053e0a6401880131a4a33f2018c29f07c61654268807d018603947a8836c805f0fac24c853f00f5003603f800c805b000c20f84e28053264c0d98ab300a5009601580928043140c2fb401d8156018200dc48d013618ec14c812680330a64085401787821b0436586930d1e0a1c39d873d032a090a002c01714461154002853b10b6083c281801900b2089c19781350f76007472a8255013200bc4de8373060d00660028455002e32dc00b8455000a27e43c986e90032063430685ef176601c4054401988aa288c00b8005003201243dd818b00d227e43c9820f1a4a140c374885b06be18dc7b4852f12d20dcc22b89cb137a3a6c289802f11a61cdc01a8bc301ba194404b82810086072c0254019841e3494281885b004e123c5d180891e1500160028a230032006c00c8a2308aa0014482863712d2083c09a85031ed201e44c6801710b627f458589cb004234940d88ee28033016400b8455000a006451140218dc2234c07a851280331b844fa885b120a2c2c0c589cd003200c2002c0211446005c22a885b000a009429c82750c0a029c31b87ed0b82264c02285e2804b04d428187bb041e216c113832f00c2095472a801d88a634941c280730c3d00165118021002e115442d86e10316001429c82750f42181445f88c7009a029c323895f0c6d00160008a23002e11540108b971a5a328c61280c5011a076c0c7818305ee2d243bf8c77026a37dc5d38b070052037c0128f5b160e2e5c51181350b22379c6968da9184a019c2ac8d79182600140658f5301ae0414076893118c20072014c20f1a4a140c3dd8c3717b615c426783e707ba26f40b5816d02be10b420d81028043123c107801708aa02242818d251e16007e1f285648037263415c820f0a06089c19784d3020601842a4853f0d02095472a89130222058c4de8137099d00662a8807503be0a5200bc01b01b2005c01083210a3e167a00bca230036006422a8017044e04d42ac820f01a21eec4dc8d25003e140c190852716b609cc12a81a915423d140508359190d007e04c854700c200bc3ae83068033006c29380d114460104043899300321e4c6d88063012a03fc014848f041e052c0138d251cbe0244495805b005e007c5b889bd0eba349c582806d01d209b4282802c803300644c9801b0a4e089c04a803d15ea09e423a82fd08ee035201ec47505fa152c2a0847703a610fc223827907de17940a8835a805b03cc53040198032006e01e801b0042115200dca23003600046128c77132600f4062818f0306083c22a8135002e243c488802d194619ec59e8d250a66115c1b8402d944604d42c88de71bee1d4c6a18d2d184a1dfc04e81dd123e17146c48da905ee34ec0f189311272288c09a8591002e24444878de7160e37dc2ac8c130ea6350c2e28d891a5a36a461289b9172e349401680df174e009456a8f7902722f9c49d8235020e0e0c0848e0d0e0a2d046c68e0502fa35e41878d6501962f6c76a403d932600f402b8a23007a36c422a405780ae397c19085191de605640f481f11a4a03e4267827a80c728ec04f8af880af010400d8a230f422bd40d088e104f2197c41883cb041e397c2948d25125600e43898325036100f601e8e5f1de6133c1078519125626f40d4802f024d00f6511899312ca115447d80c9182e14641908681161215441f984e1091e083c692875d007a00bc1dc812704aa2dbc64340418dc61b8419080f68037010400d80571446010433d801b187a018c22a405782f6115200dc0411446006c0458056813f1834307835e80af1b6c28c805681171b6c33d867715ae0edc4cd8b3d0642146467880ef04320c22031c401120a0c84690820f1ed22fbc72f8bfb0181015e20082771a16022c1078d250c3e2a042248b57096e129c02b80db15b6395408c8345067e02f202bc4a7096e083c13b840113763434539839f0736126c04f80630442015c5aa824081b714142838341068e3a02020c4010082115413b86e10642146404281d71376083c49585030a320c8422b84530222125424d8b57042e015c03040c19256349406040419446115409a80db003709dc1908519095a10042a88f0519e22d4c020801a81b719dc06d40df974e056c61281a301be0bfa018c8d9023e193c4cb87df1e9611fc2c6893f006215f2060c0c119f903d6323878d165d02360c7808c803b03d400e41158aa6197403540d79ea607da047c337011d024e0e081c3012500765f380d712761c1470683ad003a0452082c5c50209045608481070705042e19b8204803b384400e41099c2e0b5a083ce17075d04165c58928810b152404240e18aa20382027c793009d0036009800c81ff06dc179403f92d600fa005c00b14450216116808481fb082c17c40f98a323b546898531080226c440e40f78aa20ada071c1d70056024a070c29302c102be24e8456815b123c211817080631e340184075891e130a02bc22f043e))) (q (q (ReplayFast.packedGroup 5 0xc107801310f5002e2fb85191a4a1e7a003c003093e001a004c0170002264c0018951001210ec08086e1149a001446c85791446002c1af800d04fa0712004c003041e004c00b8101045e013c00e80ab0382139c270828107f2028c511899312aa25a44af896500060fe43c687a30f4208bc24f843b0dc217dc00486e11326113401a8bc30bde220c086831680132dac04b8bc30e7a00240ca881f0b860dcc0a740178006052c06983f90169004e27680fa801f07941fc82ab055a397c06040058dc23a44002400d8386070419983d9166228b2003ca2301760452002c6e113f2047c7454003800a1154001867b037e06d400c40058002000c33d80050076083c22a86e91326127400b89d3109e003c00b8005093a004c0038005000619ec22a849d0026091408980f1002e213c374814b117a274c01d820f11f602b424085ad0aa209243c481eb0ee6070c006400780b214641f18006801f28ac2a68ad7121e244405983e30a32020c03787e5006e16cc30f80f10f26003c2678941022217e40a4816f04a6093c360827d085d003e12c826d0065001e0a5803b041e01bc01b89410c3e001c136800e802f000c33d8993000a0f8c01d820f0b2a115400b8019800a004c078800307c600ec107859508aa12740a5819f014a00c431d80511b62017430f8d54802f28ac56b890f122202bc05989bd18023494495803d099e0d1c01c81ed0a0a0c34584852116a9004e00184550eea004c0018775004e0242009ca2b121e244459e8090801f00b4224400388aa000c00781b4800711540028013002e0fac1ef8019010a006c22a80190006069a00dc0e3093a00940a2810f09aa03f426d8efc8033115400f80178026001400080170032075c01580e3011e02dc02180610cd21a54328822f07110066002803b041e004c22a80190112115200cc02f006e1f9403780e701d2001c26d84d709f613840ff8221045a13ac6e382fb0101005e0028455000618dc47d802f0026083c01d849d006e01bc3f2800701ce03a426b84fb04420084275401388aa000c002800f0026069c10782ca8027000422a8003001e213c4e98993000a23642b283e5041e00ec01b806f01061f940758089000e136c270810107e607fc4a8822f0dc200a44fc817f03f615e420585ef06bd003e00284550006140c00780050a06115400189930aca004c47d803c8027097428183e30b6e18dc4a8849d0ffa1a04107803b16de365416c80471359003e0d3803c80070014070800f0aa20014246814b025e0a540e181c103d6000c22a8551052a070c00281c109a211d4117814b02ea00ec00089930cd200fc00b85c30032) (ReplayFast.packedGroup 3 0x2d2002c00307f2288c05c829b001219ec4c9800712a9000600480030002008c52c40018012000c4c9820f0002059c3c9800500162322002ca23000a2c4a000c8d900060024000867b13260fe40a281f503f21b6c00680cd000500363c9856f0052047c54c800d0486288c2e18207017100362e085e68013002478a400b80060032004c00300120fcc0e0820f0026070c1fc80a314461a0408184e109ce0844080807713260014005800300120fe434080d30169002e00183f90146288c4c984df13aa08b410783d7001612541b38319018e09cc032806a8013000c4c9820f002e255424f8f1900120064270800a8033)) (q (ReplayFast.packedGroup 1 0xc19980090cf6000c4c9820f00022554380849f0755000600183f9000202d415582ad0021000600180090cf6264c1078005000236c429983f9001e) (ReplayFast.packedGroup 0 0x1943e287400185530002000c00283fd1191001600183f50003))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 10, ReplayFast.get4 done.1 0] = [0x4000800080084000080800010000000000800a400a000000410200084000000, 0x4000800080084000080800010000000000800a400a000000810200084000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x4000800080084000080800010000000000800a400a000000410200084000000, 0x4000800080084000080800010000000000800a400a000000810200084000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 6 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 10
  · exact hg 0
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800080084000080800010000000000800a400a000000410200084000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x4000800080084000080800010000000000800a400a000000410200084000000 (by simp)
  refine peel_all [26, 31, 45, 52, 58, 85, 87, 98, 101, 103, 115, 156, 175, 183, 202, 207, 219, 235, 250] 0x4000800080084000080800010000000000800a400a000000410200084000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j18.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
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
  · change Q7.OrbitH7.ext p d 49 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j10.mp hpred)

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ True) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800080084000080800010000000000800a400a000000810200084000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x4000800080084000080800010000000000800a400a000000810200084000000 (by simp)
  refine peel_all [26, 31, 45, 52, 59, 85, 87, 98, 101, 103, 115, 156, 175, 183, 202, 207, 219, 235, 250] 0x4000800080084000080800010000000000800a400a000000810200084000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j18.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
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
  · change Q7.OrbitH7.ext p d 49 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j10.mp hpred)

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 (by simp only [e0, iff_true, iff_false])
